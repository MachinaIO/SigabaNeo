import SigabaNeoStd.GPU.PTX.Block.Trace
import SigabaNeoStd.Lattices.GPU.Run.Switching.Groups

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! The diagonal of basis extension is multiplied directly. All other
nonempty blocks pass through the registers and shared array of a chain.
Only the final strip of global memory is visible to the next grid phase. -/


inductive Route where
  | idle
  | direct
  | through (a : Tile) (extra : WriteSet)

def inputs (extra : WriteSet) (l : Loc) := ro 1 l ∨ extra l

namespace Route

def read (c : ℕ) : Route → WriteSet
  | .through a extra => fun l => inputs extra l ∨ uses a c l
  | _ => ro 1

def write (k c : ℕ) : Route → WriteSet
  | .idle => blank
  | .direct => strip .line k c
  | .through a _ => fun l => region "smem" a c l ∨ strip a k c l

def result (k c : ℕ) : Route → WriteSet
  | .idle => blank
  | .direct => strip .line k c
  | .through a _ => strip a k c

theorem written (q : Route) (k c : ℕ) (l : Loc) (h : q.result k c l) : q.write k c l := by
  cases q
  · exact h
  · exact h
  · exact Or.inr h

theorem keep (q : Route) (c : ℕ) (l : Loc) (h : ro 1 l) : q.read c l := by
  cases q
  · exact h
  · exact h
  · exact Or.inl (Or.inl h)

end Route

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

variable {a : Tile} {inv : Bool} {v : Values} {pc n last : ℕ}
  {ρ σ τ ω : Coop.Regs p.grid} {y : State (GridId p)} {k : ℕ} {extra : WriteSet}

def Result (P : Machine (GridId p)) (c : Fin p.grid) (q : Route) (k : ℕ)
    (out : Values) (last : ℕ) (ω : Coop.Regs p.grid) (y : State (GridId p)) :=
  ∃ z, Spec P (blockOf c) 2 (q.read c) (q.write k c) y z ∧
    (∀ l, q.result k c l → record P.init k out l = z.mem l) ∧ At c z last ω

theorem Result.idle (D : Device p P x L) (cut : barrier m last) (init : At c y pc ρ)
    (localRun : ∀ (t : GridId p) (s : Thread), blockOf c t → Abs s pc (ρ t) →
      ∃ z, Lane P t (ro 1) y.mem y.mem s z blank ∧ Abs z last (ω t)) :
    Result P c .idle k v last ω y := by
  obtain ⟨z,g,_,h⟩ := noWrites D.geometry D.codeEq cut init localRun
  exact ⟨z,g,fun _ b => b.elim,h⟩

theorem recorded_same {a : Tile} {c : ℕ} {M N : Mem} {l : Loc} (h : strip a k c l) :
    record M k v l = record N k v l := by
  obtain ⟨_,rfl⟩ := h.onHeap
  simp [record]

theorem Result.direct (D : Device p P x L) (cut : barrier m last)
    (w : isWritableAllocIdx 1 k = true) (init : At c y pc ρ)
    (localRun : ∀ (t : GridId p) (s : Thread), blockOf c t → Abs s pc (ρ t) →
      ∃ z, Lane P t (ro 1) y.mem (record y.mem k v) s z
        (written (eight (globalCell .line k c) t.2)) ∧ Abs z last (ω t)) :
    Result P c .direct k v last ω y := by
  obtain ⟨z,g,eq,h⟩ := together D.geometry D.codeEq cut (global_unique _ _ _)
    (fun _ h r => strip.free (d := c) h w (.inl r)) init localRun
  refine ⟨z,g,?_,h⟩
  intro l hl
  rw [eq]
  exact recorded_same (a := .line) (c := c) hl

def Starts (P : Machine (GridId p)) (c : Fin p.grid) (a : Tile) (extra : WriteSet)
    (v : Values) (pc start : ℕ) (ρ σ : Coop.Regs p.grid) (y : State (GridId p)) :=
  ∀ (t : GridId p) (s : Thread), blockOf c t → Abs s pc (ρ t) →
    ∃ z, Lane P t (inputs extra) y.mem (install "smem" a c v y.mem) s z
      (written (eight (cell "smem" a c) t.2)) ∧ Abs z start (σ t)

def Finishes (P : Machine (GridId p)) (c : Fin p.grid) (a : Tile) (k : ℕ)
    (v out : Values) (pc last : ℕ) (τ ω : Coop.Regs p.grid) :=
  ∀ (t : GridId p) (s : Thread) (M : Mem), blockOf c t → Stable P M →
    holds "smem" a c v M → Abs s pc (τ t) →
    ∃ z, Lane P t (uses a c) M (record M k out) s z
      (written (eight (globalCell a k c) t.2)) ∧ Abs z last (ω t)

theorem Result.through {start stop : ℕ} {out : Values}
    (D : Device p P x L) (w : isWritableAllocIdx 1 k = true)
    (ac : active p inv c) (heap : ∀ l, extra l → ¬space "smem" c l)
    (first : barrier m start) (finalCut : barrier m last)
    (init : At c y pc ρ) (stable : Stable P y.mem)
    (load : Starts P c a extra v pc start ρ σ y)
    (chain : Chain p P x L a inv (a.order inv) (start+1) stop σ τ)
    (store : Finishes P c a k (stages (p.weights inv c) inv c (a.order inv) v) out
      stop last τ ω) : Result P c (.through a extra) k out last ω y := by
  have free : ∀ l, group (cell "smem" a c) l → ¬inputs extra l := by
    intro l b g
    have h := region.space b
    exact g.elim h.free (fun e => heap l e h)
  obtain ⟨r,fill,eq,hr⟩ := together D.geometry D.codeEq first (cell_unique _ _) free init load
  have app := fill.blockSync D.geometry (hr.cta D.codeEq first)
  have mem : Stable P (advance r).mem := by
    change Stable P r.mem; rw [eq];exact stable.install _ _ _
  have data : holds "smem" a c v (advance r).mem := by
    change holds "smem" a c v r.mem;rw [eq];exact installed "smem" _ _ _ _
  obtain ⟨s,b,hs,ms,ds⟩ := chain D ac hr.resume mem data
  obtain ⟨z,g,eqz,hz⟩ := together D.geometry D.codeEq finalCut (global_unique a k c)
    (R := uses a c) (fun _ h => strip.free h w) hs (fun t u ht h => store t u s.mem ht ms ds h)
  have stagesRun : Spec P (blockOf c) 2 ((Route.through a extra).read c) (region "smem" a c) y s := by
    refine Spec.overwrite (app.inputs (fun _ => Or.inl)) (b.run.inputs (fun _ => Or.inr)) ?_
    intro l h nh
    have fixed : ¬space "smem" c l := by
      intro sh
      rcases h with (ro'|e)|(ro'|r')
      · exact sh.free ro'
      · exact heap _ e sh
      · exact sh.free ro'
      · exact nh r'
    change y.mem l = r.mem l
    rw [eq];exact unchanged _ _ fixed
  have finalRun := stagesRun.seq g (fun l h nh =>
    (stable _ (h.resolve_right nh)).symm.trans (ms _ (h.resolve_right nh))) (by
      intro l old _
      rw [eqz]
      obtain ⟨_,_,⟨_,_,rfl⟩⟩ := old
      rfl)
  refine ⟨z,finalRun.inputs (fun _ h => h.elim id Or.inr),?_,hz⟩
  intro l hl
  rw [eqz]
  exact recorded_same (a := a) (c := c) hl

end SigabaNeo.Lattices.GPU.Switching
