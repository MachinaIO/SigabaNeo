import VerifiedGate.Readback
import Proofs.Kit.Realizable

/-! Fitness from the literal layout and each concrete instruction. No parser or postulated run is required for execution existence. -/
namespace VerifiedGate
open Lachesis Lachesis.Front

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

open Realizable Exist

variable {a : Address} {p : Packet}

theorem frame (a : Address) (p : Packet) : Cluster.Frame (launch a p) kernel := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · rw [KDecoded.vars_none (show kernel.ext = none from rfl)]
    decide +kernel
  · intro v hv k hk
    rw [KDecoded.vars_none (show kernel.ext = none from rfl)] at hv
    rcases hk with rfl|rfl
    · exact (by decide +kernel : ∀ q ∈ kernel.V.vars, q.align % 4 = 0 → q.base % 4 = 0) v hv
    · exact (by decide +kernel : ∀ q ∈ kernel.V.vars, q.align % 8 = 0 → q.base % 8 = 0) v hv
  · simp [Clusters.Tiles,launch]
  · intro h
    exact Bool.false_ne_true h |>.elim
  · simp [Realizable.Elements,launch]
  · intro v hv h
    rw [KDecoded.vars_none (show kernel.ext = none from rfl)] at hv
    have hp := (by decide +kernel : ∀ q ∈ kernel.V.vars, q.space = .param) v hv
    rw [hp] at h
    contradiction

private def noBulk (i : Instr Nat) : Prop :=
  ∀ dw sw d s sz b c g, i ≠ Instr.cpBulk dw sw d s sz b c g

theorem operands :
    ∀ gi ∈ code, Reader.Checked gi.2 ∧ Exist.independent gi.2 = true ∧ noBulk gi.2 := by
  simp [code,Reader.Checked,Reader.Raw,Exist.independent,noBulk,Instr.mask]

/-- These are all valid individual steps from arbitrary register states.
This is stronger than the trace fact about steps reachable from entry. -/
theorem actions (t : Thread a p) {s z : ExpLUT.S} {r : StepOut Loc}
    (hv : Valid ((launch a p).env kernel t.1 t.2) s r z) :
    Single.Writes (ProperRecord.Own (((launch a p).env kernel t.1 t.2).meet s.meets)) r := by
  unfold Valid at hv
  split at hv
  · rename_i g i line
    obtain ⟨checked,indep,nb⟩ := operands (g,i) (List.mem_of_getElem? line)
    obtain ⟨choice,h⟩ := hv
    simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,h⟩ := h
    split at h
    · exact ProperRecord.independent (Cluster.single (frame a p) t.1.isLt checked indep
        (fun _ _ _ _ _ _ _ _ e => False.elim (nb _ _ _ _ _ _ _ _ e)) h)
    · obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj h)
      exact ProperRecord.independent Single.silent
  · exact hv.elim

theorem fit (a : Address) (p : Packet) : Fit ((launch a p).prog kernel) := by
  refine {
    launch := (launch a p).prog_launch_of_tiles kernel (frame a p).tiles
    fails := .inl ⟨0,rfl⟩
    places := fun t u _ _ => singleton t u
    meets := ?_
    fresh := fun _ _ => rfl
    shared := ?_
    barriers := fun _ _ => ⟨rfl,fun _ _ _ => rfl⟩
    counts := counts_of_immediate (by rfl)
    words := Exist.Decoded.words
    locate := ?_
    widths := fun t _ _ _ h => Exist.Decoded.widths (actions t h).actions (fun _ => actions t h)
    nodup := ?_
    polls := ?_
    syncs := syncs_of_immediate (by rfl)
    aligned := ?_
    allocators := ?_
    cells := ?_
    pairs := ?_
    maps := Realizable.placed_of_code ?_ }
  · intro t u n m
    rw [singleton t u]
    change Loc.meet u.1 (u.2.val/32) n = Loc.meet u.1 (u.2.val/32) m ↔ n = m ∧ _
    simp [Warp]
  · intro t u _
    rw [singleton t u]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro t w n l he
    have h := Exist.Decoded.data (d := kernel) (Realizable.Layout.locate (ℓ := launch a p)
      (d := kernel) (c := t.1) (t := t.2) (w := w) (al := 1) (n := n) he)
    exact ⟨h.1,h.2.mpr⟩
  · intro t s r z hv
    have h := actions t hv
    refine ⟨fun x he => (h.actions _ he).proper,fun _ x hx => ?_⟩
    obtain ⟨bs,hbs,hy⟩ := List.mem_flatten.mp hx
    exact (h.work bs hbs x hy).2
  · intro t g i h
    have hi := (operands (g,i) h).2.1
    cases i <;> try trivial
  · intro t g sem w k d x xs cmp sg y j pos h
    change (g,Instr.casSpin sem w k d x xs cmp sg y j pos) ∈ code at h
    simp [code] at h
  · intro l h
    obtain ⟨c,rfl⟩ := Exist.Decoded.allocator h
    refine ⟨⟨_,rfl⟩,?_⟩
    intro hr
    obtain ⟨_,_,e⟩ := Exist.Decoded.round hr
    cases e
  · intro t x n g h
    change (g,Instr.alloc x n) ∈ code at h
    simp [code] at h
  · intro t u h
    have hn := ((launch a p).kenv kernel t.1 t.2).pair rfl
    change ((launch a p).env kernel t.1 t.2).pair = some u at h
    rw [hn] at h
    contradiction
  · change ∀ gi ∈ code, _
    simp [code]

/-- Genuine non-vacuity for the one-thread program in the execution model. -/
theorem exists_run (a : Address) {p : Packet} (h : p.Valid) :
    Realizable ((launch a p).prog kernel) :=
  Exist.realizable_of_safe (fit a p) (safe a h)

def Produces (a : Address) (p : Packet) (y : Nat) : Prop :=
  ∃ runs, ((launch a p).prog kernel).Complete runs ∧ ((launch a p).prog kernel).Runs runs ∧
    ∃ (E : Type) (X : Executions a p E),
      ((launch a p).prog kernel).Executes runs X ∧ X.Admitted ∧ Last X y

theorem produces_iff (a : Address) {p : Packet} (h : p.Valid) (y : Nat) :
    Produces a p y ↔ y = p.answer := by
  constructor
  · rintro ⟨runs,hc,_,E,X,hx,ha,hl⟩
    exact hl.determined (readback h hc hx ha)
  · rintro rfl
    obtain ⟨runs,hc,hr,E,X,hx,ha⟩ := exists_run a h
    exact ⟨runs,hc,hr,E,X,hx,ha,readback h hc hx ha⟩

#print axioms fit
#print axioms exists_run
#print axioms produces_iff

end VerifiedGate
