import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Leader
import SigabaNeoStd.GPU.PTX.Block.MaximumPrefix
import SigabaNeoStd.GPU.PTX.Block.MaximumLift
import SigabaNeoStd.GPU.PTX.Block.MaximumMemory

/-! # Reductions whose leaders publish concurrent maxima -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum

open PtxSym PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Block.Maximum

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

variable {n : ℕ} {P : Machine (CTA n)} {C : List PInstr} {p : Ports}
    {c : Fin n} {i : Fin 8} {rs : SymRegs} {v : ℕ → ℤ} {N : Mem}
    {α : Type} [SemilatticeSup α] [OrderBot α] {w : Target α} {cap : α}
    {result : CTA n → α} {f : Files n} {S : WriteSet}

def Update (P : Machine (CTA n)) (p : Ports) (c : Fin n) (rs : SymRegs)
    (v : ℕ → ℤ) (N : Mem) (w : Target α) (result : CTA n → α) (S : WriteSet) :=
  ∀ t, blockOf c t → ∀ s z, Abs s p.result.pc (regs p p.result t.2.val z rs) →
    (t.2.val = 0 → z = Reduction.block v) →
      Maximum.Local P t w S blank N (halt P t) N s (result t)

theorem Remaining.update (a : Remaining P p c i rs v f N)
    (post : Update P p c rs v N w result S) (le : ∀ t, result t ≤ cap)
    (sep : ∀ l, w.owns l → ¬S l) :
    Run P (warpOf c i) 1 w cap result S blank ⟨f,N⟩ N := by
  classical
  let I := {t : CTA n // warpOf c i t}
  have parts : Partition (warpOf c i) S blank (fun (j : I) t => t = j.val)
      (fun _ => S) (fun _ => blank) :=
    ⟨fun t => ⟨fun h => ⟨⟨t,h⟩,rfl⟩,by rintro ⟨j,rfl⟩;exact j.property⟩,
      fun _ _ _ b d => Subtype.ext (b.symm.trans d),fun _ _ => id,fun _ => by simp [blank],
      fun _ _ _ h => h.elim⟩
  refine Run.promote (r := 0) (Run.parallel parts ?_ ?_) (by decide)
  · exact fun l h e => sep _ h (e.resolve_right (fun k => k.elim))
  · intro j
    obtain ⟨s,z,head,hs,hz⟩ := a j.val j.property
    have path := post _ j.property.1 _ z hs hz
    have first : PtxSym.Block.Segment P j.val S blank N (f j.val) N s :=
      .plain (Spec.inputs head (fun _ h => h.elim))
    exact (Maximum.Local.step first path).run sep (fun _ h => h.elim) (le j.val)
      (fun _ _ => rfl)

theorem Gather.update (b : Gather C p rs) (dev : Device P C) (snap : Snapshot c v N)
    (hs : ∀ t, blockOf c t → Abs (f t) (p.bar+1) (pins p t.2.val rs))
    (post : Update P p c rs v N w result S) (le : ∀ t, result t ≤ cap)
    (sep : ∀ l, w.owns l → ¬(area c l ∨ S l)) :
    Run P (blockOf c) 2 w cap result (fun l => area c l ∨ S l) blank ⟨f,N⟩ N := by
  let A := fun l => area c l ∨ S l
  have parts : Partition (blockOf c) A blank (warpOf c)
      (fun _ => A) (fun _ => blank) :=
    ⟨fun t => ⟨fun h => ⟨warpId t.2,h,rfl⟩,fun ⟨_,h⟩ => h.1⟩,
      fun _ _ _ a b => Fin.ext (a.2.symm.trans b.2),fun _ _ => id,
      fun _ => by simp [blank],fun _ _ _ h => h.elim⟩
  refine Run.promote (r := 1) (Run.parallel parts ?_ ?_) (by decide)
  · exact fun _ h e => sep _ h (e.resolve_right (fun k => k.elim))
  · intro i
    obtain ⟨u,r,hu⟩ := b.reduce dev snap hs i
    exact Run.before (r.inputs (fun _ => Or.inl)) (fun _ h => h.elim)
      (fun _ h => .inr (.inr h)) (fun _ _ _ => rfl)
      (hu.update post le (fun _ h k => sep _ h (.inr k)))

def published (W : CTA n → WriteSet) (c : Fin n) (l : Loc) := issued W c l ∨ area c l

variable {R : WriteSet} {W : CTA n → WriteSet} {x : ℕ → ℕ → ℤ}

theorem atomicGrid (dev : Device P C) (a : Scatter C p rs) (b : Gather C p rs)
    (free : Private R W) (init : ∀ c, Begin P p c rs (x c) R W N)
    (snap : ∀ c : Fin n, Snapshot c (x c) N)
    (post : ∀ c, Update P p c rs (x c) N w result S)
    (le : ∀ t, result t ≤ cap) (sep : ∀ l, w.owns l → ¬R l)
    (apart : ∀ c l, published W c l → ¬w.owns l)
    (same : ∀ l, S l → R l ∧ N l = P.init l) :
    Run P (fun _ => True) 2 w cap result (fun l => R l ∨ ∃ t, W t l)
      (fun l => ∃ c, published W c l) (initial P) N := by
  have d (i j : Fin n) (l : Loc) (a : published W i l)
      (z : (R l ∨ issued W j l) ∨ published W j l) : i = j := by
    have neq : ¬R l := a.elim (fun ⟨t,_,h⟩ => free.free t l h) (free.inputs _ _)
    have z' : published W j l := z.elim (fun v => .inl (v.resolve_left neq)) id
    rcases a with ⟨t,ht,h⟩|h <;> rcases z' with ⟨u,hu,k⟩|k
    · obtain rfl := free.unique t u _ h k
      exact ht.symm.trans hu
    · exact (free.outputs _ _ _ k h).elim
    · exact (free.outputs _ _ _ h k).elim
    · obtain ⟨_,h⟩ := h
      obtain ⟨_,k⟩ := k
      exact Fin.ext (distinct h k).1
  have parts : Partition (fun _ => True) (fun l => R l ∨ ∃ t, W t l)
      (fun l => ∃ c, published W c l) blockOf
      (fun c l => R l ∨ issued W c l) (published W) :=
    ⟨fun t => ⟨fun _ => ⟨t.1,rfl⟩,fun _ => trivial⟩,fun _ _ _ a b => (Eq.symm a).trans b,
      fun _ _ h => h.imp id (fun ⟨t,_,ht⟩ => ⟨t,ht⟩),fun _ => Iff.rfl,d⟩
  refine Run.parallel parts ?_ ?_
  · rintro l h ((r|⟨t,r⟩)|⟨c,r⟩)
    · exact sep l h r
    · exact apart t.1 l (.inl ⟨t,rfl,r⟩) h
    · exact apart c l r h
  · intro c
    obtain ⟨f,pre,ready⟩ := a.publish dev free (init c) (snap c)
    refine Run.before pre (apart c) (S:=fun l => area c l ∨ S l) ?_ ?_
      (b.update dev (snap c) ready (post c) le ?_)
    · rintro l (h|h)
      · exact .inl (.inr h)
      · exact .inr (.inl (same _ h).1)
    · rintro l (h|h) hn
      · exact (hn (.inr h)).elim
      · exact (same _ h).2
    · rintro l h (k|k)
      · exact apart c l (.inr k) h
      · exact sep l h (same _ k).1

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
