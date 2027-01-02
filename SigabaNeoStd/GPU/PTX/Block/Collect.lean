import SigabaNeoStd.GPU.PTX.Block.Segment

/-! # Combining independent CTAs with different final memory images -/

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-- The proof of each CTA provides its own state, including all completed
threads and the cells it wrote. The combined memory can be computed in any
way that gives these same cells and preserves the rest. -/
theorem collect {n m k : ℕ} {P : Machine (Fin n × Fin m)}
    {R W : Fin n → Loc → Prop} {N : Mem}
    (separate : ∀ i j l, W i l → R j l ∨ W j l → i = j)
    (allowed : ∀ i l, W i l → writable P k l)
    (outside : ∀ l, (∀ i, ¬W i l) → N l = P.init l)
    (each : ∀ i, ∃ y, Spec P (fun t => t.1 = i) 2 (R i) (W i) (initial P) y ∧
      (∀ a, (y.thread (i,a)).pc = (P.env (i,a)).code.length ∧ (y.thread (i,a)).fault = false) ∧
      ∀ l, W i l → y.mem l = N l) :
    Total P k (fun z => Ended P z ∧ z.mem = N) (initial P) := by
  choose ys go done eq using each
  let out : State (Fin n × Fin m) := ⟨fun t => (ys t.1).thread t,N⟩
  have ended : Ended P out := fun ⟨i,a⟩ => done i a
  have partition : Partition (fun _ => True) (fun _ => True) (fun l => ∃ i, W i l)
      (fun i (t : Fin n × Fin m) => t.1 = i) R W :=
    ⟨fun t => ⟨fun _ => ⟨t.1,rfl⟩,fun _ => trivial⟩,
      fun _ _ _ ht hu => ht.symm.trans hu,fun _ _ _ => trivial,fun _ => Iff.rfl,separate⟩
  have run : Spec P (fun _ => True) 2 (fun _ => True) (fun l => ∃ i, W i l) (initial P) out := by
    refine Spec.parallel partition (fun i => (go i).change (.refl _) ⟨?_,eq i⟩)
      (fun t _ => .inl (ended t).1)
    rintro ⟨c,a⟩ h
    change c = i at h
    subst c
    rfl
  exact run.terminal (fun l ⟨i,h⟩ => allowed i l h) ended
    (fun l h => outside l (fun i x => h ⟨i,x⟩))

end PtxSym.Block
