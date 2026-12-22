import PE.ExpLUT.Practical.CircuitUniformSchedule

/-! The same success bit selects all bits of a candidate. If every
candidate fails, the last word remains and its next read also fails. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

open Cslib.Probability
variable {b m : ℕ} {f : Flags m} {a w : List Bool} {d : ℕ → Location m}

theorem best_zero : best f a w d 0 = pick w (d 0) := rfl

theorem best_succ (r : ℕ) :
    best f a w d (r+1) =
      prefer f a w (d 0) (best f a w (fun j => d (j+1)) r) := by
  simp only [best,List.range_succ_eq_map,List.map_cons,List.map_map,List.foldr_cons]
  rfl

theorem best_fixed (i : Fin m) (v : Bool) (e : ∀ j, pick w (d j) i = v) (r : ℕ) :
    best f a w d r i = v := by
  induction r generalizing d with
  | zero => exact e 0
  | succ r ih =>
    rw [best_succ,prefer]
    split
    · exact e 0
    · exact ih (fun j => e (j+1))

def block (l : Fin b → Fin m) (x : Word m) : BitString b := fun i => x (l i)

theorem best_block {α : Type} (l : Fin b → Fin m) (read : BitString b → Option α)
    (e : ∀ j i, f a (List.ofFn (pick w (d j))) (l i) =
      (read (block l (pick w (d j)))).isSome) (r : ℕ) :
    read (block l (best f a w d r)) =
      Extension.first (r+1) (fun j => read (block l (pick w (d j.val)))) := by
  induction r generalizing d with
  | zero =>
    rw [best_zero,Extension.first,Fin.val_zero]
    cases read (block l (pick w (d 0))) <;> rfl
  | succ r ih =>
    rw [best_succ,Extension.first,Fin.val_zero]
    cases h : read (block l (pick w (d 0))) with
    | none =>
      have k : block l (prefer f a w (d 0) (best f a w (fun j => d (j+1)) r)) =
          block l (best f a w (fun j => d (j+1)) r) := by
        funext i
        simp [block,prefer,e 0 i,h]
      rw [k]
      exact ih (fun j i => e (j+1) i)
    | some v =>
      have k : block l (prefer f a w (d 0) (best f a w (fun j => d (j+1)) r)) =
          block l (pick w (d 0)) := by
        funext i
        simp [block,prefer,e 0 i,h]
      rw [k,h]

theorem slice_block {start : ℕ} (l : Fin b → Fin m) (e : ∀ i, (l i).val = start+i.val) (x : Word m) :
    Extension.slice (List.ofFn x) start b = block l x := by
  funext i
  have g : start+i.val < m := (e i) ▸ (l i).isLt
  simp only [Extension.slice,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left g,
    Option.getD_some,block]
  exact congrArg x (Fin.ext (e i).symm)

theorem off_add (b i j : ℕ) (h : j < b) : (i*b+j)/b = i := by
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega : 0 < b),Nat.div_eq_of_lt h,Nat.zero_add]

end ExpLUTSaved.Uniform.Batch
