import PE.ExpLUT.Family.LayerKeyTables

set_option backward.isDefEq.respectTransparency false

namespace AdvancedEncryption.ExpLUT.LayerFamily

open SigabaNeo.Lattices.Algo PE.BranchingProgram

private def stateAt {S : ℕ} (hS : 0 < S) (u : ℕ) : Fin S := ⟨u%S, Nat.mod_lt _ hS⟩
private def byteAt (S u : ℕ) : Symbol w8 := ⟨(u/S)%(2^w8.bits), Nat.mod_lt _ (by decide)⟩

/-- A transition row encodes a single layer; its width depends only on the state count. -/
def transitionRow {S : ℕ} (hS : 0 < S) (f : Fin S → Symbol w8 → Fin S) :=
  concatN (2^address S) fun u => toBits (address S) (f (stateAt hS u) (byteAt S u)).val

def outputRow {S : ℕ} (hS : 0 < S) (f : Fin S → Symbol w8 → Bool) :=
  (List.range (2^address S)).map fun u => f (stateAt hS u) (byteAt S u)

theorem transitionRow_length {S} (hS : 0 < S) (f) :
    (transitionRow hS f).length = 2^address S * address S :=
  length_concatN (by simp)

theorem outputRow_length {S} (hS : 0 < S) (f) :
    (outputRow hS f).length = 2^address S := by simp [outputRow]

private theorem concat_add (n m : ℕ) (f : ℕ → List Bool) :
    concatN (n+m) f = concatN n f ++ concatN m (fun j => f (n+j)) := by
  induction m with
  | zero => simp [concatN]
  | succ m ih => rw [Nat.add_succ,concatN,ih,concatN,List.append_assoc]

private theorem concat_blocks (n w : ℕ) (f : ℕ → List Bool) :
    concatN (n*w) f = concatN n (fun i => concatN w (fun u => f (i*w+u))) := by
  induction n with
  | zero => simp [concatN]
  | succ n ih => rw [Nat.succ_mul,concat_add,ih,concatN]

/-- The public table is a concatenation of independently encoded transition rows and
one output row. This also applies when the output is the only layer. -/
theorem matrixTableWord_rows {S t : ℕ} (hS : 0 < S) (F : Growing.Program S (t+1)) :
    matrixTableWord hS F =
      (List.finRange t).flatMap (fun i => transitionRow hS (F.step i)) ++ outputRow hS F.out := by
  dsimp only [matrixTableWord]

  apply congrArg₂ List.append
  · rw [flatMap_finRange,concat_blocks]
    apply concatN_congr
    intro i hi
    rw [dite_eq_left hi]
    apply concatN_congr
    intro u hu
    have pos := Nat.two_pow_pos (address S)
    rw [Nat.mul_comm i, Nat.mul_add_div pos, Nat.div_eq_of_lt hu, Nat.add_zero,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hu]
    change toBits _ ((GrowingBP.program hS F).table i u) = _
    simp only [BP.table,GrowingBP.program,dite_eq_left hi,stateAt,byteAt,Nat.mod_mod]
  · apply List.map_congr_left
    intro u _
    change decide ((GrowingBP.program hS F).table t u = 1) = _
    simp only [BP.table,GrowingBP.program,lt_irrefl,dite_false,stateAt,byteAt,Nat.mod_mod]
    split <;> simp_all

end AdvancedEncryption.ExpLUT.LayerFamily
