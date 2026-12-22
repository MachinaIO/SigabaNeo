import PE.ExpLUT.Practical.CircuitUniformLink

/-! A fixed-width vector is exactly the concatenation of its disjoint
blocks. Conversely these blocks determine the vector word, including
the otherwise unused padding. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

variable {α β : Type} {x y : List Bool}
theorem cut_len (x : List Bool) (h : a+b ≤ x.length) : (cut x a b).length = b := by
  simp only [cut,List.length_take,List.length_drop]; omega
theorem cut_adj (x : List Bool) (a b c : ℕ) :
    cut x a b ++ cut x (a+b) c = cut x a (b+c) := by
  simpa [cut,List.take_take,List.drop_take] using List.take_append_drop b ((x.drop a).take (b+c))

theorem cut_first (x y : List Bool) (h : x.length = a) : cut (x++y) 0 a = x := by
  subst a
  simp [cut]

theorem cut_rest (x y : List Bool) (h : x.length = a) (b c : ℕ) :
    cut (x++y) (a+b) c = cut y b c := by
  subst a
  simp [cut,←List.drop_drop]

theorem cut_unique (x y : List Bool) (hx : x.length = n*a) (hy : y.length = n*a)
    (e : ∀ i : Fin n, cut x (i.val*a) a = cut y (i.val*a) a) : x = y := by
  have g (j : ℕ) (hj : j ≤ n) : cut x 0 (j*a) = cut y 0 (j*a) := by
    induction j with
    | zero => simp [cut]
    | succ j ih =>
      rw [Nat.succ_mul,←cut_adj,←cut_adj,ih (by omega),Nat.zero_add,e ⟨j,hj⟩]
  simpa [cut,List.take_of_length_le hx.le,List.take_of_length_le hy.le] using g n le_rfl

theorem field_len (c : Codec α) : (c.vec n).bits = n*c.bits := by
  change (List.finRange n).length*c.bits = _
  rw [List.length_finRange]

theorem block (c : Codec α) (z : Fin n → α) (i : Fin n) :
    cut ((c.vec n).code.enc z) (i.val*c.bits) c.bits = c.code.enc (z i) := by
  have l : i.val < (Enum.list (α := Fin n)).length := by
    change i.val < (List.finRange n).length; simp
  have e := c.code.fun_block z i.val l
  have g : (Enum.list (α := Fin n))[i.val] = i := by change (List.finRange n)[i.val] = _; simp
  rw [g] at e
  exact e

theorem get_some (c : Codec α) (x : List Bool) (v : α) :
    c.get x = some v ↔ c.code.enc v = x := by
  constructor
  · unfold Codec.get
    split
    · rename_i h
      intro e
      rw [←Option.some.inj e,h.choose_spec]
    · simp
  · rintro rfl
    exact c.get_enc v

theorem invalid (c : Codec α) (x : List Bool) (e : x.length ≠ c.bits) : c.get x = none := by
  cases h : c.get x with
  | none => rfl
  | some v => exact (e (by rw [←(get_some c x v).mp h,c.code.length])).elim

end ExpLUTSaved.Uniform.Depth
