import PE.ExpLUT.Practical.CircuitUniformBinary
/-! Generate a root by repeated exact Q64 multiplication. The component
word sizes grow by at most 66 bits per step independently of the depth. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Binary
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM ComputableInPolyTime
open Tables FixedPoint
variable {A : Type} {E : A ↪ List Bool} {a b : A → ℤ}

def height (z : Point) := max z.1.natAbs.size z.2.natAbs.size

theorem size_point (z : Point) :
    (encPoint z).length ≤ 3*height z+4 := by
  simp only [encPoint,length_encPair,length_encIntBin,height]
  omega

theorem height_size (z : Point) : height z ≤ (encPoint z).length := by
  simp only [encPoint,length_encPair,length_encIntBin,height]
  omega

theorem mul_size (x y : ℤ) :
    (FixedPoint.mul 64 x y).natAbs.size ≤ x.natAbs.size+y.natAbs.size := by
  rw [FixedPoint.mul,Int.natAbs_tdiv]
  exact (Nat.size_le_size (Nat.div_le_self _ _)).trans (Int.size_natAbs_mul_le _ _)

theorem product_size (z w : Point) :
    height (Tables.product z w) ≤ height z+height w+1 := by
  unfold height Tables.product
  dsimp only
  apply max_le
  · exact (Int.size_natAbs_sub_le _ _).trans (by
      have := mul_size z.1 w.1
      have := mul_size z.2 w.2
      omega)
  · exact (Int.size_natAbs_add_le _ _).trans (by
      have := mul_size z.1 w.2
      have := mul_size z.2 w.1
      omega)

def power (d i : ℕ) := (fun z => Tables.product z (primitive d))^[i] ((2:ℤ)^64,0)

theorem power_height (d i : ℕ) : height (power d i) ≤ 65+i*66 := by
  induction i with
  | zero => change height (2^64,0) ≤ 65; decide
  | succ i ih =>
    have h := Nat.size_le_size (primitive_bound d).1
    have j := Nat.size_le_size (primitive_bound d).2
    have g : height (primitive d) ≤ 65 := by simp only [height,Nat.size_pow] at *; omega
    rw [power,Function.iterate_succ_apply']
    exact (product_size (power d i) _).trans (by omega)

theorem product_pt : ComputableInPolyTime (fun p : Point × Point => Tables.product p.2 p.1)
    (encPair encPoint encPoint) encPoint :=
  prod (intBin_sub' (mul_pt (by fun_prop) (by fun_prop)) (mul_pt (by fun_prop) (by fun_prop)))
    (intBin_add' (mul_pt (by fun_prop) (by fun_prop)) (mul_pt (by fun_prop) (by fun_prop)))

theorem power_pt {d i : A → ℕ} (hd : ComputableInPolyTime d E encUnary)
    (hi : ComputableInPolyTime i E encUnary) :
    ComputableInPolyTime (fun x => power (d x) (i x)) E encPoint := by
  have b : PolyBounded (fun x => (E x).length) i := by
    simpa only [encUnary_apply,List.length_replicate] using hi.polyBounded_length
  apply iterateWith (step := fun w z => Tables.product z w) (primitive_pt.comp hd)
    hi (const _) product_pt
    (((PolyBounded.const 3).mul ((PolyBounded.const 65).add (b.mul (.const 66)))).add (.const 4))
  intro x j l
  exact (size_point (power (d x) j)).trans (by have := power_height (d x) j; omega)

def quarter (z : Point) := (-z.2,z.1)

theorem turn_eq (z : Point) (i : ℕ) : quarter^[i] z = Tables.turn i z := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih]; rfl

theorem quarter_size (z : Point) (i : ℕ) : height (quarter^[i] z) = height z := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (show height (quarter (quarter^[i] z)) = height (quarter^[i] z) by
      simp [quarter,height,max_comm]).trans ih

theorem turn_pt {i : A → ℕ} {z : A → Point} (hi : ComputableInPolyTime i E encUnary)
    (hz : ComputableInPolyTime z E encPoint) :
    ComputableInPolyTime (fun x => turn (i x) (z x)) E encPoint := by
  have q : ComputableInPolyTime quarter encPoint encPoint :=
    prod (intBin_neg.comp (snd _ _)) (fst _ _)
  simp only [←turn_eq]
  apply ComputableInPolyTime.iterate hi hz q
    (((PolyBounded.const 3).mul hz.polyBounded_length).add (.const 4))
  intro x j _
  refine (size_point _).trans ?_
  rw [quarter_size]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (height_size _)) _

theorem powers_eq (n d i : ℕ) (l : i ≤ n) :
    (powers n d)[i]?.getD (0,0) = power d i := by
  have h : i < (powers n d).size := by simp [powers]; omega
  rw [Array.getElem?_eq_getElem h,Option.getD_some]
  unfold powers at h ⊢
  dsimp only at h ⊢
  rw [List.getElem_toArray,List.getElem_scanl,List.take_replicate,min_eq_left l]
  clear h l
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ',List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
    unfold power
    rw [Function.iterate_succ_apply']

end ExpLUTSaved.Uniform.Binary
