import PE.ExpLUT.Practical.Correctness.Layout

/-! The initial ciphertext, live input slots and every sorted helper row.
The inverse helper supplies the bottom row at each switching slot. Its
secret cancels by the exact order of the automorphism subgroup. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

def helperPair (K : PK p) (C : CT p) (k : ℕ) : Pair p :=
  ((toPublic K).H k, fun j => atD C.2.2.2.1 (base p k j))

theorem act_msg {k : ℕ} (hk : Odd k) (s : RingOf p) (j : ℕ) :
    aut p.n k (msg p s j) = msg p (aut p.n k s) j := by
  rw [msg, msg, aut_add, aut_mul hk, aut_gad, aut_gad]

theorem init_enc (K : PK p) (x : Attr p) (b : Bool) (s : Big p) (E : CT p) (he : Fresh E) :
    Encoded p ((toPublic K).init, atD (encrypt K x b s E).2.2.1) (S p s) (S p s) 1
      p.errorCutoff := by
  intro j hj
  refine le_trans (le_of_eq (congrArg cnorm ?_)) (he.init ⟨j,hj⟩)
  simp only [error, atD, dite_eq_left hj, encrypt, form, msg, pol_sub, pol_mul, pol_add,
    pol_aut, aut_one, S]
  ring

theorem helper_enc (K : PK p) (x : Attr p) (b : Bool) (s : Big p) (E : CT p) (he : Fresh E)
    {k : ℕ} (hk : k ∈ p.helperIndices) :
    Encoded p (helperPair K (encrypt K x b s E) k) (S p s) (aut p.n k (S p s)) 1 p.errorCutoff := by
  intro j hj
  have ht : base p k j < helpers p := flat_lt (List.idxOf_lt_length_iff.mpr hk) hj
  have h0 : base p k j / m p = p.helperIndices.idxOf k := flat_div _ hj
  have h1 : base p k j % m p = j := Nat.mul_add_mod_of_lt hj
  refine le_trans (le_of_eq (congrArg cnorm ?_)) (he.helper ⟨_,ht⟩)
  simp only [error, helperPair, atD, dite_eq_left ht, encrypt, h0, h1,
    List.getElem?_idxOf hk, Option.getD_some, form, msg, pol_sub, pol_mul, pol_add, pol_aut, S]
  ring

theorem input_symbol (K : PK p) (x : Attr p) (b : Bool) (s : Big p) (E : CT p) (he : Fresh E)
    (a : Fin p.ell) :
    HasSymbol K (encrypt K x b s E) a (S p s) (S p s) (monoX p.n ^ (p.w * (x a).val)) := by
  intro j hj
  have ht : a.val*m p+j < p.ell*(2*p.tau) := flat_lt a.isLt hj
  have h0 : (a.val*m p+j)/m p = a.val := flat_div _ hj
  have h1 : (a.val*m p+j)%m p = j := Nat.mul_add_mod_of_lt hj
  refine le_trans (le_of_eq (congrArg cnorm ?_)) (he.top ⟨_,ht⟩)
  simp only [symbolError, bottom, ite_eq_left a.isLt, atD, dite_eq_left ht, encrypt, h0, h1,
    dite_eq_left a.isLt, msg, pol_add, pol_sub, pol_mul, pol_mono, map_one, pol_aut, aut_one, S]
  ring

theorem switch_symbol (h : p.AlgOK) (K : PK p) (x : Attr p) (b : Bool)
    (s : Big p) (E : CT p) (he : Fresh E) {a : ℕ} (ha : p.ell ≤ a)
    (hm : switchExponent p a ∈ p.switchingExponents) :
    HasSymbol K (encrypt K x b s E) a (aut p.n (mask p a) (S p s)) (S p s) 1 := by
  intro j hj
  let e := switchExponent p a
  let k := group p (p.W-e)
  let C := encrypt K x b s E
  have hk := (helper_mem hm).2
  have hu : mask p a = group p e := ite_eq_right (Nat.not_lt.mpr ha)
  have hi : aut p.n (mask p a) (aut p.n k (S p s)) = S p s := by
    rw [hu]
    exact congrArg pol (GeneratedKey.inverse_action h ⟨e,(exp_bounds h hm).2⟩ (secret p s))
  have ho : Odd (mask p a) := hu ▸ GeneratedKey.group_odd h e
  let v := error p (helperPair K C k) (S p s) (aut p.n k (S p s)) 1 j
  have hv : cnorm (-aut p.n (mask p a) v) ≤ p.errorCutoff := by
    rw [cnorm_neg, cnorm_aut (mask_coprime h a)]
    exact helper_enc K x b s E he hk j hj
  refine le_trans (le_of_eq (congrArg cnorm ?_)) hv
  have ht : (toPublic K).top a j = autCoeffs p.n (mask p a) ((toPublic K).H k 0 j) := by
    simp only [toPublic, ite_eq_right (Nat.not_lt.mpr ha)]
    rfl
  have hb : bottom K C a j =
      autCoeffs p.n (mask p a) ((toPublic K).H k 1 j - atD C.2.2.2.1 (base p k j)) := by
    rw [bottom, ite_eq_right (Nat.not_lt.mpr ha)]
  change symbolError K C a j (aut p.n (mask p a) (S p s)) (S p s) 1 = _
  simp only [symbolError, ht, hb, pol_aut, pol_sub, v, error, form, helperPair, one_mul,
    act_sub ho, aut_add, aut_mul ho, act_msg ho, hi]
  ring

theorem input_mul (H : Fits p) (K : PK p) (x : Attr p) (b : Bool)
    (s : Big p) (E : CT p) (hs : cnorm (pol s) ≤ 1) (he : Fresh E)
    (a : Fin p.ell) (A : Pair p) (u L : ℕ)
    (hA : Encoded p A (S p s) (S p s) (monoX p.n ^ u) L) :
    Encoded p (multiply K (encrypt K x b s E) a A) (S p s) (S p s)
      (monoX p.n ^ (u + p.w * (x a).val)) (mulBound p L) := by
  have hm : aut p.n (mask p a) (S p s) = S p s := by rw [mask, ite_eq_left a.isLt, aut_one]
  have hh := multiply_enc H K x b s E hs he (a := a.val) (by omega) A (S p s)
    (monoX p.n ^ (p.w * (x a).val)) u L (by rw [hm]; exact hA)
    (by rw [hm]; exact input_symbol K x b s E he a)
  rw [hm, ← pow_add] at hh
  exact hh

#print axioms init_enc
#print axioms helper_enc
#print axioms input_symbol
#print axioms switch_symbol
#print axioms input_mul
end
end AdvancedEncryption.ExpLUT.Practical.Correctness
