import PE.ExpLUT.Practical.Correctness.Product

/-! Access to the actual compact block written by Enc. The slot, live column,
private digit and component are recovered from the flattened offset.
Both component equations use the same bounded error from decompression. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

theorem flat_div {r m : ℕ} (a : ℕ) (hr : r < m) : (a*m+r)/m = a := by
  rw [mul_comm a, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]

theorem flat_lt {a n r m : ℕ} (ha : a < n) (hr : r < m) : a*m + r < n*m :=
  (Nat.add_lt_add_left hr (a*m)).trans_le (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ ha)

theorem offset_lt {a j d c : ℕ} (ha : a < p.ell+(p.B-1)*p.r)
    (hj : j < m p) (hd : d < p.tau) (hc : c < 2) :
    offset p a j d c < companions p := flat_lt (flat_lt (flat_lt ha hj) hd) hc

theorem mask_coprime (h : p.AlgOK) (a : ℕ) : (mask p a).Coprime p.n := by
  rw [mask]
  split
  · exact Nat.coprime_one_left _
  · exact Extension.group_coprime h _

/-- The two live compressed columns have different masked messages. -/
def raw (K : PK p) (C : CT p) (a j d : ℕ) (u e : Big p) (c : ℕ) : Big p :=
  let t := offset p a j d c
  let v := (p.p : ZMod p.Q) • Dc.reduce p.Q (digit p d (bottom K C a j))
  negacyclicMul u ((toPublic K).compressed 0 t) + (toPublic K).compressed 1 t + e -
    (if c = 0 then negacyclicMul u v else v)

theorem compact_at (K : PK p) (x : Attr p) (b : Bool) (s : Big p) (E : CT p)
    {a j d c : ℕ} (ha : a < p.ell+(p.B-1)*p.r) (hj : j < m p)
    (hd : d < p.tau) (hc : c < 2) :
    let C := encrypt K x b s E
    let t := offset p a j d c
    atD C.2.2.2.2.2 t = raw K C a j d (autCoeffs p.n (mask p a) s) (atD E.2.2.2.2.2 t) c := by
  let t := offset p a j d c
  have ht : t < companions p := offset_lt ha hj hd hc
  have h1 : t/2 = (a*m p+j)*p.tau+d := flat_div _ hc
  have h2 : t/2/p.tau = a*m p+j := by rw [h1, flat_div _ hd]
  have h3 : t/2/p.tau/m p = a := by rw [h2, flat_div _ hj]
  have h4 : t/2/p.tau%m p = j := by rw [h2, Nat.mul_add_mod_of_lt hj]
  have h5 : t/2%p.tau = d := by rw [h1, Nat.mul_add_mod_of_lt hd]
  have h6 : t%2 = c := Nat.mul_add_mod_of_lt hc
  change atD (encrypt K x b s E).2.2.2.2.2 t = _
  rw [atD, dite_eq_left ht]
  let C := encrypt K x b s E
  let u := autCoeffs p.n (mask p (t/2/p.tau/m p)) s
  let v := (p.p : ZMod p.Q) • Dc.reduce p.Q (digit p (t/2%p.tau)
    (bottom K C (t/2/p.tau/m p) (t/2/p.tau%m p)))
  change negacyclicMul u ((toPublic K).compressed 0 t) + (toPublic K).compressed 1 t +
    E.2.2.2.2.2 ⟨t,ht⟩ - (if t%2 = 0 then negacyclicMul u v else v) =
    raw K C a j d (autCoeffs p.n (mask p a) s) (atD E.2.2.2.2.2 t) c
  dsimp only [u,v]
  rw [h3, h4, h5, h6, atD, dite_eq_left ht]
  rfl

def companion (K : PK p) (C : CT p) (a j d : ℕ) : Pair p :=
  (fun r k => dc p ((toPublic K).compressed r (offset p a j d (k/p.tau))) (k%p.tau),
   fun k => dc p (atD C.2.2.2.2.2 (offset p a j d (k/p.tau))) (k%p.tau))

theorem companion_enc (H : Fits p) (K : PK p) (x : Attr p) (b : Bool)
    (s : Big p) (E : CT p) (hs : cnorm (pol s) ≤ 1) (he : Fresh E)
    {a j d : ℕ} (ha : a < p.ell+(p.B-1)*p.r) (hj : j < m p) (hd : d < p.tau) :
    let C := encrypt K x b s E
    let z := aut p.n (mask p a) (S p s)
    Encoded p (companion K C a j d) z z (pol (Compact.dec p d (bottom K C a j))) (dcBound p) := by
  let C := encrypt K x b s E
  let u := autCoeffs p.n (mask p a) s
  let v := digit p d (bottom K C a j)
  let A := fun r c => (toPublic K).compressed r (offset p a j d c)
  let F := fun c => atD E.2.2.2.2.2 (offset p a j d c)
  have hu : cnorm (pol u) ≤ 1 := by
    rw [show pol u = aut p.n (mask p a) (pol s) from rfl, cnorm_aut (mask_coprime H.alg a)]
    exact hs
  have hF (c) : cnorm (pol (F c)) ≤ p.errorCutoff := atD_bound _ he.compact _
  have hz (q : ℕ) : Dc.reduce q (0 : Dc.Vec p.n) = 0 := by funext i; simp [Dc.reduce]
  have h₀ (k : Fin p.tau) := compact_error H u (A 0 0) (A 1 0) (F 0)
    (raw K C a j d u (F 0) 0) v 0 hu (hF 0) (by
      simp only [raw, A, v, ite_true, hz, smul_zero, sub_zero, negacyclicMul_sub]
      abel) k
  have h₁ (k : Fin p.tau) := compact_error H u (A 0 1) (A 1 1) (F 1)
    (raw K C a j d u (F 1) 1) 0 v hu (hF 1) (by
      simp only [raw, A, v, one_ne_zero, ite_false, hz, smul_zero, sub_zero]
      abel) k
  dsimp only
  rw [← S_aut (mask_coprime H.alg a)]
  intro i hi
  unfold m at hi
  rcases lt_or_ge i p.tau with h|h
  · let k : Fin p.tau := ⟨i,h⟩
    change cnorm (error p (companion K C a j d) (S p u) (S p u) (pol (Dc.reduce p.q v)) k) ≤ _
    rw [error, msg_left, form]
    simp only [companion, Nat.div_eq_of_lt k.isLt, Nat.mod_eq_of_lt k.isLt,
      show atD C.2.2.2.2.2 (offset p a j d 0) = raw K C a j d u (F 0) 0 from
        compact_at K x b s E ha hj hd (by decide)]
    have hv := h₀ k
    rw [hz, pol_zero, add_zero] at hv
    refine le_trans (le_of_eq (congrArg cnorm ?_)) hv
    dsimp only [A, g, publicGadget]
    ring
  · let k : Fin p.tau := ⟨i-p.tau,by omega⟩
    have eq : i = p.tau+k.val := (Nat.add_sub_of_le h).symm
    have e1 : (p.tau+k.val)/p.tau = 1 := by
      rw [Nat.add_div_left _ (tau_pos H.alg), Nat.div_eq_of_lt k.isLt, zero_add]
    change cnorm (error p (companion K C a j d) (S p u) (S p u) (pol (Dc.reduce p.q v)) i) ≤ _
    rw [eq, error, msg_right, form]
    simp only [companion, e1, Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt,
      show atD C.2.2.2.2.2 (offset p a j d 1) = raw K C a j d u (F 1) 1 from
        compact_at K x b s E ha hj hd (by decide)]
    have hv := h₁ k
    rw [hz, pol_zero, mul_zero, zero_add] at hv
    refine le_trans (le_of_eq (congrArg cnorm ?_)) hv
    dsimp only [A, g, publicGadget]
    ring

#print axioms compact_at
#print axioms companion_enc
end
end AdvancedEncryption.ExpLUT.Practical.Correctness
