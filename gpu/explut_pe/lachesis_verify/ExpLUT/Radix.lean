import ExpLUT.Decompress
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.ValMinAbs

namespace ExpLUT

/-- The hypotheses for all calls to drop in the triangular loop. Each modulus
    indexes its residue and the appropriate column of the inverse table. -/
structure RadixTable (ds : List Nat) (inv : Nat → Nat → Nat) : Prop where
  moduli : ∀ d ∈ ds, Odd d ∧ 2*d < B
  inverses : ds.Pairwise fun d q => inv d q < q ∧ d * inv d q ≡ 1 [MOD q]

def radixDrop (inv : Nat → Nat → Nat) (v : Nat → Nat) (d q : Nat) : Nat :=
  shoup (dcInput (v q) (v d) d q) (inv d q) (inv d q * B / q) q

/-- Ring::center<false>. Keep the previous sign when the current digit is zero. -/
def radixSign (inv : Nat → Nat → Nat) : List Nat → (Nat → Nat) → Bool → Bool
  | [], _, neg => neg
  | d :: ds, v, neg =>
    radixSign inv ds (radixDrop inv v d) (if v d = 0 then neg else decide (d/2 < v d))

def radixBit (ds : List Nat) (inv : Nat → Nat → Nat) (v : Nat → Nat) : Nat :=
  if radixSign inv ds v false = radixSign inv ds (fun q => 2 * v q % q) false then 0 else 1

variable {inv : Nat → Nat → Nat} {ds : List Nat} {v : Nat → Nat}

private theorem oddProd (t : RadixTable ds inv) : Odd ds.prod := by
  induction ds with
  | nil => exact ⟨0, rfl⟩
  | cons d ds ih =>
    rw [List.prod_cons]
    exact (t.moduli d (.head _)).1.mul (ih ⟨fun q hq => t.moduli q (.tail _ hq),
      t.inverses.of_cons⟩)

/-- Centered division by d leaves a centered quotient for the remaining product.
    The strict inequalities use oddness to rule out both endpoint ties. -/
private theorem peel {z : Int} {d p : Nat} (hd : Odd d) (hp : Odd p)
    (hz : -(↑d * ↑p) < 2*z ∧ 2*z < ↑d * ↑p) :
    (-(d : Int) < 2 * (z - d * nearest d z) ∧ 2 * (z - d * nearest d z) < d) ∧
    (-(p : Int) < 2 * nearest d z ∧ 2 * nearest d z < p) := by
  have pos : (0 : Int) < d := by exact_mod_cast hd.pos
  have rem := Int.emod_add_mul_ediv (z + d/2) d
  have l := Int.emod_nonneg (z + d/2) pos.ne'
  have u := Int.emod_lt_of_pos (z + d/2) pos
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hj⟩ := hp
  have h : -(d : Int) < 2 * (z - d * nearest d z) ∧ 2 * (z - d * nearest d z) < d := by
    unfold nearest
    omega
  refine ⟨h, ?_, ?_⟩
  · by_contra hn
    have h' : 2 * nearest d z ≤ -(p : Int) - 1 := by omega
    linarith only [mul_le_mul_of_nonneg_left h' pos.le, hz.1, h.2]
  · by_contra hn
    have h' : (p : Int) + 1 ≤ 2 * nearest d z := by omega
    linarith only [mul_le_mul_of_nonneg_left h' pos.le, hz.2, h.1]

private theorem lastDigit {z : Int} {d r : Nat} (neg : Bool)
    (hr : (r : Int) = z % d) (h : -(d : Int) < 2*z ∧ 2*z < d) :
    (if r = 0 then neg else decide (d/2 < r)) =
      (if z = 0 then neg else decide (z < 0)) := by
  by_cases hn : z < 0
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)] at hr
    simp [show r ≠ 0 by omega, show z ≠ 0 by omega, hn, show d/2 < r by omega]
  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at hr
    simp [show r = 0 ↔ z = 0 by omega, hn, show ¬d/2 < r by omega]

/-- A centered integer represented by its residues has the sign of the last
    nonzero digit encountered. All inner updates use the word-level Shoup formula. -/
theorem radix_sign (t : RadixTable ds inv) (neg : Bool) (z : Int)
    (hz : -(ds.prod : Int) < 2*z ∧ 2*z < ds.prod)
    (hv : ∀ q ∈ ds, (v q : Int) = z % q) :
    radixSign inv ds v neg = if z = 0 then neg else decide (z < 0) := by
  induction ds generalizing neg z v with
  | nil =>
    simp only [List.prod_nil, Nat.cast_one] at hz
    simp [radixSign, show z = 0 by omega]
  | cons d ds ih =>
    have td := t.moduli d (.head _)
    have ts : RadixTable ds inv := ⟨fun q hq => t.moduli q (.tail _ hq), t.inverses.of_cons⟩
    rw [List.prod_cons, Nat.cast_mul] at hz
    obtain ⟨rem, bound⟩ := peel td.1 (oddProd ts) hz
    have hr := hv d (.head _)
    have step : ∀ q ∈ ds, (radixDrop inv v d q : Int) = nearest d z % q := by
      intro q hq
      have tq := ts.moduli q hq
      have pos : (0 : Int) < q := by exact_mod_cast tq.1.pos
      have hx := hv q (.tail _ hq)
      have hi := (List.pairwise_cons.mp t.inverses).1 q hq
      have lt : v q < q := by have := Int.emod_lt_of_pos z pos; omega
      have modEq : (v q : Int) ≡ z [ZMOD (q : Int)] := by
        rw [Int.ModEq, hx, Int.emod_emod]
      rw [radixDrop, dc_eq _ _ _ _ _ z lt tq.2 td.1 (by have := td.2; omega)
        modEq hr hi.1 hi.2, Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')]
    rw [radixSign, ih ts _ _ bound step]
    by_cases h : nearest d z = 0
    · simp only [h, mul_zero, sub_zero, ite_true] at rem ⊢
      exact lastDigit neg hr rem
    · have pos : (0 : Int) < d := by exact_mod_cast td.1.pos
      rcases lt_or_gt_of_ne h with hl|hl
      · have hn : z < 0 := by
          have h' : nearest d z ≤ -1 := by omega
          linarith only [mul_le_mul_of_nonneg_left h' pos.le, rem.2, pos]
        simp [h, hl, hn, hn.ne]
      · have hn : 0 < z := by
          have h' : 1 ≤ nearest d z := by omega
          linarith only [mul_le_mul_of_nonneg_left h' pos.le, rem.1, pos]
        simp [h, hl.not_gt, hn.ne', hn.not_gt]

private theorem signCanonical (t : RadixTable ds inv) {x : Nat} (hx : x < ds.prod)
    (hv : ∀ q ∈ ds, v q = x % q) :
    radixSign inv ds v false = decide (ds.prod < 2*x) := by
  obtain ⟨k, hk⟩ := oddProd t
  by_cases hn : ds.prod < 2*x
  · have rep : ∀ q ∈ ds, (v q : Int) = ((x : Int) - ds.prod) % q := by
      intro q hq
      have div := List.dvd_prod hq
      rw [hv q hq]
      rw [Int.natCast_emod, Int.sub_emod, Int.emod_eq_zero_of_dvd
        (show (q : Int) ∣ (ds.prod : Int) by exact_mod_cast div),
        sub_zero, Int.emod_emod]
    rw [radix_sign t false ((x : Int) - ds.prod) (by omega) rep]
    simp only [show (x : Int) - ds.prod ≠ 0 by omega, ite_false,
      show (x : Int) - ds.prod < 0 by omega, hn]
  · have rep : ∀ q ∈ ds, (v q : Int) = (x : Int) % q := by
      intro q hq
      rw [hv q hq, Int.natCast_emod]
    rw [radix_sign t false x (by omega) rep]
    simp [hn]

/-- The two sign computations implement the quarter threshold on canonical CRT
    representatives. No bound on the product of the moduli in machine words is needed. -/
theorem radix_decision (t : RadixTable ds inv) {x : Nat} (hx : x < ds.prod)
    (hv : ∀ q ∈ ds, v q = x % q) :
    radixBit ds inv v = if ds.prod ≤ 4 * min x (ds.prod - x) then 1 else 0 := by
  have h2 : ∀ q ∈ ds, 2 * v q % q = (2*x % ds.prod) % q := by
    intro q hq
    rw [hv q hq, Nat.mul_mod_mod, Nat.mod_mod_of_dvd _ (List.dvd_prod hq)]
  rw [radixBit, signCanonical t hx hv, signCanonical t (Nat.mod_lt _ (oddProd t).pos) h2]
  obtain ⟨k, hk⟩ := oddProd t
  by_cases h : 2*x < ds.prod
  · rw [Nat.mod_eq_of_lt h]
    simp only [decide_eq_decide]
    split_ifs <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega : ds.prod ≤ 2*x),
      Nat.mod_eq_of_lt (by omega : 2*x - ds.prod < ds.prod)]
    simp only [decide_eq_decide]
    split_ifs <;> omega

private theorem radixCoprime (t : RadixTable ds inv) : ds.Pairwise Nat.Coprime :=
  t.inverses.imp fun {_ _} h => Nat.coprime_of_mul_modEq_one _ h.2

/-- Canonical CRT reconstruction for the constant coefficient. -/
def radixCRT (t : RadixTable ds inv) (v : Nat → Nat) : Nat :=
  (Nat.chineseRemainderOfList v id ds (radixCoprime t)).val

private theorem radixCRT_residue (t : RadixTable ds inv) (hv : ∀ q ∈ ds, v q < q) :
    ∀ q ∈ ds, v q = radixCRT t v % q := by
  intro q hq
  have hr : radixCRT t v % q = v q % q :=
    (Nat.chineseRemainderOfList v id ds (radixCoprime t)).property q hq
  rw [hr, Nat.mod_eq_of_lt (hv q hq)]

/-- The representation invariant at each successive triangular row. -/
theorem radixDrop_lt {d : Nat} (t : RadixTable (d :: ds) inv)
    (hv : ∀ q ∈ d :: ds, v q < q) : ∀ q ∈ ds, radixDrop inv v d q < q := by
  intro q hq
  have rep := radixCRT_residue t hv
  have td := t.moduli d (.head _)
  have tq := t.moduli q (.tail _ hq)
  have hi := (List.pairwise_cons.mp t.inverses).1 q hq
  have hx : (v q : Int) ≡ (radixCRT t v : Int) [ZMOD (q : Int)] := by
    apply Int.natCast_modEq_iff.mpr
    rw [rep q (.tail _ hq)]
    exact Nat.mod_modEq _ _
  have hr : (v d : Int) = (radixCRT t v : Int) % d := by
    rw [rep d (.head _), Int.natCast_emod]
  rw [radixDrop, dc_eq _ _ _ _ _ _ (hv q (.tail _ hq)) tq.2 td.1
    (by have := td.2; omega) hx hr hi.1 hi.2]
  have pos : (0 : Int) < q := by exact_mod_cast tq.1.pos
  have := Int.emod_lt_of_pos (nearest d (radixCRT t v)) pos
  omega

/-- The exact threshold used by SigabaNeo.Lattices.decodeZMod, applied to the
    CRT reconstruction of arbitrary canonical input residues. -/
theorem radix_decodeZMod (t : RadixTable ds inv) (hv : ∀ q ∈ ds, v q < q) :
    radixBit ds inv v =
      (decide ((ds.prod : Int) ≤ 4 * |(radixCRT t v : ZMod ds.prod).valMinAbs|)).toNat := by
  have hn : ∀ i ∈ ds, id i ≠ 0 := fun i hi => (t.moduli i hi).1.pos.ne'
  have hx : radixCRT t v < ds.prod := by
    simpa [radixCRT] using Nat.chineseRemainderOfList_lt_prod v id ds (radixCoprime t) hn
  have rep := radixCRT_residue t hv
  let _ : NeZero ds.prod := ⟨(oddProd t).pos.ne'⟩
  rw [radix_decision t hx rep, Int.abs_eq_natAbs, ZMod.valMinAbs_natAbs_eq_min,
    ZMod.val_natCast, Nat.mod_eq_of_lt hx]
  split
  · rw [decide_eq_true (by omega)]; rfl
  · rw [decide_eq_false (by omega)]; rfl

#print axioms radixDrop_lt
#print axioms radix_sign
#print axioms radix_decision
#print axioms radix_decodeZMod
end ExpLUT
