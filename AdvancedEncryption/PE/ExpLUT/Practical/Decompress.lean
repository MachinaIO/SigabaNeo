import PE.ExpLUT.Practical.Schedule
import SigabaNeoStd.Lattices.Automorphism.Norm

/-! Appendix B.1 and the successive centered RNS divisions in ring.cuh. -/
namespace AdvancedEncryption.ExpLUT.Practical.Dc

open SigabaNeo.Lattices

def nearest (p : ℕ) (z : ℤ) : ℤ := (z + (p : ℤ) / 2) / p

def dc (p q : ℕ) (z : ℤ) : ZMod q := nearest p z

variable {p : ℕ}

theorem nearest_bound (hp : Odd p) (z : ℤ) :
    2 * |z - (p : ℤ) * nearest p z| < (p : ℤ) := by
  have h : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have := Int.emod_add_mul_ediv (z + (p : ℤ) / 2) p
  have := Int.emod_nonneg (z + (p : ℤ) / 2) h.ne'
  have := Int.emod_lt_of_pos (z + (p : ℤ) / 2) h
  obtain ⟨m, hm⟩ := hp
  unfold nearest
  rw [abs_eq_max_neg]
  omega

theorem nearest_unique (hp : Odd p) (z t : ℤ)
    (h : 2 * |z - (p : ℤ) * t| < (p : ℤ)) : nearest p z = t := by
  have h' := nearest_bound hp z
  have pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  rw [abs_eq_max_neg] at h h'
  rcases lt_trichotomy (nearest p z) t with l|l|l
  · have := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) pos.le
    rw [mul_add, mul_one] at this
    omega
  · exact l
  · have := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) pos.le
    rw [mul_add, mul_one] at this
    omega

theorem nearest_neg (hp : Odd p) (z : ℤ) : nearest p (-z) = -nearest p z := by
  apply nearest_unique hp
  rw [mul_neg, ← neg_sub_neg, neg_neg, neg_neg, abs_sub_comm]
  exact nearest_bound hp z

theorem nearest_eq_round (hp : Odd p) (z : ℤ) :
    nearest p z = round ((z : ℚ) / p) := by
  have h := nearest_bound hp z
  rw [abs_eq_max_neg] at h
  have l : -(p : ℤ) < 2 * (z - (p : ℤ) * nearest p z) := by omega
  have u : 2 * (z - (p : ℤ) * nearest p z) < (p : ℤ) := by omega
  have pos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have l' : -(p : ℚ) < 2 * (z - (p : ℚ) * nearest p z) := by exact_mod_cast l
  have u' : 2 * (z - (p : ℚ) * nearest p z) < (p : ℚ) := by exact_mod_cast u
  symm
  rw [round_eq_iff, Set.mem_Ico, le_div_iff₀ pos, div_lt_iff₀ pos]
  constructor <;> linarith

theorem dc_period (hp : Odd p) (q : ℕ) (z t : ℤ) :
    dc p q (z + (p : ℤ) * q * t) = dc p q z := by
  have h : (p : ℤ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  unfold dc nearest
  rw [add_right_comm, mul_assoc, Int.add_mul_ediv_left _ _ h]
  simp

theorem dc_congr (hp : Odd p) {q : ℕ} {a b : ℤ}
    (h : (a : ZMod (p*q)) = b) : dc p q a = dc p q b := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  rw [Nat.cast_mul] at ht
  rw [show b = a + (p : ℤ) * q * t by omega, dc_period hp]

/-- Center the canonical residue of an integer, as in the CUDA kernel. -/
def centered (p : ℕ) (z : ℤ) : ℤ :=
  let r := z % p
  if r > (p : ℤ) / 2 then r - p else r

theorem centered_eq (hp : Odd p) (z : ℤ) :
    centered p z = z - (p : ℤ) * nearest p z := by
  have h : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have := Int.emod_add_mul_ediv z p
  have := Int.emod_nonneg z h.ne'
  have := Int.emod_lt_of_pos z h
  unfold centered
  dsimp only
  split
  · rw [nearest_unique hp z (z/p + 1) (by
      rw [mul_add, mul_one, abs_eq_max_neg]
      obtain ⟨m,hm⟩ := hp
      omega), mul_add, mul_one]
    omega
  · rw [nearest_unique hp z (z/p) (by
      rw [abs_eq_max_neg]
      obtain ⟨m,hm⟩ := hp
      omega)]
    omega

theorem centered_unique (hp : Odd p) (z r : ℤ)
    (h : (p : ℤ) ∣ z - r) (b : 2 * |r| < (p : ℤ)) : centered p z = r := by
  obtain ⟨t,ht⟩ := h
  rw [centered_eq hp, nearest_unique hp z t (by rw [show z - p*t = r by omega]; exact b)]
  omega

theorem dc_inverse (hp : Odd p) {q : ℕ} (h : p.Coprime q) (z : ℤ) :
    dc p q z = ((z : ZMod q) - centered p z) * (p : ZMod q)⁻¹ := by
  rw [centered_eq hp]
  push_cast
  rw [sub_sub_cancel, mul_comm (p : ZMod q), mul_assoc, ZMod.coe_mul_inv_eq_one p h, mul_one]
  rfl

/-- Successive nearest divisions are exact for odd factors. -/
theorem nearest_mul (hp : Odd p) {d : ℕ} (hd : Odd d) (z : ℤ) :
    nearest (p*d) z = nearest d (nearest p z) := by
  apply nearest_unique (hp.mul hd)
  let a := nearest p z
  let b := nearest d a
  have h : 2 * |a - (d : ℤ) * b| ≤ (d : ℤ) - 1 :=
    Int.le_sub_one_of_lt (nearest_bound hd a)
  have ht := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg p)
  have hs := nearest_bound hp z
  rw [Nat.cast_mul, show z - (p : ℤ)*d*b = z-p*a + p*(a-d*b) by ring]
  have tt := abs_add_le (z-p*a) ((p : ℤ)*(a-d*b))
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg p)] at tt
  change 2 * |z - (p : ℤ)*a| < (p : ℤ) at hs
  linarith

theorem nearest_fold (ps : List ℕ) (h : ∀ d ∈ ps, Odd d) (z : ℤ) :
    ps.foldl (fun v d ↦ nearest d v) z = nearest ps.prod z := by
  induction ps generalizing z with
  | nil => simp [nearest]
  | cons d ps ih =>
    have ht : ∀ e ∈ ps, Odd e := fun e he ↦ h e (List.mem_cons_of_mem _ he)
    have odd : Odd ps.prod := by
      clear ih h
      induction ps with
      | nil => simp
      | cons e l hi =>
        rw [List.prod_cons]
        exact (ht e (by simp)).mul (hi fun a ha ↦ ht a (by simp [ha]))
    rw [List.foldl_cons, ih ht, List.prod_cons, nearest_mul (h d (by simp)) odd]

theorem down_eq_dc (P : Params) (v : Compact.Big P) (i : Fin P.n) :
    down P v i = dc P.p P.q (v i).val := by
  unfold down dc nearest
  rw [← Int.cast_natCast, Int.natCast_div, Nat.cast_add, Int.natCast_div, Nat.cast_ofNat]

theorem down_lift (P : Params) (hp : Odd P.p) (hQ : 0 < P.Q) (v : Compact.Big P)
    (i : Fin P.n) (z : ℤ) (hz : (z : ZMod P.Q) = v i) : down P v i = dc P.p P.q z := by
  let _ : NeZero P.Q := ⟨hQ.ne'⟩
  rw [down_eq_dc]
  apply dc_congr hp
  change ((↑(v i).val : ℤ) : ZMod P.Q) = z
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, hz]

theorem compact_lift (P : Params) (hp : Odd P.p) (hQ : 0 < P.Q) (v : Compact.Big P)
    (d : ℕ) (i : Fin P.n) (z : ℤ) (hz : (z : ZMod P.Q) = v i) :
    Compact.dc P v d i =
      dc P.p P.q ((crtWeight P d : ZMod P.q).valMinAbs * z) := by
  unfold Compact.dc
  exact down_lift P hp hQ _ i _ (by rw [Int.cast_mul, hz])

theorem down_neg (P : Params) (hp : Odd P.p) (hQ : 0 < P.Q) (v : Compact.Big P) :
    down P (-v) = -down P v := by
  let _ : NeZero P.Q := ⟨hQ.ne'⟩
  funext i
  rw [down_lift P hp hQ (-v) i (-(v i).val : ℤ) (by simp), Pi.neg_apply,
    down_eq_dc]
  simp only [dc, nearest_neg hp, Int.cast_neg]

theorem down_aut (P : Params) (hp : Odd P.p) (hQ : 0 < P.Q) (v : Compact.Big P)
    {k : ℕ} (hk : k.Coprime P.n) :
    down P (autCoeffs P.n k v) = autCoeffs P.n k (down P v) := by
  funext i
  obtain ⟨j,rfl⟩ := (autPerm hk).surjective i
  rw [autPerm_apply, down_eq_dc, autCoeffs_autPos hk, autCoeffs_autPos hk]
  unfold autSign
  split
  · rw [one_mul, one_mul, down_eq_dc]
  · rw [neg_one_mul, neg_one_mul]
    simpa only [down_eq_dc, Pi.neg_apply] using congrFun (down_neg P hp hQ v) j

theorem compact_aut (P : Params) (hp : Odd P.p) (hQ : 0 < P.Q) (v : Compact.Big P)
    (d : ℕ) {k : ℕ} (hk : k.Coprime P.n) :
    Compact.dc P (autCoeffs P.n k v) d = autCoeffs P.n k (Compact.dc P v d) := by
  unfold Compact.dc
  rw [← down_aut P hp hQ _ hk]
  apply congrArg (down P)
  funext i
  obtain ⟨j,rfl⟩ := (autPerm hk).surjective i
  rw [autPerm_apply, autCoeffs_autPos hk, autCoeffs_autPos hk]
  ring

/-- An RNS state indexed by modulus. Only the not-yet-dropped and retained
limbs are read. The value at a dropped modulus is irrelevant. -/
abbrev Limbs := (l : ℕ) → ZMod l

/-- Drop one limb. The correction term accounts for the negative half of
the centered residues. -/
def drop (v : Limbs) (d : ℕ) : Limbs := fun l ↦
  let r := (v d).val
  (v l - r + (if r > d / 2 then (d : ZMod l) else 0)) * (d : ZMod l)⁻¹

theorem drop_eq {d l : ℕ} (hd : Odd d) (hl : d.Coprime l)
    (v : Limbs) (z : ℤ) (hz : v d = z) (hv : v l = z) :
    drop v d l = (nearest d z : ZMod l) := by
  let _ : NeZero d := ⟨hd.pos.ne'⟩
  change _ = dc d l z
  rw [dc_inverse hd hl]
  unfold drop centered
  dsimp only
  rw [hz, hv, ← ZMod.val_intCast]
  split_ifs <;> push_cast <;> first | omega | ring

theorem drop_fold {ps : List ℕ} (odd : ∀ d ∈ ps, Odd d)
    (pair : ps.Pairwise Nat.Coprime) (v : Limbs) (z : ℤ)
    (hv : ∀ d ∈ ps, v d = z) (l : ℕ) (hl : ∀ d ∈ ps, Nat.Coprime d l)
    (hz : v l = z) :
    ps.foldl drop v l = dc ps.prod l z := by
  unfold dc
  rw [← nearest_fold ps odd]
  induction ps generalizing v z with
  | nil => exact hz
  | cons d ps ih =>
    have hd := odd d (by simp)
    have hzd := hv d (by simp)
    obtain ⟨hdc,hp⟩ := List.pairwise_cons.mp pair
    rw [List.foldl_cons, List.foldl_cons]
    exact ih (fun e he ↦ odd e (by simp [he])) hp (drop v d) (nearest d z)
      (fun e he ↦ drop_eq hd (hdc e he) v z hzd (hv e (by simp [he])))
      (fun e he ↦ hl e (by simp [he])) (drop_eq hd (hl d (by simp)) v z hzd hz)

/-- The exact kernel loop. Multiply the input and lifted gadget before
dropping auxiliary limbs in reverse order, reading any retained limb. -/
theorem kernel_eq (ps : List ℕ) (odd : ∀ d ∈ ps, Odd d)
    (pair : ps.Pairwise Nat.Coprime) (z g : ℤ) (l : ℕ)
    (hl : ∀ d ∈ ps, Nat.Coprime d l) :
    ps.reverse.foldl drop (fun m ↦ (z : ZMod m) * g) l = dc ps.prod l (z * g) := by
  have pair' : ps.reverse.Pairwise Nat.Coprime := by
    rw [List.pairwise_reverse]
    exact pair.imp fun h ↦ h.symm
  rw [drop_fold (fun d hd ↦ odd d (List.mem_reverse.mp hd)) pair' _ (z*g)
    (fun _ _ ↦ (Int.cast_mul _ _).symm) l (fun d hd ↦ hl d (List.mem_reverse.mp hd))
    (Int.cast_mul _ _).symm, List.prod_reverse]

end AdvancedEncryption.ExpLUT.Practical.Dc
