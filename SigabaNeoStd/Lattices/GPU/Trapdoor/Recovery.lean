import SigabaNeoStd.Lattices.GPU.Trapdoor.Preimage
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Products

/-!
# Signed recovery of the trapdoor correction

`finish_kernel` in `cuda/operations.cuh` reads the correction `X z` as canonical residues
modulo `q = 2013265921` and, when `corrections = 2`, modulo `aux = 1811939329`. It
recovers the signed coordinate with `centered` or `recover` and adds the proposal.

The definitions below follow the C expressions literally. Unsigned operations wrap at
their width. Signed operations are integer operations, and the range theorems show that
they stay inside the signed type, so no wrap occurs.

* `centered_eq`, `recover_eq`: the signed coordinate is recovered from its residues.
* `difference_eq`, `product_lt`, `lift_range`, `recover_range`: intermediate widths.
* `finish_eq`, `finish_generated`: the branch chosen by `corrections` in `cuda/mp12.cuh`
  recovers every coordinate of the correction of a generated trapdoor.
* `samplePre_finish`: both output blocks hold the signed sum in 64 bits.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Recovery

open SigabaNeo.Lattices.RingMatrix (flatVec)

open SigabaNeo.Lattices.Trapdoor.MP12 Matrix Cslib

/-- `q` in `mp12.cuh`. -/
def q : ℕ := 2013265921

/-- `aux` in `mp12.cuh`. -/
def aux : ℕ := 1811939329

/-- Conversion to `uint32_t`. -/
def u32 (x : ℤ) : ℕ := (x % 2^32).toNat

/-- Conversion of an unsigned word to `int32_t`. -/
def i32 (a : ℕ) : ℤ := if a % 2^32 < 2^31 then (a % 2^32 : ℕ) else (a % 2^32 : ℕ) - 2^32

/-- `centered` in `operations.cuh`. -/
def centered (a : ℕ) : ℤ := i32 a - if q / 2 < a then i32 q else 0

/-- `residue` in `operations.cuh`, with the wrapping `uint32_t` addition. -/
def residue (x : ℤ) (p : ℕ) : ℕ := if x < 0 then (u32 x + p) % 2^32 else u32 x

/-- The `uint32_t` expression `a+aux-b`. -/
def difference (a b : ℕ) : ℕ := ((a + aux) % 2^32 + (2^32 - b % 2^32)) % 2^32

/-- The `uint64_t` expression `(uint64_t(a+aux-b)*9) % aux`. -/
def digit (a b : ℕ) : ℕ := difference a b * 9 % 2^64 % aux

/-- `lift` in `recover`. -/
def lift (a b : ℕ) : ℤ := a + q * digit a b

/-- `recover` in `operations.cuh`. -/
def recover (a b : ℕ) : ℤ :=
  if ((q : ℤ) * aux) / 2 < lift a b then lift a b - (q : ℤ) * aux else lift a b

/-! ## One limb -/

theorem i32_eq {a : ℕ} (h : a < 2^31) : i32 a = a := by
  unfold i32
  omega

/-- A canonical residue has a centered value of absolute value at most `(q-1)/2`. -/
theorem centered_range {a : ℕ} (h : a < q) : |centered a| ≤ (q / 2 : ℕ) := by
  rw [abs_le]
  unfold centered i32 q at *
  omega

theorem centered_emod {a : ℕ} (h : a < q) : centered a % q = a := by
  unfold centered i32 q at *
  omega

/-- `centered` recovers every integer of absolute value at most `(q-1)/2`. -/
theorem centered_eq {x : ℤ} (h : |x| ≤ (q / 2 : ℕ)) : centered (x % q).toNat = x := by
  rw [abs_le] at h
  unfold centered i32 q at *
  omega

/-- `residue` returns the canonical residue of a signed word in `[-p, p)`. -/
theorem residue_eq {x : ℤ} {p : ℕ} (hp : p < 2^31) (hl : -(p : ℤ) ≤ x) (hu : x < p) :
    (residue x p : ℤ) = x % p := by
  unfold residue u32
  split
  · have e : x % p = x + p := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [e]
    omega
  · rw [Int.emod_eq_of_lt (by omega) hu]
    omega

theorem residue_lt {x : ℤ} {p : ℕ} (hp : p < 2^31) (hl : -(p : ℤ) ≤ x) (hu : x < p) :
    residue x p < p := by
  have h := residue_eq hp hl hu
  have := Int.emod_lt_of_pos x (show (0 : ℤ) < p by omega)
  omega

/-- The second limb written by `norm_kernel` is canonical. -/
theorem residue_centered {a : ℕ} (h : a < q) :
    (residue (centered a) aux : ℤ) = centered a % aux ∧ residue (centered a) aux < aux := by
  have hc := abs_le.mp (centered_range h)
  have hl : -(aux : ℤ) ≤ centered a := by
    unfold q aux at *
    omega
  have hu : centered a < aux := by
    unfold q aux at *
    omega
  exact ⟨residue_eq (by decide) hl hu, residue_lt (by decide) hl hu⟩

/-! ## Two limbs -/

/-- Neither the sum nor the difference in `a+aux-b` wraps. -/
theorem difference_eq {a b : ℕ} (ha : a < q) (hb : b < aux) :
    a + aux < 2^32 ∧ difference a b = a + aux - b ∧ 0 < difference a b := by
  unfold difference q aux at *
  omega

/-- The product by nine fits the unsigned 64-bit word. -/
theorem product_lt (a b : ℕ) : difference a b * 9 < 2^64 := by
  unfold difference
  omega

theorem digit_lt (a b : ℕ) : digit a b < aux := Nat.mod_lt _ (by decide)

theorem digit_eq {a b : ℕ} (ha : a < q) (hb : b < aux) :
    digit a b = (a + aux - b) * 9 % aux := by
  unfold digit
  rw [Nat.mod_eq_of_lt (product_lt a b), (difference_eq ha hb).2.1]

theorem modulus_lt : (q : ℤ) * aux < 2^62 := by decide

/-- The lift is the canonical representative modulo `q * aux`. -/
theorem lift_range {a : ℕ} (ha : a < q) (b : ℕ) : 0 ≤ lift a b ∧ lift a b < (q : ℤ) * aux := by
  have := digit_lt a b
  unfold lift q aux at *
  omega

theorem lift_emod_q {a : ℕ} (ha : a < q) (b : ℕ) : lift a b % q = a := by
  unfold lift q at *
  omega

/-- This is the use of `q⁻¹ = -9 (mod aux)`. -/
theorem lift_emod_aux {a b : ℕ} (ha : a < q) (hb : b < aux) : lift a b % aux = b := by
  have h := digit_eq ha hb
  unfold lift q aux at *
  omega

/-- Every signed intermediate value of `recover` is a signed 64-bit integer. -/
theorem recover_range {a : ℕ} (ha : a < q) (b : ℕ) :
    |recover a b| ≤ (q : ℤ) * aux / 2 ∧ |recover a b| < 2^62 := by
  have h := lift_range ha b
  rw [abs_le, abs_lt]
  unfold recover q aux at *
  split <;> omega

/-- The two moduli are coprime, so both residues determine the lift. -/
theorem lift_eq {x : ℤ} : lift (x % q).toNat (x % aux).toNat = x % ((q : ℤ) * aux) := by
  have ha : (x % q).toNat < q := by
    unfold q
    omega
  have hb : (x % aux).toNat < aux := by
    unfold aux
    omega
  have h := lift_range ha (x % aux).toNat
  have hq : lift (x % q).toNat (x % aux).toNat ≡ x [ZMOD q] := by
    have := lift_emod_q ha (x % aux).toNat
    unfold Int.ModEq
    unfold q at *
    omega
  have ha' : lift (x % q).toNat (x % aux).toNat ≡ x [ZMOD aux] := by
    have := lift_emod_aux ha hb
    unfold Int.ModEq
    unfold aux at *
    omega
  have hm := (Int.modEq_and_modEq_iff_modEq_mul
    (show (q : ℤ).natAbs.Coprime (aux : ℤ).natAbs by
      simp only [Int.natAbs_natCast, q, aux]
      norm_num)).mp ⟨hq, ha'⟩
  rw [← hm.eq, Int.emod_eq_of_lt h.1 h.2]

/-- `recover` returns every integer of absolute value at most `(q*aux-1)/2`. -/
theorem recover_eq {x : ℤ} (h : |x| ≤ (q : ℤ) * aux / 2) :
    recover (x % q).toNat (x % aux).toNat = x := by
  rw [abs_le] at h
  unfold recover
  rw [lift_eq]
  unfold q aux at *
  split <;> omega

/-- Two limbs recover every integer of absolute value at most `2^59`. -/
theorem recover_of_le {x : ℤ} (h : |x| ≤ 2^59) :
    recover (x % q).toNat (x % aux).toNat = x :=
  recover_eq (h.trans (by decide))

/-! ## The correction of a generated trapdoor -/

/-- `2ULL*W*N*64*G` in `mp12.cuh`. -/
def bound (b w : ℕ) : ℕ := 2 * w * 1024 * 64 * 2 ^ Geometric.gLog b

/-- `corrections` in `mp12.cuh`. -/
def corrections (b w : ℕ) : ℕ := if bound b w < q / 2 then 1 else 2

/-- The value added to the proposal by `finish_kernel`. -/
def finish (b w a₀ a₁ : ℕ) : ℤ := if corrections b w = 1 then centered a₀ else recover a₀ a₁

theorem bound_le (b : ℕ) {w : ℕ} (hw : w ≤ 60) : bound b w ≤ 2^57 := by
  have hg : 2 ^ Geometric.gLog b ≤ 2 ^ 34 :=
    Nat.pow_le_pow_right (by norm_num) (Geometric.gLog_le b)
  calc bound b w ≤ 2 * 60 * 1024 * 64 * 2 ^ 34 := by
        unfold bound
        gcongr
    _ ≤ 2 ^ 57 := by norm_num

/-- The static assertion `2ULL*W*N*64*G < uint64_t(q)*aux/2`. -/
theorem bound_lt (b : ℕ) {w : ℕ} (hw : w ≤ 60) : bound b w < q * aux / 2 :=
  (bound_le b hw).trans_lt (by decide)

/-- The selected number of limbs recovers every integer within the correction bound. -/
theorem finish_eq (b : ℕ) {w : ℕ} (hw : w ≤ 60) {y : ℤ} (hy : |y| ≤ bound b w) :
    finish b w (y % q).toNat (y % aux).toNat = y := by
  unfold finish corrections
  split_ifs with h h' h'
  · refine centered_eq (hy.trans ?_)
    exact_mod_cast h.le
  · exact absurd rfl h'
  · exact absurd h' (by decide)
  · refine recover_of_le (hy.trans ?_)
    exact_mod_cast (bound_le b hw).trans (by norm_num)

/-- The result of `finish` is added inside the signed 64-bit range. -/
theorem finish_range (b : ℕ) {w a₀ : ℕ} (a₁ : ℕ) (h : a₀ < q) : |finish b w a₀ a₁| < 2^62 := by
  unfold finish
  split
  · refine (centered_range h).trans_lt ?_
    unfold q
    omega
  · exact (recover_range h a₁).2

variable {b w : ℕ} {a : Profile.Public w} {t : Profile.Secret w}

/-- The integer form of `correction_bound`. -/
theorem correction_le (h : Profile.Generated b a t) {z : ZV (flatRows (Fin w) 1024)}
    (hz : ∀ j, |(z j : ℝ)| ≤ 64 * Profile.G b)
    (i : Fin (flatRows (Fin 136 ⊕ Fin w) 1024)) :
    |(flatFin (rowX t) *ᵥ z) i| ≤ bound b w := by
  have hc := correction_bound h hz i
  have hg : Profile.G b = ((2 ^ Geometric.gLog b : ℕ) : ℝ) := by
    simp [Profile.G, Geometric.gLog]
  rw [hg] at hc
  unfold bound
  exact_mod_cast hc

/-- The correction of a generated trapdoor fits `2^57`, with either number of limbs. -/
theorem correction_fits (h : Profile.Generated b a t) {z : ZV (flatRows (Fin w) 1024)}
    (hz : ∀ j, |(z j : ℝ)| ≤ 64 * Profile.G b)
    (i : Fin (flatRows (Fin 136 ⊕ Fin w) 1024)) :
    |(flatFin (rowX t) *ᵥ z) i| ≤ 2^57 :=
  (correction_le h hz i).trans (by exact_mod_cast bound_le b h.digits)

/-- `finish_kernel` recovers every signed coordinate of the correction from its
canonical residues, with the number of limbs selected in `mp12.cuh`. -/
theorem finish_generated (h : Profile.Generated b a t) {z : ZV (flatRows (Fin w) 1024)}
    (hz : ∀ j, |(z j : ℝ)| ≤ 64 * Profile.G b)
    (i : Fin (flatRows (Fin 136 ⊕ Fin w) 1024)) :
    finish b w ((flatFin (rowX t) *ᵥ z) i % q).toNat ((flatFin (rowX t) *ᵥ z) i % aux).toNat =
      (flatFin (rowX t) *ᵥ z) i :=
  finish_eq b h.digits (correction_le h hz i)

open scoped SigabaNeo.Lattices.GPU.Trapdoor.Profile Transform

/-- The upper correction is evaluated by the two NTT tables, with the
auxiliary limb consumed only in the two-prime branch.
`finish_kernel` reads only the upper block from the product buffers.
The gadget kernel already holds the lower correction in signed form. -/
noncomputable def outputCorrection (b : ℕ) (t : Profile.Secret w) (z : ZV (flatRows (Fin w) 1024))
    (i : Fin (flatRows (Fin 136 ⊕ Fin w) 1024)) : ℤ :=
  match (Fintype.equivFin ((Fin 136 ⊕ Fin w) × Fin 1024)).symm i with
  | (.inl r,k) =>
    let a := fun j ↦ t j r
    let v := asPolys (ι := Fin w) (N := 1024) z
    finish b w (Transform.mainTable.correctLimb a v k) (Transform.auxTable.correctLimb a v k)
  | (.inr j,k) => z (Fintype.equivFin _ (j,k))

theorem outputCorrection_eq (h : Profile.Generated b a t) {z : ZV (flatRows (Fin w) 1024)}
    (hz : ∀ j, |(z j : ℝ)| ≤ 64 * Profile.G b) :
    outputCorrection b t z = flatFin (rowX t) *ᵥ z := by
  funext i
  have he := finish_generated h hz i
  rw [flatFin_mul, rowX_mul] at he ⊢
  simp only [outputCorrection, coeffOrder, Function.comp_apply, flatVec] at he ⊢
  generalize (Fintype.equivFin ((Fin 136 ⊕ Fin w) × Fin 1024)).symm i = uv at he ⊢
  rcases uv with ⟨u | v, k⟩
  · have hw : w ≤ 196 := h.digits.trans (by decide)
    simp only [Transform.Table.correctLimb_eq _ hw]
    exact he
  · rfl

/-! ## The preimage law -/

open SigabaNeo.Lattices.GPU.Trapdoor.Profile in
/-- Every output of the preimage law is a proposal plus the recovered correction.
The proposal, the correction and their sum are signed 64-bit integers. -/
theorem samplePre_finish (h : Generated b a t) (u : Target) {x : Generated.Coordinates w}
    (hx : some x ∈ (samplePreLaw h u).support) :
    ∃ (p : Generated.Coordinates w) (z : ZV (flatRows (Fin w) 1024)),
      some p ∈ (offline h).support ∧ (∀ j, |(z j : ℝ)| ≤ 64 * G b) ∧
      ∀ i, |p i| ≤ 2^55 ∧ |(flatFin (rowX t) *ᵥ z) i| ≤ 2^57 ∧ |x i| < 2^58 ∧
        x i = p i + outputCorrection b t z i := by
  obtain ⟨p, z, hy, hz, rfl⟩ := samplePre_decompose h u hx
  refine ⟨p, z, hy, hz, fun i ↦ ?_⟩
  have hp : |p i| ≤ 2^55 := by
    have hl := offline_support h hy i
    have hr : |(p i : ℝ)| ≤ 2^55 := by
      refine hl.trans ?_
      rw [S]
      nlinarith [Geometric.G_le b]
    exact_mod_cast hr
  have hc := correction_fits h hz i
  refine ⟨hp, hc, ?_, ?_⟩
  · change |p i + (flatFin (rowX t) *ᵥ z) i| < 2^58
    exact (abs_add_le _ _).trans_lt ((add_le_add hp hc).trans_lt (by norm_num))
  · rw [outputCorrection_eq h hz]
    rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Recovery
