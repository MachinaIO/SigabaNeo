import PE.ExpLUT.Dims
import PE.ExpLUT.HybLaws
import SigabaNeoStd.Lattices.FloodRing
import SigabaNeoStd.Lattices.RingBoxes
import SigabaNeoStd.Lattices.ModuleLWE
import SigabaNeoStd.Lattices.Stat
import SigabaNeoStd.Lattices.RingLWEInst

/-!
# The exact laws of the random choices of ExpLUT, from fair coins

Every random choice of the scheme at dimensions `D : Dim.Dims` is given twice: as a deterministic
function of a list of fair coins of a fixed length, and as the induced law
`(coins n).map f` (`coins n = Cslib.BitString.uniformList n`), with the coin count stated. Only
the first `n` coins are read (missing coins read as `false`), so every function is total.

**Bit order.** A block of `k` coins is read as a natural number **most significant bit first**
(`beVal`: coin `i` has weight `2^{k−1−i}`), matching the big-endian ports of the circuit. A ring
element with `N` coefficients of `k` coins each reads coefficient `j` from the coins
`[k j, k j + k)` (`block`); a family of `n` objects of `c` coins each reads object `j` from the
coins `[c j, c j + c)` (`coins_map_blocks`, `coins_map_blocksE`).

The laws (all ring elements in `Rg D = ℤ_q[X]/(X^N + 1)`, `q = 2^K − 1`):

* **uniform-ish ring elements** (`unifRing`, `N K` coins): each coefficient is `K` coins read as
  a number below `2^K`, cast to `ZMod q`; within `N / 2^K` of uniform (`closeTo_unifRingLaw`),
  and a family of `n` of them within `n N / 2^K` (`closeTo_unifFamLaw`);
* **trapdoor entries** (`bitRing`, `1` coin): the constants `0`, `1` (`bitRing_law`: the law
  `bitLaw` of `PE.ExpLUT.HybLaws`);
* **secret and errors** (`cbdRing`, `N · 2η` coins): coefficientwise `CBD(η)` with `η = eta = 16`
  (`cbdCoef_law`: `ModuleLWE.coeffLaw q (.cbd η)`, the frozen schedule's law);
* **flooding** (`floodRingOf`, `N f` coins): coefficients uniform below `2^f`
  (`floodRingOf_law`: `floodRing N q (2^f)`), with `f = floodBits S κ`;
* **the big key box** (`boxRing`, `N B` coins per ring element): coefficients `i − 2^{B−1}` for
  `B` coins read as `i`; a family over the short coordinates `PIdx` is exactly uniform on
  `famBig` (`bigBox`, `boxFam_law`), with `B = boxBits S κ`; the small box `smallBox` is the ball
  of radius `2^{B−1} − 1 − 2^{s}` (`s = shiftBits S κ`), the decomposition `gadDec`.

`lawsAt S κ`: the laws of the scheme at `dims S κ` (`χT`, `χs = χ`, `χfl`, `Big`, `Small`).
-/

namespace AdvancedCryptography.ExpLUT.Samplers

open SigabaNeo.Lattices Cslib Cslib.Probability Dim
open scoped ENNReal

/-! ### Coins -/

/-- `n` fair coins. -/
noncomputable abbrev coins (n : ℕ) : PMF (List Bool) := BitString.uniformList n

/-- Coin `i` (`false` past the end). -/
def bit (l : List Bool) (i : ℕ) : Bool := l.getD i false

/-- The `j`-th block of `k` coins: the coins `[k j, k j + k)`. -/
def block (k : ℕ) (l : List Bool) (j : ℕ) : List Bool :=
  List.ofFn fun i : Fin k => bit l (k * j + i)

/-- **Big-endian value** of the first `k` coins: coin `i` has weight `2^{k−1−i}`. -/
def beVal (k : ℕ) (l : List Bool) : ℕ := ∑ i : Fin k, if bit l i then 2 ^ (k - 1 - i) else 0

/-- `k` bits, most significant first, as a number below `2^k`. -/
def beEquiv (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr Fin.revPerm finTwoEquiv.symm).trans finFunctionFinEquiv

theorem bit_ofFn {k : ℕ} (b : Fin k → Bool) (i : Fin k) : bit (List.ofFn b) i = b i := by
  simp [bit, List.getD_eq_getElem?_getD]

theorem beVal_ofFn (k : ℕ) (b : Fin k → Bool) : beVal k (List.ofFn b) = (beEquiv k b : ℕ) := by
  rw [beEquiv, Equiv.trans_apply, finFunctionFinEquiv_apply]
  unfold beVal
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_).symm
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Fin.revPerm_symm, Fin.revPerm_apply]
  rw [bit_ofFn]
  have hi : k - 1 - ((Fin.rev i : Fin k) : ℕ) = i := by rw [Fin.val_rev]; have := i.isLt; omega
  rw [hi]
  cases b (Fin.rev i) <;> simp [finTwoEquiv]

theorem beVal_lt (k : ℕ) (l : List Bool) : beVal k l < 2 ^ k := by
  have h : beVal k l = beVal k (List.ofFn fun i : Fin k => bit l i) := by
    unfold beVal; simp only [bit_ofFn]
  rw [h, beVal_ofFn]; exact Fin.isLt _

/-- The first `k` coins as a number below `2^k`. -/
def beFin (k : ℕ) (l : List Bool) : Fin (2 ^ k) := ⟨beVal k l, beVal_lt k l⟩

theorem coins_eq (n : ℕ) : coins n = (PMF.uniformOfFintype (Fin n → Bool)).map List.ofFn := rfl

/-- **`k` coins, big-endian, are uniform below `2^k`.** -/
theorem coins_map_beFin (k : ℕ) : (coins k).map (beFin k) = PMF.uniformOfFintype (Fin (2 ^ k)) := by
  rw [coins_eq, PMF.map_comp, ← uniform_map_equiv (beEquiv k)]
  congr 1
  funext b
  exact Fin.ext (beVal_ofFn k b)

theorem block_ofFn {n k : ℕ} (b : Fin (n * k) → Bool) (j : Fin n) :
    block k (List.ofFn b) j = List.ofFn fun i : Fin k => b (finProdFinEquiv (j, i)) := by
  unfold block
  congr 1
  funext i
  have hlt : k * (j : ℕ) + i < n * k := by
    have := finProdFinEquiv (j, i) |>.isLt
    simp only [finProdFinEquiv_apply_val] at this
    omega
  rw [show k * (j : ℕ) + i = ((⟨k * j + i, hlt⟩ : Fin (n * k)) : ℕ) from rfl, bit_ofFn]
  congr 1
  ext
  simp only [finProdFinEquiv_apply_val]
  ring

/-- **Blocks of coins are independent**: `n` blocks of `k` coins, each mapped by `f`. -/
theorem coins_map_blocks {α : Type} [Finite α] (n k : ℕ) (f : List Bool → α) :
    (coins (n * k)).map (fun l (j : Fin n) => f (block k l j)) =
      PMF.pi fun _ : Fin n => (coins k).map f := by
  let E : (Fin n → Fin k → Bool) ≃ (Fin (n * k) → Bool) :=
    (Equiv.curry (Fin n) (Fin k) Bool).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))
  have hE : ∀ c (j : Fin n) (i : Fin k), E c (finProdFinEquiv (j, i)) = c j i := by
    intro c j i
    simp [E, Equiv.arrowCongr_apply]
  rw [coins_eq, PMF.map_comp, ← uniform_map_equiv E, PMF.map_comp]
  simp only [coins_eq, PMF.map_comp]
  rw [Cslib.Probability.PMF.pi_map, Cslib.Probability.PMF.pi_uniformOfFintype]
  congr 1
  funext c
  funext j
  simp only [Function.comp_apply, block_ofFn, hE]

/-- **Blocks of coins indexed by a finite type** through an enumeration `e`. -/
theorem coins_map_blocksE {ι α : Type} [Fintype ι] [Finite α] {n : ℕ} (e : ι ≃ Fin n) (k : ℕ)
    (f : List Bool → α) :
    (coins (n * k)).map (fun l (i : ι) => f (block k l (e i))) =
      PMF.pi fun _ : ι => (coins k).map f := by
  have h := congrArg (PMF.map fun v : Fin n → α => v ∘ e) (coins_map_blocks n k f)
  rw [PMF.map_comp, pi_comp_equiv] at h
  exact h

/-! ### Ring elements coefficientwise -/

variable (D : Dims)

/-- A ring element whose coefficient `j` is `f` of the `j`-th block of `k` coins (`N k` coins). -/
def ringOf (k : ℕ) (f : List Bool → ZMod D.q) (l : List Bool) : Rg D :=
  Negacyclic.ofCoeffs fun j : Fin D.N => f (block k l j)

theorem ringOf_law (k : ℕ) (f : List Bool → ZMod D.q) :
    (coins (D.N * k)).map (ringOf D k f) =
      (PMF.pi fun _ : Fin D.N => (coins k).map f).map Negacyclic.ofCoeffs := by
  rw [← coins_map_blocks, PMF.map_comp]
  rfl

/-! ### Uniform-ish ring elements -/

/-- A uniform-ish coefficient: `K` coins (big-endian) cast to `ZMod q`. -/
def unifCoef (l : List Bool) : ZMod D.q := (beVal D.K l : ZMod D.q)

/-- **A uniform-ish ring element**: `N K` coins. -/
def unifRing : List Bool → Rg D := ringOf D D.K (unifCoef D)

/-- The coins of a uniform-ish ring element. -/
def unifRingCoins : ℕ := D.N * D.K

/-- The law of a uniform-ish coefficient. -/
noncomputable def unifCoefLaw : PMF (ZMod D.q) := (coins D.K).map (unifCoef D)

/-- **The law of a uniform-ish ring element.** -/
noncomputable def unifRingLaw : PMF (Rg D) := (coins (unifRingCoins D)).map (unifRing D)

theorem unifRingLaw_eq :
    unifRingLaw D = (PMF.pi fun _ : Fin D.N => unifCoefLaw D).map Negacyclic.ofCoeffs :=
  ringOf_law D D.K (unifCoef D)

theorem unifCoefLaw_eq :
    unifCoefLaw D =
      (PMF.uniformOfFintype (Fin (2 ^ D.K))).map fun i : Fin (2 ^ D.K) => ((i : ℕ) : ZMod D.q) := by
  rw [← coins_map_beFin, PMF.map_comp]; rfl

/-- `i ↦ i mod (M − 1)` on `[0, M)` hits `0` twice and every other residue once. -/
theorem card_filter_cast_le {M : ℕ} (hM : 2 ≤ M) (a : ZMod (M - 1)) :
    (Finset.univ.filter fun i : Fin M => ((i : ℕ) : ZMod (M - 1)) = a).card ≤
      if a = 0 then 2 else 1 := by
  have : NeZero (M - 1) := ⟨by omega⟩
  set v := a.val
  have hv : v < M - 1 := ZMod.val_lt a
  have hsub : (Finset.univ.filter fun i : Fin M => ((i : ℕ) : ZMod (M - 1)) = a) ⊆
      (({⟨v, by omega⟩} : Finset (Fin M)) ∪ if a = 0 then {⟨M - 1, by omega⟩} else ∅) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hi' : (i : ℕ) % (M - 1) = v := by
      show (i : ℕ) % (M - 1) = a.val
      rw [← hi, ZMod.val_natCast]
    rcases lt_or_ge (i : ℕ) (M - 1) with h | h
    · rw [Nat.mod_eq_of_lt h] at hi'
      exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (Fin.ext hi'))
    · have hiM : (i : ℕ) = M - 1 := by have := i.isLt; omega
      have hv0 : v = 0 := by rw [← hi', hiM, Nat.mod_self]
      have ha : a = 0 := by
        rw [← ZMod.val_eq_zero]; exact hv0
      refine Finset.mem_union_right _ ?_
      rw [if_pos ha]
      exact Finset.mem_singleton.mpr (Fin.ext hiM)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  split_ifs <;> simp

/-- **A uniform-ish coefficient is within `2^{−K}` of uniform.** -/
theorem closeTo_unifCoefLaw :
    CloseTo (unifCoefLaw D) (PMF.uniformOfFintype (ZMod D.q)) ((2 : ℝ≥0∞) ^ D.K)⁻¹ := by
  rw [closeTo_iff_tsum_tsub_le, unifCoefLaw_eq, tsum_fintype]
  have hK : 2 ≤ 2 ^ D.K := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ D.K := Nat.pow_le_pow_right (by norm_num) D.K_pos
  have hq : (Fintype.card (ZMod D.q) : ℝ≥0∞) = (2 ^ D.K - 1 : ℕ) := by rw [ZMod.card]
  -- the mass of `a` is `#{i | i ≡ a} / 2^K`
  have hmass : ∀ a : ZMod D.q, ((PMF.uniformOfFintype (Fin (2 ^ D.K))).map
      fun i : Fin (2 ^ D.K) => ((i : ℕ) : ZMod D.q)) a =
        ((Finset.univ.filter fun i : Fin (2 ^ D.K) => ((i : ℕ) : ZMod D.q) = a).card : ℝ≥0∞) *
          ((2 : ℝ≥0∞) ^ D.K)⁻¹ := by
    intro a
    classical
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  have hinv : ((2 : ℝ≥0∞) ^ D.K)⁻¹ ≤ ((Fintype.card (ZMod D.q) : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [hq]
    refine ENNReal.inv_le_inv.mpr ?_
    simp
  calc ∑ a : ZMod D.q, (((PMF.uniformOfFintype (Fin (2 ^ D.K))).map
        fun i : Fin (2 ^ D.K) => ((i : ℕ) : ZMod D.q)) a - PMF.uniformOfFintype (ZMod D.q) a)
      ≤ ∑ a : ZMod D.q, if a = 0 then ((2 : ℝ≥0∞) ^ D.K)⁻¹ else 0 := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [hmass, PMF.uniformOfFintype_apply]
        have hc := card_filter_cast_le hK a
        split_ifs with ha
        · rw [if_pos ha] at hc
          refine tsub_le_iff_left.mpr ?_
          calc ((Finset.univ.filter fun i : Fin (2 ^ D.K) => ((i : ℕ) : ZMod D.q) = a).card :
                ℝ≥0∞) * ((2 : ℝ≥0∞) ^ D.K)⁻¹ ≤ 2 * ((2 : ℝ≥0∞) ^ D.K)⁻¹ := by
                gcongr; exact_mod_cast hc
            _ = ((2 : ℝ≥0∞) ^ D.K)⁻¹ + ((2 : ℝ≥0∞) ^ D.K)⁻¹ := two_mul _
            _ ≤ ((Fintype.card (ZMod D.q) : ℕ) : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0∞) ^ D.K)⁻¹ := by gcongr
        · rw [if_neg ha] at hc
          refine tsub_eq_zero_of_le ?_ |>.le
          calc ((Finset.univ.filter fun i : Fin (2 ^ D.K) => ((i : ℕ) : ZMod D.q) = a).card :
                ℝ≥0∞) * ((2 : ℝ≥0∞) ^ D.K)⁻¹ ≤ 1 * ((2 : ℝ≥0∞) ^ D.K)⁻¹ := by
                gcongr; exact_mod_cast hc
            _ ≤ _ := by rw [one_mul]; exact hinv
    _ = ((2 : ℝ≥0∞) ^ D.K)⁻¹ := by simp

/-- **A uniform-ish ring element is within `N / 2^K` of uniform.** -/
theorem closeTo_unifRingLaw :
    CloseTo (unifRingLaw D) (PMF.uniformOfFintype (Rg D)) (D.N * ((2 : ℝ≥0∞) ^ D.K)⁻¹) := by
  have h := closeTo_pi (fun _ : Fin D.N => unifCoefLaw D)
    (fun _ => PMF.uniformOfFintype (ZMod D.q)) (fun _ => ((2 : ℝ≥0∞) ^ D.K)⁻¹)
    fun _ => closeTo_unifCoefLaw D
  rw [Cslib.Probability.PMF.pi_uniformOfFintype] at h
  have hm := h.map (Negacyclic.ofCoeffs : (Fin D.N → ZMod D.q) → Rg D)
  rw [← unifRingLaw_eq, show (Negacyclic.ofCoeffs : (Fin D.N → ZMod D.q) → Rg D) =
    (Negacyclic.coeffsEquiv).symm from rfl, uniform_map_equiv] at hm
  simpa using hm

/-- **A family of uniform-ish ring elements** over a finite index `ι` is within `|ι| N / 2^K` of
uniform. -/
theorem closeTo_unifFamLaw (ι : Type) [Fintype ι] [DecidableEq ι] :
    CloseTo (PMF.pi fun _ : ι => unifRingLaw D) (PMF.uniformOfFintype (ι → Rg D))
      (Fintype.card ι * (D.N * ((2 : ℝ≥0∞) ^ D.K)⁻¹)) := by
  have h := closeTo_pi (fun _ : ι => unifRingLaw D) (fun _ => PMF.uniformOfFintype (Rg D))
    (fun _ => D.N * ((2 : ℝ≥0∞) ^ D.K)⁻¹) fun _ => closeTo_unifRingLaw D
  rw [Cslib.Probability.PMF.pi_uniformOfFintype] at h
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

/-! ### Trapdoor entries -/

/-- **A trapdoor entry**: the constant `bitVal` of the first coin (`1` coin). -/
def bitRing (l : List Bool) : Rg D := bitVal (bit l 0)

/-- **The law of a trapdoor entry** is `bitLaw`. -/
theorem bitRing_law : (coins 1).map (bitRing D) = bitLaw := by
  rw [coins_eq, PMF.map_comp, bitLaw,
    ← uniform_map_equiv (Equiv.funUnique (Fin 1) Bool).symm, PMF.map_comp]
  congr 1

/-! ### Centered binomial coefficients -/

/-- The noise parameter `η` (errors and secret `CBD(η)`). -/
def eta (_S _κ : ℕ) : ℕ := 16

/-- **A `CBD(η)` coefficient** (`2η` coins): the number of ones among the first `η` coins minus
the number of ones among the next `η`. -/
def cbdCoef (q η : ℕ) (l : List Bool) : ZMod q :=
  (((Finset.univ.filter fun i : Fin η => bit l i).card : ℤ) -
    ((Finset.univ.filter fun i : Fin η => bit l (η + i)).card : ℤ) : ZMod q)

/-- **The law of a `CBD(η)` coefficient** is the frozen schedule's `CBD(η)`. -/
theorem cbdCoef_law (q η : ℕ) [NeZero q] :
    (coins (η + η)).map (cbdCoef q η) = ModuleLWE.coeffLaw q (.cbd η) := by
  let e : (Fin (η + η) → Bool) ≃ (Fin η → Bool) × (Fin η → Bool) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  rw [ModuleLWE.coeffLaw, ← uniform_map_equiv e, PMF.map_comp, coins_eq, PMF.map_comp]
  congr 1
  funext b
  simp only [Function.comp_apply, cbdCoef, e, Equiv.trans_apply, Equiv.arrowCongr_apply,
    Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd,
    Equiv.symm_symm, Equiv.coe_refl, Function.comp_def, id]
  have h1 : ∀ i : Fin η, bit (List.ofFn b) i = b (Fin.castAdd η i) := fun i => by
    rw [show (i : ℕ) = ((Fin.castAdd η i : Fin (η + η)) : ℕ) from rfl, bit_ofFn]
  have h2 : ∀ i : Fin η, bit (List.ofFn b) (η + i) = b (Fin.natAdd η i) := fun i => by
    rw [show η + (i : ℕ) = ((Fin.natAdd η i : Fin (η + η)) : ℕ) from rfl, bit_ofFn]
  simp only [h1, h2, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  push_cast
  rfl

/-- **A `CBD(η)` ring element** (`N · 2η` coins). -/
def cbdRing (η : ℕ) : List Bool → Rg D := ringOf D (η + η) (cbdCoef D.q η)

/-- The coins of a `CBD(η)` ring element. -/
def cbdRingCoins (η : ℕ) : ℕ := D.N * (η + η)

/-- **The law of a `CBD(η)` ring element.** -/
noncomputable def cbdRingLaw (η : ℕ) : PMF (Rg D) := (coins (cbdRingCoins D η)).map (cbdRing D η)

theorem cbdRingLaw_eq (η : ℕ) :
    cbdRingLaw D η =
      (PMF.pi fun _ : Fin D.N => ModuleLWE.coeffLaw D.q (.cbd η)).map Negacyclic.ofCoeffs := by
  rw [cbdRingLaw, cbdRingCoins, cbdRing, ringOf_law, cbdCoef_law]

/-! ### Flooding -/

/-- A flooding coefficient: `f` coins (big-endian) as a number below `2^f`, cast. -/
def floodCoef (f : ℕ) (l : List Bool) : ZMod D.q := (beVal f l : ZMod D.q)

/-- **A flooding ring element** (`N f` coins). -/
def floodRingOf (f : ℕ) : List Bool → Rg D := ringOf D f (floodCoef D f)

/-- The coins of a flooding ring element. -/
def floodRingCoins (f : ℕ) : ℕ := D.N * f

instance (f : ℕ) : NeZero (2 ^ f) := ⟨pow_ne_zero _ two_ne_zero⟩

/-- **The law of a flooding ring element** is `floodRing N q (2^f)`. -/
theorem floodRingOf_law (f : ℕ) :
    (coins (floodRingCoins D f)).map (floodRingOf D f) = floodRing D.N D.q (2 ^ f) := by
  have hc : (coins f).map (floodCoef D f) =
      (PMF.uniformOfFintype (Fin (2 ^ f))).map fun i : Fin (2 ^ f) => ((i : ℕ) : ZMod D.q) := by
    rw [← coins_map_beFin, PMF.map_comp]; rfl
  rw [floodRingCoins, floodRingOf, ringOf_law, floodRing, hc, Cslib.Probability.PMF.pi_map,
    Cslib.Probability.PMF.pi_uniformOfFintype, PMF.map_comp]
  rfl

/-! ### The key boxes -/

/-- The short coordinates of a key. -/
abbrev PI := PIdx (Wb D) (Jh D) (setting D).τ (setting D).E.W

/-- The gadget coordinates of a key. -/
abbrev ZI := ZIdx (setting D).τ (setting D).E.W

/-- A big-box coefficient (`B` coins): `i − 2^{B−1}` for the coins read as `i` (big-endian). -/
def boxCoef (B : ℕ) (l : List Bool) : ZMod D.q := (((beVal B l : ℕ) : ℤ) - 2 ^ (B - 1) : ℤ)

/-- **A big-box ring element** (`N B` coins). -/
def boxRing (B : ℕ) : List Bool → Rg D := ringOf D B (boxCoef D B)

/-- The coins of a big-box ring element. -/
def boxRingCoins (B : ℕ) : ℕ := D.N * B

/-- **The big box** of `B` bits per coefficient on the short coordinates. -/
noncomputable def bigBox (B : ℕ) (hB : 2 ^ B ≤ D.q) : Finset (PI D → Rg D) := famBig D.q D.N (PI D) B hB

/-- **The small box**: the ball of radius `2^{B−1} − 1 − 2^s` (`2^s` bounds the shifts). -/
noncomputable def smallBox (B s : ℕ) : Finset (PI D → Rg D) := famBall D.q D.N (PI D) (2 ^ (B - 1) - 1 - 2 ^ s)

/-- The inner box (for the abort probability): radius `2^{B−1} − 1 − 2 · 2^s`. -/
noncomputable def innerBox (B s : ℕ) : Finset (PI D → Rg D) :=
  famBall D.q D.N (PI D) (2 ^ (B - 1) - 1 - 2 * 2 ^ s)

theorem bigBox_nonempty (B : ℕ) (hB : 2 ^ B ≤ D.q) : (bigBox D B hB).Nonempty :=
  famBig_nonempty B hB

/-- The decomposition of key generation: binary digits. -/
noncomputable def decK : (Fin (setting D).E.W → Rg D) → ZI D → Rg D := gadDec (S := setting D)

theorem decK_gadZ (y : Fin (setting D).E.W → Rg D) : gadZ (decK D y) = y := gadZ_gadDec y

/-- The uniform law on the image of an injective map from a finite type. -/
theorem uniformOfFinset_map_univ {α β : Type} [Fintype α] [Nonempty α] (f : α ↪ β) :
    PMF.uniformOfFinset (Finset.univ.map f) (Finset.univ_nonempty.map) =
      (PMF.uniformOfFintype α).map f := by
  classical
  ext x
  rw [PMF.uniformOfFinset_apply, PMF.map_apply]
  split_ifs with hx
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hx
    rw [tsum_eq_single a]
    · simp [Finset.card_map]
    · intro a' ha'
      rw [if_neg fun h => ha' (f.injective h.symm)]
  · refine (tsum_eq_zero_iff.mpr fun a => ?_).symm
    rw [if_neg]
    rintro rfl
    exact hx (Finset.mem_map_of_mem _ (Finset.mem_univ _))

/-- The law of a big-box coefficient: `i − 2^{B−1}` for `i` uniform below `2^B`. -/
theorem boxCoef_law (B : ℕ) :
    (coins B).map (boxCoef D B) =
      (PMF.uniformOfFintype (Fin (2 ^ B))).map
        fun i : Fin (2 ^ B) => ((((i : ℕ) : ℤ) - 2 ^ (B - 1) : ℤ) : ZMod D.q) := by
  rw [← coins_map_beFin, PMF.map_comp]; rfl

/-- The uniform law on a finset given as the image of an injective map. -/
theorem uniformOfFinset_of_eq {α β : Type} [Fintype α] [Nonempty α] (f : α ↪ β) (s : Finset β)
    (hs : s.Nonempty) (h : s = Finset.univ.map f) :
    PMF.uniformOfFinset s hs = (PMF.uniformOfFintype α).map f := by
  subst h; exact uniformOfFinset_map_univ f

/-- A centered coefficient of `B` bits: the bits in either order give the same law. -/
theorem uniform_map_cenEmb (B : ℕ) (hB : 2 ^ B ≤ D.q) :
    (PMF.uniformOfFintype (Fin B → Bool)).map (cenEmb B hB) = (coins B).map (boxCoef D B) := by
  rw [boxCoef_law, ← uniform_map_equiv (bitsEquiv B), PMF.map_comp]
  rfl

/-- **The big box, coordinatewise**: the uniform law on `bigBox` is the independent product of
big-box coefficients over the coefficients of the short coordinates. -/
theorem bigBox_law (B : ℕ) (hB : 2 ^ B ≤ D.q) :
    PMF.uniformOfFinset (bigBox D B hB) (bigBox_nonempty D B hB) =
      (PMF.pi fun _ : PI D × Fin D.N => (coins B).map (boxCoef D B)).map famCoeffs.symm := by
  rw [uniformOfFinset_of_eq ((Function.Embedding.piCongrRight fun _ : PI D × Fin D.N =>
      cenEmb B hB).trans famCoeffs.symm.toEmbedding) _ _
    (by rw [bigBox, famBig, SigabaNeo.Lattices.bigBox, Finset.map_map])]
  rw [← uniform_map_cenEmb D B hB, Cslib.Probability.PMF.pi_map,
    Cslib.Probability.PMF.pi_uniformOfFintype, PMF.map_comp]
  rfl

/-- **The big box from coins**, through an enumeration `e` of the coefficients of the short
coordinates (`|PI| N B` coins, coefficient `x` from the block `e x` of `B` coins). -/
theorem bigBox_coins (B : ℕ) (hB : 2 ^ B ≤ D.q) {n : ℕ} (e : PI D × Fin D.N ≃ Fin n) :
    PMF.uniformOfFinset (bigBox D B hB) (bigBox_nonempty D B hB) =
      (coins (n * B)).map fun l => famCoeffs.symm fun x => boxCoef D B (block B l (e x)) := by
  rw [bigBox_law, ← coins_map_blocksE e, PMF.map_comp]
  rfl

/-! ### The laws at `dims S κ` -/

section At

variable (S κ : ℕ)

theorem boxBits_lt_modBits : boxBits S κ < modBits S κ := by
  have := sixteen_le_unit S κ
  unfold boxBits modBits
  have : 0 < unit S κ ^ 2 := by positivity
  omega

/-- The big box fits: `2^{boxBits} ≤ q`. -/
theorem two_pow_boxBits_le_q : 2 ^ boxBits S κ ≤ (dims S κ).q := by
  have := Nat.pow_lt_pow_right (a := 2) (by norm_num) (boxBits_lt_modBits S κ)
  show 2 ^ boxBits S κ ≤ 2 ^ modBits S κ - 1
  omega

/-- **The trapdoor law** at `dims S κ`: binary constants (`bitRing`, `1` coin). -/
noncomputable def χT : PMF (Rg (dims S κ)) := bitLaw

/-- **The secret law** at `dims S κ`: `CBD(η)` coefficients (`cbdRing`, `N · 2η` coins). -/
noncomputable def χs : PMF (Rg (dims S κ)) := cbdRingLaw (dims S κ) (eta S κ)

/-- **The error law** at `dims S κ`: `CBD(η)` coefficients (`cbdRing`, `N · 2η` coins). -/
noncomputable def χe : PMF (Rg (dims S κ)) := cbdRingLaw (dims S κ) (eta S κ)

/-- **The flooding law** at `dims S κ`: coefficients uniform below `2^{floodBits}`
(`floodRingOf`, `N · floodBits` coins). -/
noncomputable def χfl : PMF (Rg (dims S κ)) :=
  floodRing (dims S κ).N (dims S κ).q (2 ^ floodBits S κ)

theorem χfl_coins :
    (coins (floodRingCoins (dims S κ) (floodBits S κ))).map (floodRingOf (dims S κ) (floodBits S κ)) =
      χfl S κ :=
  floodRingOf_law _ _

theorem χs_coins : (coins (cbdRingCoins (dims S κ) (eta S κ))).map (cbdRing (dims S κ) (eta S κ)) =
    χs S κ := rfl

theorem χe_coins : (coins (cbdRingCoins (dims S κ) (eta S κ))).map (cbdRing (dims S κ) (eta S κ)) =
    χe S κ := rfl

theorem χT_coins : (coins 1).map (bitRing (dims S κ)) = χT S κ := bitRing_law _

/-- **The big key box** at `dims S κ`: `boxBits` coins per coefficient. -/
noncomputable def Big : Finset (PI (dims S κ) → Rg (dims S κ)) :=
  bigBox (dims S κ) (boxBits S κ) (two_pow_boxBits_le_q S κ)

theorem Big_nonempty : (Big S κ).Nonempty := bigBox_nonempty _ _ _

/-- **The small key box** at `dims S κ`: radius `2^{boxBits − 1} − 1 − 2^{shiftBits}`. -/
noncomputable def Small : Finset (PI (dims S κ) → Rg (dims S κ)) :=
  smallBox (dims S κ) (boxBits S κ) (shiftBits S κ)

/-- The inner key box at `dims S κ` (abort bound only). -/
noncomputable def Inner : Finset (PI (dims S κ) → Rg (dims S κ)) :=
  innerBox (dims S κ) (boxBits S κ) (shiftBits S κ)

/-- **The decomposition** of key generation at `dims S κ`. -/
noncomputable def dec : (Fin (setting (dims S κ)).E.W → Rg (dims S κ)) → ZI (dims S κ) → Rg (dims S κ) :=
  decK (dims S κ)

end At

end AdvancedCryptography.ExpLUT.Samplers
