import Mathlib.Data.Nat.Size
import PE.ExpLUT.Component

/-!
# `TableParse` through block values

The outputs of `tableParse` on a word `w` in terms of the quantities the machine of `TableParse`
computes while it reads `w` once, block by block. With `A = tableAddress S` address bits,
`P = 2^A` addresses and `C = 256 S` canonical addresses (`C ≤ P < 2 C`):

* `rd w p`: the bit at position `p` (`false` past the end);
* `blkv A w p`: the value of the `A` bits from position `p`, least significant first;
* `ent S A w p`: that value modulo `S`, the transition entry of a block;
* `okB S t w`: the table word is canonical exactly when it has the length `t P A + P`, every
  canonical block (address `v < C`) holds a value below `S`, every padded block (address
  `C ≤ v < P`) repeats the entry of the block at `v − C`, and so does every padded output bit.

`tableParse_eq`: for `S > 0`, `tableParse S b (t + 1) w` is `okB`, the entries of the address
`u mod C` and the modes.
-/

namespace AdvancedCryptography.ExpLUT.Arch

namespace TableSpec

open AdvancedCryptography.PE.BranchingProgram

/-- The bit at position `p`, `false` past the end. -/
def rd (w : List Bool) (p : ℕ) : Bool := w.getD p false

/-- The value of the `A` bits from position `p`, least significant first. -/
def blkv (A : ℕ) (w : List Bool) (p : ℕ) : ℕ :=
  ∑ j ∈ Finset.range A, (rd w (p + j)).toNat * 2 ^ j

/-- The transition entry of the block at `p`: its value modulo `S`. -/
def ent (S A : ℕ) (w : List Bool) (p : ℕ) : ℕ := blkv A w p % S

/-- The verdict: canonical length, canonical blocks below `S`, padded blocks and padded output
bits repeating the canonical ones. -/
def okB (S t : ℕ) (w : List Bool) : Bool :=
  let A := Growing.tableAddress S
  let P := 2 ^ A
  let C := 256 * S
  decide (w.length = t * P * A + P) &&
    decide (∀ i < t, ∀ v < C, blkv A w (A * (P * i + v)) < S) &&
    decide (∀ i < t, ∀ v < P, C ≤ v →
      blkv A w (A * (P * i + v)) = ent S A w (A * (P * i + (v - C)))) &&
    decide (∀ v < P, C ≤ v → rd w (t * P * A + v) = rd w (t * P * A + (v - C)))

/-- The entry of step `i` at the address `u`. -/
def entry (S b t : ℕ) (w : List Bool) (i u : ℕ) : ℕ :=
  let A := Growing.tableAddress S
  let P := 2 ^ A
  let C := 256 * S
  if i < t then ent S A w (A * (P * i + u % C)) % 2 ^ b
  else (rd w (t * P * A + u % C)).toNat % 2 ^ b

/-! ### Address facts -/

/-- The address facts: `C ≤ P`. -/
theorem le_pow_tableAddress (S : ℕ) : 256 * S ≤ 2 ^ Growing.tableAddress S := by
  rw [Nat.mul_comm]; exact Nat.le_pow_clog (by norm_num) _

/-- `P < 2 C`. -/
theorem pow_tableAddress_lt (S : ℕ) (hS : 0 < S) : 2 ^ Growing.tableAddress S < 2 * (256 * S) := by
  have h1 : 1 < S * 256 := by omega
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
  have hp := Nat.clog_pos (b := 2) (by norm_num) h1
  unfold Growing.tableAddress
  obtain ⟨c, hc⟩ : ∃ c, Nat.clog 2 (S * 256) = c + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hp).symm⟩
  rw [hc] at h ⊢
  simp only [Nat.pred_succ] at h
  rw [pow_succ]; omega

/-- `tableAddress S = size (S - 1) + 8` for `S > 0`. -/
theorem tableAddress_eq (S : ℕ) (hS : 0 < S) : Growing.tableAddress S = Nat.size (S - 1) + 8 := by
  unfold Growing.tableAddress
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num), pow_add]
    have := Nat.lt_size_self (S - 1)
    have : S ≤ 2 ^ Nat.size (S - 1) := by omega
    norm_num; omega
  · set c := Nat.clog 2 (S * 256) with hc
    have h := Nat.le_pow_clog (b := 2) (by norm_num) (S * 256)
    rw [← hc] at h
    have h8 : 8 ≤ c := by
      by_contra hlt
      have : 2 ^ c ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨d, hd⟩ : ∃ d, c = d + 8 := ⟨c - 8, by omega⟩
    rw [hd, pow_add] at h
    rw [hd]
    norm_num at h
    have : S - 1 < 2 ^ d := by omega
    have := Nat.size_le.mpr this
    omega

theorem tableIndex_eq {S : ℕ} (u : ℕ) :
    S * ((u / S) % 256) + u % S = u % (256 * S) := by
  rw [Nat.mul_comm 256 S, Nat.mod_mul]; ring

/-! ### Values of blocks -/

theorem val_take_eq (A : ℕ) : ∀ (l : List Bool),
    SigabaNeo.Lattices.Algo.val (l.take A) = ∑ j ∈ Finset.range A, (l.getD j false).toNat * 2 ^ j := by
  induction A with
  | zero => intro l; simp
  | succ A ih =>
    intro l
    rcases l with _ | ⟨x, l⟩
    · simp
    · rw [List.take_succ_cons, SigabaNeo.Lattices.Algo.val_cons, ih, Finset.sum_range_succ',
        Finset.mul_sum]
      simp only [List.getD_cons_succ, List.getD_cons_zero, pow_succ, pow_zero, mul_one]
      rw [Nat.add_comm]; congr 1
      refine Finset.sum_congr rfl fun j _ => by ring

theorem getD_drop (w : List Bool) (p j : ℕ) : (w.drop p).getD j false = rd w (p + j) := by
  simp [rd, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem val_take_drop (A p : ℕ) (w : List Bool) :
    SigabaNeo.Lattices.Algo.val ((w.drop p).take A) = blkv A w p := by
  rw [val_take_eq]; simp only [getD_drop, blkv]

/-- The table entries of the decoded program. -/
theorem tableEntry_decode {S : ℕ} (hS : 0 < S) (t : ℕ) (w : List Bool) (i u : ℕ) :
    Growing.tableEntry hS (Growing.decodeLayerTable hS t w) i u =
      let A := Growing.tableAddress S
      let P := 2 ^ A
      let C := 256 * S
      if i < t then blkv A w (A * (P * i + u % C)) % S
      else (rd w (t * P * A + u % C)).toNat := by
  have hw : (2 : ℕ) ^ w8.bits = 256 := rfl
  have e : Growing.tableAddress S * 2 ^ Growing.tableAddress S * t =
      t * 2 ^ Growing.tableAddress S * Growing.tableAddress S := by ring
  simp only [Growing.tableEntry, Growing.decodeLayerTable, Growing.tableIndex, hw, tableIndex_eq,
    getD_drop, e, val_take_drop]
  split_ifs <;> simp_all

/-! ### Words made of blocks -/

theorem take_eq_concatN {K : ℕ} {w : List Bool} {f : ℕ → List Bool} : ∀ n,
    (∀ k < n, (w.drop (k * K)).take K = f k) → w.take (n * K) = SigabaNeo.Lattices.Algo.concatN n f
  | 0, _ => by simp [SigabaNeo.Lattices.Algo.concatN]
  | n + 1, h => by
    rw [Nat.succ_mul, List.take_add, take_eq_concatN n (fun k hk => h k (by omega)), h n (by omega)]
    rfl

/-- **The verdict.** -/
theorem decide_eq_okB {S : ℕ} (hS : 0 < S) (t : ℕ) (w : List Bool) :
    decide (Growing.layerTableWord hS (Growing.decodeLayerTable hS t w) = w) = okB S t w := by
  set F := Growing.decodeLayerTable hS t w
  set A := Growing.tableAddress S with hA
  set P := 2 ^ A with hP
  set C := 256 * S with hC
  have hCP : C ≤ P := le_pow_tableAddress S
  have hPC : P < 2 * C := pow_tableAddress_lt S hS
  have hE := tableEntry_decode hS t w
  simp only [← hA, ← hP, ← hC] at hE
  have hmodC : ∀ v, v < P → C ≤ v → v % C = v - C := fun v h1 h2 => by
    rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)]
  have hSA : S ≤ 2 ^ A := by omega
  unfold okB
  simp only [← hA, ← hP, ← hC]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · intro hw
    have hlen := Growing.layerTableWord_length hS F
    rw [hw] at hlen
    have htr : ∀ i < t, ∀ v < P, blkv A w (A * (P * i + v)) =
        blkv A w (A * (P * i + v % C)) % S := by
      intro i hi v hv
      have := Growing.layerTable_transition hS F hi hv
      rw [hw, val_take_drop, hE, if_pos hi] at this
      exact this
    refine ⟨⟨⟨hlen, ?_⟩, ?_⟩, ?_⟩
    · intro i hi v hv
      have := htr i hi v (by omega)
      rw [Nat.mod_eq_of_lt hv] at this
      rw [this]; exact Nat.mod_lt _ hS
    · intro i hi v hv hcv
      rw [htr i hi v hv, hmodC v hv hcv]; rfl
    · intro v hv hcv
      have := Growing.layerTable_output hS F v hv
      rw [hw, getD_drop, hE, if_neg (by omega), hmodC v hv hcv] at this
      have e : A * P * t = t * P * A := by ring
      rw [e] at this
      rw [this]; cases rd w _ <;> rfl
  · rintro ⟨⟨⟨hlen, hcan⟩, hpad⟩, hout⟩
    have hblk : ∀ i < t, ∀ v < P, blkv A w (A * (P * i + v)) = Growing.tableEntry hS F i v := by
      intro i hi v hv
      rw [hE, if_pos hi]
      by_cases hcv : v < C
      · rw [Nat.mod_eq_of_lt hcv, Nat.mod_eq_of_lt (hcan i hi v hcv)]
      · rw [hmodC v hv (by omega)]; exact hpad i hi v hv (by omega)
    unfold Growing.layerTableWord
    simp only [← hA, ← hP]
    have hb : ∀ k < t * P, (w.drop (k * A)).take A =
        SigabaNeo.Lattices.Algo.toBits A (Growing.tableEntry hS F (k / P) (k % P)) := by
      intro k hk
      have hP0 : 0 < P := Nat.two_pow_pos _
      have hi : k / P < t := by rw [Nat.div_lt_iff_lt_mul hP0]; linarith
      have hkk : k = P * (k / P) + k % P := (Nat.div_add_mod k P).symm
      have hl : ((w.drop (k * A)).take A).length = A := by
        simp only [List.length_take, List.length_drop, hlen]
        have : (k + 1) * A ≤ t * P * A := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this; omega
      rw [← SigabaNeo.Lattices.Algo.toBits_val ((w.drop (k * A)).take A), hl, val_take_drop,
        ← hblk _ hi _ (Nat.mod_lt _ hP0), ← hkk, Nat.mul_comm]
    have ht := take_eq_concatN (K := A) (w := w) (t * P) hb
    rw [← ht]
    conv_rhs => rw [← List.take_append_drop (t * P * A) w]
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro u h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.length_drop] at h2
      have h2' : t * P * A + u < w.length := by omega
      simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
      rw [hE, if_neg (by omega)]
      have e : w[t * P * A + u]'h2' = rd w (t * P * A + u) := by
        simp [rd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2']
      rw [e]
      by_cases hcv : u < C
      · rw [Nat.mod_eq_of_lt hcv]; cases rd w _ <;> rfl
      · rw [hmodC u h1 (by omega), ← hout u h1 (by omega)]; cases rd w _ <;> rfl

/-- **`tableParse` through block values.** -/
theorem tableParse_eq (S b t : ℕ) (hS : 0 < S) (w : List Bool) :
    tableParse S b (t + 1) w =
      [[(okB S t w).toNat],
        (List.range (t + 1)).flatMap (fun i => (List.range (2 ^ b)).map (entry S b t w i)),
        (List.range (t + 1)).map fun i => if i = t then 1 else 0] := by
  simp only [tableParse, dif_pos hS, decide_eq_okB hS]
  congr 2
  refine List.flatMap_congr fun i _ => List.map_congr_left fun u _ => ?_
  rw [tableEntry_decode]
  simp only [entry, ent]
  split_ifs <;> rfl

end TableSpec

end AdvancedCryptography.ExpLUT.Arch
