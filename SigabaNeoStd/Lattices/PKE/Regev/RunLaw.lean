import SigabaNeoStd.Lattices.PKE.Regev.RunBase
import SigabaNeoStd.Lattices.PKE.Regev.Noise

/-!
# Laws and words for the run lemmas of the Regev circuit

Helpers for `SigabaNeoStd.Lattices.PKE.Regev.Run`:

* uniform bit vectors as images of uniform keys and error coins (`unif_bits_vec`,
  `unif_bits_err`), from any injective encoding of the right length (`unif_bits_eq_map`);
* the words of vectors (`chunks_vecWord`, `vecWord_eq_unchunk`);
* the entries the Components compute, as elements of `Z_{2^K}` (`cbdValue_cast`, `sumRange_eq`).
-/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.DSL SigabaNeo.Circuit SigabaNeo.Lattices Cslib Matrix
open Regev.Math (Zq Vec Mat Cipher Coins unif errors dim width rows noise)

/-! ### Uniform bit vectors -/

/-- A uniform bit vector is the image of a uniform element of any type with an injective
encoding by words of its length. -/
theorem unif_bits_eq_map {α : Type} [Fintype α] [Nonempty α] {N : ℕ} (f : α → List Bool)
    (hlen : ∀ a, (f a).length = N) (hinj : Function.Injective f)
    (hcard : Fintype.card α = 2 ^ N) :
    unif (Fin N → Bool) = (unif α).map (fun a (i : Fin N) => (f a).getD i false) := by
  have hg : Function.Bijective (fun a (i : Fin N) => (f a).getD i false) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => hinj ?_, by simp [hcard]⟩
    apply List.ext_getElem (by rw [hlen, hlen])
    intro i h1 h2
    have := congrFun h ⟨i, by rw [hlen] at h1; exact h1⟩
    simpa [List.getD_eq_getElem?_getD, h1, h2] using this
  exact (Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hg)).symm

theorem ofFn_getD {N : ℕ} (l : List Bool) (h : l.length = N) :
    List.ofFn (fun i : Fin N => l.getD i false) = l := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD]

/-! ### Words of vectors -/

variable {n K : ℕ}

theorem vecWord_eq_unchunk (s : Vec n K) : vecWord s = unchunk K ((List.ofFn s).map ZMod.val) := by
  simp only [vecWord, unchunk, List.flatMap_map]
  rfl

@[simp] theorem length_vecWord (s : Vec n K) : (vecWord s).length = n * K := by
  simp [vecWord_eq_unchunk]

theorem val_lt_two_pow (x : Zq K) : x.val < 2 ^ K := ZMod.val_lt x

@[simp] theorem chunks_vecWord (s : Vec n K) :
    chunks n K (vecWord s) = (List.ofFn s).map ZMod.val := by
  rw [vecWord_eq_unchunk]
  apply chunks_unchunk _ _ _ (by simp)
  intro x hx
  simp only [List.mem_map, List.mem_ofFn] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact val_lt_two_pow y

theorem vecWord_injective : Function.Injective (vecWord : Vec n K → List Bool) := by
  intro s t h
  have h' := congrArg (chunks n K) h
  simp only [chunks_vecWord] at h'
  have := List.map_injective_iff.mpr (ZMod.val_injective _) h'
  exact List.ofFn_injective this

theorem card_vec : Fintype.card (Vec n K) = 2 ^ (n * K) := by
  simp [ZMod.card, ← pow_mul, mul_comm]

/-- The bits of a key, as a vector of bits. -/
def vecBits (s : Vec n K) : Fin (n * K) → Bool := fun i => (vecWord s).getD i false

@[simp] theorem ofFn_vecBits (s : Vec n K) : List.ofFn (vecBits s) = vecWord s :=
  ofFn_getD _ (length_vecWord s)

theorem unif_bits_vec (n K : ℕ) :
    unif (Fin (n * K) → Bool) = (unif (Vec n K)).map vecBits :=
  unif_bits_eq_map vecWord length_vecWord vecWord_injective card_vec

/-! ### Error coins -/

/-- Coins for `m` samples of `n` coins each, laid out sample after sample. -/
def errEquiv (m n : ℕ) : (Fin m → Coins n) ≃ (Fin (m * n) → Bool) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl Bool))

theorem unif_bits_err (m n : ℕ) :
    unif (Fin (m * n) → Bool) = (unif (Fin m → Coins n)).map (errEquiv m n) :=
  (Cslib.Probability.PMF.uniformOfFintype_map_equiv (errEquiv m n)).symm

theorem take_drop_errEquiv {m n : ℕ} (D : Fin m → Coins n) (k : Fin m) :
    ((List.ofFn (errEquiv m n D)).drop (k * n)).take n = List.ofFn (D k) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    have : (k : ℕ) * n + n ≤ m * n := by
      have := k.isLt
      nlinarith
    omega
  · intro j h1 h2
    simp only [List.length_ofFn] at h2
    have hk : (k : ℕ) * n + j < m * n := by
      have := k.isLt
      nlinarith
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, errEquiv,
      Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
    have e : finProdFinEquiv.symm (⟨k * n + j, hk⟩ : Fin (m * n)) = (k, ⟨j, h2⟩) := by
      apply finProdFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp [finProdFinEquiv_apply_val]
      ring
    rw [e]
    rfl

/-! ### Entries -/

theorem chunks_one_of_length' {n : ℕ} {bs : List Bool} (h : bs.length = n) :
    chunks n 1 bs = bitsToNats bs := by
  subst h; exact chunks_one bs

theorem sumRange_eq (n : ℕ) (f : ℕ → ℕ) : sumRange n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange, List.range_succ, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero] at ih ⊢
    rw [ih, Finset.sum_range_succ]

theorem cast_toNat_emod (K : ℕ) (z : ℤ) : (((z % (2 ^ K : ℤ)).toNat : ℕ) : Zq K) = (z : Zq K) := by
  have h : 0 ≤ z % (2 ^ K : ℤ) := Int.emod_nonneg _ (by positivity)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
  exact_mod_cast ZMod.intCast_mod z (2 ^ K)

theorem count_ofFn_cast {R : Type} [CommRing R] {k : ℕ} (r : Coins k) :
    (((List.ofFn r).count true : ℕ) : R) = ∑ j, (bitVal (r j) : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ← ih (fun j => r j.succ)]
    cases r 0 <;> simp [bitVal, add_comm]

theorem cbdValue_cast (K η : ℕ) (r : Coins (η + η)) :
    ((cbdValue K η (List.ofFn r) : ℕ) : Zq K) = Regev.Math.binary K r ⬝ᵥ Regev.Math.signs η K := by
  rw [cbdValue, cast_toNat_emod, List.ofFn_add, List.take_left' (by simp),
    List.drop_left' (by simp), List.take_of_length_le (by simp)]
  simp only [ones, Int.cast_sub, Int.cast_natCast]
  simp only [count_ofFn_cast, dotProduct,
    Fin.sum_univ_add, Regev.Math.binary, Regev.Math.signs, Fin.append_left, Fin.append_right]
  simp [sub_eq_add_neg]
  rfl

theorem getD_map_val_ofFn {k : ℕ} (s : Vec k K) (j : ℕ) (hj : j < k) :
    ((List.ofFn s).map ZMod.val).getD j 0 = (s ⟨j, hj⟩).val := by
  simp [List.getD_eq_getElem?_getD, hj]

/-- The entries `MatVec` computes are those of `A s + e`. -/
theorem matVec_entries {m d : ℕ} (a : List Bool) (s : Vec d K) (e : Vec m K) (E : List ℕ)
    (hE : ∀ i : Fin m, ((E.getD i 0 : ℕ) : Zq K) = e i) :
    (List.range m).map (fun i => (E.getD i 0 + sumRange d fun j =>
        (chunks (m * d) K a).getD (i * d + j) 0 * ((List.ofFn s).map ZMod.val).getD j 0) % 2 ^ K) =
      (List.ofFn (matOf m d K a *ᵥ s + e)).map ZMod.val := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [← ZMod.val_natCast (n := 2 ^ K)]
  congr 1
  push_cast [sumRange_eq]
  rw [Finset.sum_range, hE ⟨i, h1⟩, add_comm]
  simp only [Pi.add_apply, mulVec, dotProduct, matOf, Matrix.of_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [getD_map_val_ofFn s j j.isLt, ZMod.natCast_zmod_val]

/-- The errors `CBD` computes from the coins of `errEquiv`. -/
theorem cbd_getD {m η : ℕ} (D : Fin m → Coins (η + η)) (i : Fin m) :
    ((((List.range m).map fun k => cbdValue K η
        (((List.ofFn (errEquiv m (η + η) D)).drop (k * (η + η))).take (η + η))).getD i 0 : ℕ) :
        Zq K) = (Regev.Math.binaryMat K D *ᵥ Regev.Math.signs η K) i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
    Option.map_some, Option.getD_some]
  rw [take_drop_errEquiv D i, cbdValue_cast]
  rfl

theorem getD_chunks_one_ofFn {m : ℕ} (c : Coins m) (i : ℕ) (hi : i < m) :
    (chunks m 1 (List.ofFn c)).getD i 0 = (c ⟨i, hi⟩).toNat := by
  rw [chunks_one_of_length' (by simp)]
  simp [bitsToNats, List.getD_eq_getElem?_getD, hi]

theorem cast_toNat (K : ℕ) (b : Bool) : ((b.toNat : ℕ) : Zq K) = bitVal b := by
  cases b <;> simp [bitVal]

/-- The entries `TMatVec` computes are those of `Aᵀ x` for the bits `x` of the coins. -/
theorem tmatVec_entries {m d : ℕ} (a : List Bool) (c : Coins m) :
    (List.range d).map (fun j => (sumRange m fun i =>
        (chunks m 1 (List.ofFn c)).getD i 0 * (chunks (m * d) K a).getD (i * d + j) 0) % 2 ^ K) =
      (List.ofFn ((matOf m d K a)ᵀ *ᵥ fun i => (bitVal (c i) : Zq K))).map ZMod.val := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [← ZMod.val_natCast (n := 2 ^ K)]
  congr 1
  push_cast [sumRange_eq]
  rw [Finset.sum_range]
  simp only [mulVec, dotProduct, matOf, Matrix.transpose_apply, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [getD_chunks_one_ofFn c i i.isLt, cast_toNat, mul_comm]

/-- The entry `MaskDot` computes is `⟨b, x⟩ + encode μ` for the bits `x` of the coins. -/
theorem maskDot_entry {m : ℕ} (c : Coins m) (b : Vec m K) (μ : Bool) :
    ((sumRange m fun i => (chunks m 1 (List.ofFn c)).getD i 0 *
        ((List.ofFn b).map ZMod.val).getD i 0) + μ.toNat * (2 ^ K / 2)) % 2 ^ K =
      (b ⬝ᵥ (fun i => (bitVal (c i) : Zq K)) + encodeBit (2 ^ K) μ).val := by
  rw [← ZMod.val_natCast (n := 2 ^ K)]
  congr 1
  push_cast [sumRange_eq]
  rw [Finset.sum_range]
  congr 1
  · simp only [dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [getD_chunks_one_ofFn c i i.isLt, getD_map_val_ofFn b i i.isLt, cast_toNat,
      ZMod.natCast_zmod_val, mul_comm]
  · cases μ <;> simp [encodeBit]

/-! ### Words -/

theorem wordOf_single (xs : List ℕ) (w : ℕ) : Program.wordOf [(xs, w)] = xs.flatMap (Component.bitsBE w) :=
  rfl

@[simp] theorem flatMap_bitsBE_one_bitsToNats (bs : List Bool) :
    (bitsToNats bs).flatMap (Component.bitsBE 1) = bs :=
  unchunk_one_bitsToNats bs

theorem chunks_one_of_length {n : ℕ} {bs : List Bool} (h : bs.length = n) :
    chunks n 1 bs = bitsToNats bs :=
  chunks_one_of_length' h

theorem fit_bitsToNats {n : ℕ} {bs : List Bool} (h : bs.length = n) :
    fit n (bitsToNats bs) = bitsToNats bs :=
  fit_of_length (by simpa using h)

theorem bitsToNats_append (xs ys : List Bool) :
    bitsToNats xs ++ bitsToNats ys = bitsToNats (xs ++ ys) := by
  simp [bitsToNats]

/-- The bits of a framed word, read at the odd positions of its frame. -/
theorem read_frame (pre w post : List Bool) (N B : ℕ) (hN : N = (pre ++ frameBits w ++ post).length)
    (hB : B = pre.length + 1) :
    (List.range w.length).map (fun k => (chunks N 1 (pre ++ frameBits w ++ post)).toArray[B + 2 * k]!) =
      bitsToNats w := by
  subst hN hB
  rw [chunks_one]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.length_map, List.length_range] at h1
  have hlt : pre.length + 1 + 2 * k < (pre ++ frameBits w ++ post).length := by
    simp; omega
  simp only [List.getElem_map, List.getElem_range, bitsToNats]
  rw [getElem!_pos _ _ (by simpa using hlt)]
  simp only [List.getElem_toArray, List.getElem_map]
  congr 1
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  simp only [show pre.length + 1 + 2 * k - pre.length = 2 * k + 1 by omega]
  exact frameBits_getElem_odd w k h1

/-- A framed bit, read at the odd position of its frame. -/
theorem read_frame_bit (pre post : List Bool) (μ : Bool) (N B : ℕ)
    (hN : N = (pre ++ frameBits [μ] ++ post).length) (hB : B = pre.length + 1) :
    (List.range 1).map (fun k => (chunks N 1 (pre ++ frameBits [μ] ++ post)).toArray[B + k]!) =
      [μ.toNat] := by
  have := read_frame pre [μ] post N B hN hB
  simpa [bitsToNats] using this

end SigabaNeo.Lattices.PKE.Regev
