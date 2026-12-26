import SigabaNeoStd.Examples.Regev.Spec
import SigabaNeoStd.Encode.Laws

/-!
# Words read by the IND-CPA proof of the Regev graph

* `matOf_matWord`: reading a matrix back from its row-major big-endian word;
* `roAnswer_eq`: a uniform answer of the random oracle is the word of a uniform matrix;
* `matWord_matOf`: every answer of the random oracle is the word of the matrix read from it;
* `decodeLR_eq`: the left-or-right query decoded by the simulation is the typed decoding of the
  game.
-/

namespace SigabaNeo.Examples.Regev

open SigabaNeo.DSL SigabaNeo.Graph Cslib Matrix
open RegevPKE (Zq Vec Mat unif matrixBits rows dim width)

/-! ### Big-endian words -/

private theorem foldl_bitsBE (w x acc : ℕ) :
    (IR.bitsBE w x).foldl (fun acc b => 2 * acc + b.toNat) acc = acc * 2 ^ w + x % 2 ^ w := by
  induction w generalizing acc with
  | zero => simp [IR.bitsBE, Nat.mod_one]
  | succ w ih =>
    have hb : IR.bitsBE (w + 1) x = x.testBit w :: IR.bitsBE w x := by
      simp [IR.bitsBE, List.range_succ]
    rw [hb, List.foldl_cons, ih, Nat.mod_pow_succ, Nat.toNat_testBit, pow_succ]
    ring

theorem ofBits_bitsBE (w x : ℕ) : ofBits (IR.bitsBE w x) = x % 2 ^ w := by
  have h := foldl_bitsBE w x 0
  simpa [ofBits, Program.ofBitsBE] using h

@[simp] theorem length_bitsBE (w x : ℕ) : (IR.bitsBE w x).length = w := by simp [IR.bitsBE]

@[simp] theorem length_zword (K : ℕ) (x : Zq K) : (zword K x).length = K := length_bitsBE _ _

theorem length_vecWord {n K : ℕ} (v : Vec n K) : (vecWord v).length = n * K := by
  simp [vecWord, List.length_flatMap, List.sum_ofFn]

theorem length_matWord {m n K : ℕ} (A : Mat m n K) : (matWord A).length = m * n * K := by
  simp [matWord, List.length_flatten, List.sum_ofFn, length_vecWord, mul_assoc]

/-- A block of a concatenation of words of one length. -/
private theorem flatten_block {α : Type} (K R : ℕ) :
    ∀ (L : List (List α)), (∀ x ∈ L, x.length = R) → ∀ (i : ℕ) (hi : i < L.length) (t : ℕ),
      t + K ≤ R → ((L.flatten).drop (i * R + t)).take K = ((L[i]).drop t).take K
  | [], _, i, hi, _, _ => by simp at hi
  | x :: L, hL, 0, _, t, ht => by
    have hx : x.length = R := hL x (by simp)
    simp only [List.flatten_cons, zero_mul, zero_add, List.getElem_cons_zero]
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  | x :: L, hL, i + 1, hi, t, ht => by
    have hx : x.length = R := hL x (by simp)
    simp only [List.flatten_cons, List.getElem_cons_succ]
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hx]; nlinarith), List.nil_append, hx,
      show (i + 1) * R + t - R = i * R + t by rw [Nat.add_mul]; omega]
    exact flatten_block K R L (fun y hy => hL y (by simp [hy])) i (by simpa using hi) t ht

private theorem matWord_block {m n K : ℕ} (A : Mat m n K) (i : Fin m) (j : Fin n) :
    ((matWord A).drop ((i.val * n + j.val) * K)).take K = zword K (A i j) := by
  have hrow : ∀ x ∈ List.ofFn (fun i => vecWord (A i)), x.length = n * K := by
    intro x hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
    exact length_vecWord _
  have h1 := flatten_block K (n * K) _ hrow i.val (by simp) (j.val * K)
    (by nlinarith [j.isLt])
  rw [show (i.val * n + j.val) * K = i.val * (n * K) + j.val * K by ring]
  unfold matWord
  rw [h1, List.getElem_ofFn]
  have hent : ∀ x ∈ (List.ofFn (A i)).map (zword K), x.length = K := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact length_zword _ _
  have h2 := flatten_block K K _ hent j.val (by simp) 0 (by omega)
  simp only [add_zero] at h2
  unfold vecWord
  rw [List.flatMap_def, h2]
  simp [List.take_of_length_le]

/-- Reading the matrix back from its word. -/
theorem matOf_matWord {m n K : ℕ} (A : Mat m n K) : matOf m n K (matWord A) = A := by
  ext i j
  have hk : i.val * n + j.val < m * n := by nlinarith [i.isLt, j.isLt]
  simp only [matOf, Matrix.of_apply, chunks, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
  rw [matWord_block A i j, length_zword, Nat.sub_self, List.replicate_zero, List.append_nil,
    zword, ofBits_bitsBE, Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val]

theorem matWord_injective {m n K : ℕ} : Function.Injective (matWord (m := m) (n := n) (K := K)) :=
  fun A B h => by rw [← matOf_matWord A, h, matOf_matWord]

/-- The word of a matrix as a fixed-length encoding. -/
def matEnc (m n K : ℕ) : SigabaNeo.Encode.FixedEnc (Mat m n K) (m * n * K) :=
  ⟨matWord, matWord_injective, length_matWord⟩

/-- The answer of the random oracle as a fixed-length encoding. -/
def answerEnc (k : ℕ) : SigabaNeo.Encode.FixedEnc (BitVec k) k :=
  ⟨bits, HasBits.bits_injective, fun _ => List.length_ofFn⟩

theorem uniform_matWord (m n K : ℕ) :
    (unif (Mat m n K)).map matWord = BitString.uniformList (m * n * K) := by
  apply SigabaNeo.Encode.uniform_map_enc (matEnc m n K)
  rw [Fintype.card_congr (Matrix.of (m := Fin m) (n := Fin n) (α := Zq K)).symm]
  simp only [Zq, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
  congr 1
  ring

theorem uniform_bits (k : ℕ) :
    (unif (BitVec k)).map (bits : BitVec k → Bits) = BitString.uniformList k := by
  apply SigabaNeo.Encode.uniform_map_enc (answerEnc k)
  rw [Fintype.card_congr (⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩ :
    BitVec k ≃ Fin (2 ^ k)), Fintype.card_fin]

/-- A fresh answer of the random oracle is the word of a uniform matrix. -/
theorem roAnswer_eq (κ : ℕ) :
    roAnswer κ = (unif (Mat (rows κ) (dim κ) (width κ))).map matWord := by
  rw [roAnswer, uniform_matWord, ← uniform_bits]
  rfl

/-- Every answer of the random oracle is the word of the matrix read from it. -/
theorem matWord_matOf {κ : ℕ} (y : BitVec (matrixBits κ)) :
    matWord (matOf (rows κ) (dim κ) (width κ) (bits y)) = bits y := by
  have hm : bits y ∈ ((unif (Mat (rows κ) (dim κ) (width κ))).map matWord).support := by
    rw [← roAnswer_eq, roAnswer, PMF.mem_support_map_iff]
    exact ⟨y, by simp [unif], rfl⟩
  obtain ⟨A, -, hA⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
  rw [← hA, matOf_matWord]

/-- The matrix read from a uniform answer of the random oracle is uniform. -/
theorem uniform_matOf (κ : ℕ) :
    (unif (BitVec (matrixBits κ))).map (fun y => matOf (rows κ) (dim κ) (width κ) (bits y)) =
      unif (Mat (rows κ) (dim κ) (width κ)) := by
  have h := roAnswer_eq κ
  rw [roAnswer] at h
  have h' := congrArg (PMF.map (matOf (rows κ) (dim κ) (width κ))) h
  rw [PMF.map_comp, PMF.map_comp] at h'
  rw [show (fun y : BitVec (matrixBits κ) => matOf (rows κ) (dim κ) (width κ) (bits y)) =
    matOf (rows κ) (dim κ) (width κ) ∘ bits from rfl, h']
  rw [show matOf (rows κ) (dim κ) (width κ) ∘ matWord = id from funext matOf_matWord, PMF.map_id]

/-! ### Left-or-right queries -/

theorem bits_pair (x y : Bool) : bits (x, y) = lrWord x y := by
  cases x <;> cases y <;> rfl

theorem decodeLR_some {q : Bits} {v : Bool × Bool} (h : decodeLR q = some v) :
    q = lrWord v.1 v.2 := by
  unfold decodeLR at h
  split at h
  · cases h; rfl
  · cases h

/-- The simulation decodes a left-or-right query as the game does. -/
theorem decodeLR_eq (q : Bits) : decodeLR q = (fromBits q : Option (Bool × Bool)) := by
  cases h : (fromBits q : Option (Bool × Bool)) with
  | none =>
    cases hd : decodeLR q with
    | none => rfl
    | some v =>
      have hq := decodeLR_some hd
      rw [← bits_pair] at hq
      rw [hq, HasBits.fromBits_bits] at h
      cases h
  | some v =>
    have hq := HasBits.fromBits_eq_some.mp h
    rw [bits_pair] at hq
    subst hq
    rfl

end SigabaNeo.Examples.Regev
