import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.RingMac
import SigabaNeoStd.Lattices.Automorphism.Ring

/-!
# Ring automorphisms on words

A ring element of `ℤ_{2^K − 1}[X]/(X^N + 1)` is a word of `N` blocks of `K` bits, coefficient `0`
first (`RingArithmetic.decW`). This file gives the word identities behind a column program for
`σ_d(a) = a(X^d)`, by the rotations of `SigabaNeoStd.Lattices.Algo.NegaG` (`rhoG_iter_eA`):

* `rotW K`: multiplication by `X⁻¹` (`decW_rotW`), the word of `RingArithmetic.negRot`;
* `addW`: blockwise addition modulo `2^K − 1` (`decW_addW`);
* `maskW`: the first block of a word, the others zero (`decW_maskW_rot`): the coefficient `j`
  of `a` as a constant, read from the word rotated by `j K` bits;
* `hW`: Horner's rule `e_{j+1} = X^{−d} (e_j + a_j)` (`decW_hW`), and `autW` its result after
  the final `X^{−d N}`, which is `σ_d(a)` (`decW_autW`);
* `canonW`: the canonical representatives of the blocks.

The exponent `d` is a power `g^e` reduced modulo `2N`, by square-and-multiply over the bits of `e`
(`expR`, `expR_take`).
-/

namespace SigabaNeo.ComponentMachines.Automorphism

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines.RingArithmetic
open Cslib SigabaNeo.Lattices.Algo.NegaG

/-! ### Multiplication by `X⁻¹` -/

/-- The word of `X⁻¹ e`: the blocks moved down, the complemented first block to the top. -/
def rotW (K : ℕ) (l : List Bool) : List Bool := l.drop K ++ (l.take K).map (!·)

theorem length_rotW {K : ℕ} {l : List Bool} (h : K ≤ l.length) : (rotW K l).length = l.length := by
  simp only [rotW, List.length_append, List.length_drop, List.length_map, List.length_take]
  omega

theorem decW_rotW {N K : ℕ} (hN : 0 < N) {l : List Bool} (hl : l.length = N * K) :
    decW N K (rotW K l) = rhoG (decW N K l) := by
  refine ext_coefG fun i hi => ?_
  rw [coefG_decW _ hi, coefG_rhoG _ hi, rotW, blk_negRot hl hi]
  split_ifs with h
  · rw [coefG_decW _ h]
  · rw [cast_sub_two_pow (blk_le _), coefG_decW _ hN]

theorem rotW_iter {N K : ℕ} (hN : 0 < N) : ∀ (d : ℕ) {l : List Bool}, l.length = N * K →
    ((rotW K)^[d] l).length = N * K ∧ decW N K ((rotW K)^[d] l) = rhoG^[d] (decW N K l)
  | 0, _, hl => ⟨hl, rfl⟩
  | d + 1, l, hl => by
    obtain ⟨h1, h2⟩ := rotW_iter hN d hl
    have hK : K ≤ ((rotW K)^[d] l).length := by rw [h1]; exact Nat.le_mul_of_pos_left K hN
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨by rw [length_rotW hK, h1], by rw [decW_rotW hN h1, h2]⟩

/-! ### Blockwise addition -/

/-- The blockwise sum modulo `2^K − 1` (not canonical). -/
def addW (N K : ℕ) (v A : List Bool) : List Bool :=
  (List.range N).flatMap fun i => Component.bitsBE K (mfold K (blk K i v + blk K i A))

theorem length_addW (N K : ℕ) (v A : List Bool) : (addW N K v A).length = N * K :=
  length_flat_bitsBE K _ N

theorem mfold_blk_lt (K i : ℕ) (v A : List Bool) : mfold K (blk K i v + blk K i A) < 2 ^ K :=
  mfold_lt (by have := blk_lt K i v; have := blk_lt K i A; have := two_pow_succ_eq K; omega)

theorem decW_addW {N K : ℕ} (v A : List Bool) :
    decW N K (addW N K v A) = decW N K v + decW N K A := by
  refine ext_coefG fun i hi => ?_
  rw [coefG_add, coefG_decW _ hi, coefG_decW _ hi, coefG_decW _ hi, addW,
    blk_range_flatMap (fun j => mfold_blk_lt K j v A) hi, cast_mfold, Nat.cast_add]

/-! ### The first block -/

/-- The first block of `l`, the others zero. -/
def maskW (K : ℕ) (l : List Bool) : List Bool := l.take K ++ List.replicate (l.length - K) false

theorem length_maskW {K : ℕ} {l : List Bool} (h : K ≤ l.length) : (maskW K l).length = l.length := by
  simp only [maskW, List.length_append, List.length_take, List.length_replicate]; omega

theorem blk_maskW {K : ℕ} {l : List Bool} (h : K ≤ l.length) (i : ℕ) :
    blk K i (maskW K l) = if i = 0 then blk K 0 l else 0 := by
  unfold blk maskW
  split_ifs with hi
  · subst hi
    have hk : K ≤ (l.take K).length := by simp; omega
    rw [Nat.zero_mul, List.drop_zero, List.drop_zero, List.take_append_of_le_length hk,
      List.take_take, min_self]
  · have hk : (l.take K).length ≤ i * K := by
      simp only [List.length_take]
      have := Nat.mul_le_mul_right K (show 1 ≤ i by omega)
      omega
    rw [List.drop_append, List.drop_eq_nil_of_le hk, List.nil_append, List.drop_replicate,
      List.take_replicate, bitsVal_replicate_false]

/-- The value of the masked word: a constant. -/
theorem decW_maskW {N K : ℕ} (hN : 0 < N) {l : List Bool} (hl : l.length = N * K) :
    decW N K (maskW K l) = single0 (coefG (decW N K l) 0) := by
  have hK : K ≤ l.length := by rw [hl]; exact Nat.le_mul_of_pos_left K hN
  refine ext_coefG fun i hi => ?_
  rw [coefG_decW _ hi, blk_maskW hK, single0, coefG_ofCoeffs _ hi, coefG_decW _ hN]
  split_ifs <;> simp

/-- Rotating by `j` blocks brings coefficient `j` first. -/
theorem blk_rot_mul {N K j : ℕ} {l : List Bool} (hl : l.length = N * K) (hj : j < N) :
    blk K 0 (rot (j * K) l) = blk K j l := by
  have h : j * K + K ≤ l.length := by
    rw [hl, ← Nat.succ_mul]; exact Nat.mul_le_mul_right K hj
  unfold blk
  rw [Nat.zero_mul, List.drop_zero, take_rot h]

theorem length_rot_mul {N K j : ℕ} {l : List Bool} (hl : l.length = N * K) (hj : j ≤ N) :
    (rot (j * K) l).length = N * K := by
  rw [length_rot _ _ (by rw [hl]; exact Nat.mul_le_mul_right K hj), hl]

theorem decW_maskW_rot {N K j : ℕ} (hN : 0 < N) {l : List Bool} (hl : l.length = N * K)
    (hj : j < N) :
    decW N K (maskW K (rot (j * K) l)) = single0 (coefG (decW N K l) j) := by
  rw [decW_maskW hN (length_rot_mul hl hj.le), coefG_decW _ hN, coefG_decW _ hj,
    blk_rot_mul hl hj]

/-! ### Horner's rule for the automorphism -/

/-- The zero word. -/
theorem decW_zeros (N K : ℕ) : decW N K (List.replicate (N * K) false) = 0 := by
  refine ext_coefG fun i hi => ?_
  rw [coefG_decW _ hi, coefG_zero, blk, List.drop_replicate, List.take_replicate,
    bitsVal_replicate_false, Nat.cast_zero]

/-- One round: add coefficient `j` of `l`, multiply by `X^{−d}`. -/
def hStep (N K d : ℕ) (l : List Bool) (j : ℕ) (e : List Bool) : List Bool :=
  (rotW K)^[d] (addW N K e (maskW K (rot (j * K) l)))

/-- The accumulator after `j` rounds. -/
def hW (N K d : ℕ) (l : List Bool) : ℕ → List Bool
  | 0 => List.replicate (N * K) false
  | j + 1 => hStep N K d l j (hW N K d l j)

theorem length_hStep {N K : ℕ} (hN : 0 < N) (d : ℕ) (l : List Bool) (j : ℕ) (e : List Bool) :
    (hStep N K d l j e).length = N * K :=
  (rotW_iter hN d (length_addW N K _ _)).1

theorem length_hW {N K : ℕ} (hN : 0 < N) (d : ℕ) (l : List Bool) :
    ∀ j, (hW N K d l j).length = N * K
  | 0 => List.length_replicate
  | _ + 1 => length_hStep hN d l _ _

theorem decW_hW {N K : ℕ} (hN : 0 < N) (d : ℕ) {l : List Bool} (hl : l.length = N * K) :
    ∀ j ≤ N, decW N K (hW N K d l j) = eA (decW N K l) d j
  | 0, _ => decW_zeros N K
  | j + 1, hj => by
    rw [hW, hStep, (rotW_iter hN d (length_addW N K _ _)).2, decW_addW, decW_hW hN d hl j (by omega),
      decW_maskW_rot hN hl (by omega), eA]

/-- The final rounds: `X^{−d}` applied `N` times. -/
def autW (N K d : ℕ) (l : List Bool) : List Bool := ((rotW K)^[d])^[N] (hW N K d l N)

theorem length_autW {N K : ℕ} (hN : 0 < N) (d : ℕ) (l : List Bool) :
    (autW N K d l).length = N * K := by
  rw [autW, ← Function.iterate_mul]
  exact (rotW_iter hN _ (length_hW hN d l N)).1

/-- **The automorphism on words.** -/
theorem decW_autW {N K : ℕ} (hN : 0 < N) (d : ℕ) {l : List Bool} (hl : l.length = N * K) :
    decW N K (autW N K d l) = SigabaNeo.Lattices.aut N d (decW N K l) := by
  rw [autW, ← Function.iterate_mul, (rotW_iter hN _ (length_hW hN d l N)).2,
    decW_hW hN d hl N le_rfl, rhoG_iter_eA hN]

/-! ### Canonical blocks -/

/-- The canonical representatives of the blocks. -/
def canonW (N K : ℕ) (v : List Bool) : List Bool :=
  (List.range N).flatMap fun i => Component.bitsBE K (canonV K (blk K i v))

theorem length_canonW (N K : ℕ) (v : List Bool) : (canonW N K v).length = N * K :=
  length_flat_bitsBE K _ N

/-! ### Square-and-multiply -/

/-- One round of square-and-multiply modulo `Q`. -/
def expR (G Q R : ℕ) (b : Bool) : ℕ := if b then R * R % Q * G % Q else R * R % Q

theorem expR_pow (G Q v : ℕ) (b : Bool) :
    expR G Q (G ^ v % Q) b = G ^ (2 * v + b.toNat) % Q := by
  unfold expR
  have hsq : G ^ v % Q * (G ^ v % Q) % Q = G ^ (2 * v) % Q := by
    rw [← Nat.mul_mod, ← pow_add, two_mul]
  cases b
  · simp [hsq]
  · simp only [hsq, ite_true, Bool.toNat_true, pow_succ]
    rw [Nat.mod_mul_mod]

/-- The register after `j` rounds over the bits of `E`. -/
theorem expR_take (G Q : ℕ) (E : List Bool) :
    ∀ j ≤ E.length, (List.range j).foldl (fun R i => expR G Q R (hd (E.drop i))) (1 % Q) =
      G ^ bitsVal (E.take j) % Q
  | 0, _ => by simp
  | j + 1, hj => by
    rw [List.range_succ, List.foldl_append, expR_take G Q E j (by omega), List.foldl_cons,
      List.foldl_nil, expR_pow, bitsVal_take_succ (by omega)]

end SigabaNeo.ComponentMachines.Automorphism
