import Cslib.Probability.PMF
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The geometric integer proposal of the CUDA trapdoor sampler

`trial` models one proposal of `sigaba::mp12::candidate` in `cuda/gaussian.cuh` followed by
one comparison against an exact 192-bit threshold. The random fields are exact and unbiased:
sixteen fair bits, one side bit, a uniform offset in `Fin h` and an independent uniform
192-bit comparison word.

The bucket is the position of the first set bit among the sixteen bits, read from the least
significant one. A draw with no set bit is rejected. For bucket `b` and offset `o` the
magnitude is `b * h + o`. The left side returns `m - magnitude` and the right side returns
`m + 1 + magnitude`. The candidate is kept when the comparison word is below its threshold.

`trial_some` counts the exact output mass. No geometric distribution is postulated: the
factor `2^-(b+1)` is the number of sixteen-bit patterns whose first set bit is at `b`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Finset

/-- The magnitude that the proposal centred at `m` needs to reach `z`. Points at or below
`m` are on the left side and count from `m`. Points above `m` count from `m + 1`. -/
def offset (m z : ℤ) : ℕ := if z ≤ m then (m - z).toNat else (z - m - 1).toNat

/-- The random fields of one proposal: sixteen fair bits in least-significant-first order,
the side bit (`true` is the right side), the offset inside the bucket and the comparison
word below `N`. -/
abbrev Fields (h N : ℕ) := (Fin 16 → Bool) × Bool × Fin h × Fin N

/-- The position of the first set bit, or `none` when all sixteen bits are clear. -/
def bucket (bits : Fin 16 → Bool) : Option (Fin 16) :=
  if hb : ∃ i, bits i = true then some (Fin.find (fun i => bits i = true) hb) else none

/-- The proposed integer for a bucket, a side and an offset. -/
def candidate (m : ℤ) (h : ℕ) (b : Fin 16) (right : Bool) (off : Fin h) : ℤ :=
  if right then m + 1 + ((b.val * h + off.val : ℕ) : ℤ) else m - ((b.val * h + off.val : ℕ) : ℤ)

/-- The deterministic outcome of one proposal on given fields. -/
def outcome (m : ℤ) (h N : ℕ) (threshold : ℤ → ℕ) (ω : Fields h N) : Option ℤ :=
  (bucket ω.1).bind fun b =>
    if ω.2.2.2.val < threshold (candidate m h b ω.2.1 ω.2.2.1) then
      some (candidate m h b ω.2.1 ω.2.2.1)
    else none

/-- One proposal with a uniform comparison word below `N`. -/
noncomputable def trialWith (m : ℤ) (h N : ℕ) [NeZero h] [NeZero N] (threshold : ℤ → ℕ) :
    PMF (Option ℤ) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fields h N)).map (outcome m h N threshold)

/-- One proposal of the CUDA sampler: draw the fields and return `some z` when a bucket
exists and the 192-bit comparison word is below `threshold z`. -/
noncomputable def trial (m : ℤ) (h : ℕ) [NeZero h] (threshold : ℤ → ℕ) : PMF (Option ℤ) :=
  trialWith m h (2 ^ 192) threshold

theorem bucket_eq_some (bits : Fin 16 → Bool) (b : Fin 16) :
    bucket bits = some b ↔ bits b = true ∧ ∀ j < b, bits j = false := by
  unfold bucket
  split_ifs with hb
  · simp [Fin.find_eq_iff]
  · constructor
    · simp
    · rintro ⟨h1, -⟩
      exact (hb ⟨b, h1⟩).elim

theorem candidate_eq (m : ℤ) (h : ℕ) (b : Fin 16) (right : Bool) (off : Fin h) (z : ℤ) :
    candidate m h b right off = z ↔
      right = decide (m < z) ∧ b.val * h + off.val = offset m z := by
  unfold candidate offset
  generalize b.val * h + off.val = k
  cases right <;> simp <;> split_ifs <;> omega

/-- The bit patterns whose first set bit is at `b`, as a product of per-bit choices. -/
def bucketBits (b : Fin 16) : Finset (Fin 16 → Bool) :=
  Fintype.piFinset fun i => if i < b then {false} else if i = b then {true} else univ

theorem mem_bucketBits (b : Fin 16) (bits : Fin 16 → Bool) :
    bits ∈ bucketBits b ↔ bucket bits = some b := by
  rw [bucket_eq_some, bucketBits, Fintype.mem_piFinset]
  constructor
  · intro hall
    refine ⟨by simpa using hall b, fun j hj => by simpa [hj] using hall j⟩
  · rintro ⟨hb, hlt⟩ i
    by_cases hi : i < b
    · simp [hi, hlt i hi]
    · by_cases hib : i = b
      · subst hib; simp [hb]
      · simp [hi, hib]

/-- Exactly `2^(15-b)` of the `2^16` patterns have their first set bit at `b`. -/
theorem card_bucketBits (b : Fin 16) : #(bucketBits b) = 2 ^ (15 - b.val) := by
  rw [bucketBits, Fintype.card_piFinset]
  revert b
  decide

theorem outcome_eq_some (m : ℤ) (h N : ℕ) (threshold : ℤ → ℕ) (hh : 0 < h) (ω : Fields h N)
    (z : ℤ) :
    outcome m h N threshold ω = some z ↔
      ∃ b, bucket ω.1 = some b ∧ b.val = offset m z / h ∧ ω.2.1 = decide (m < z) ∧
        ω.2.2.1.val = offset m z % h ∧ ω.2.2.2.val < threshold z := by
  have key : ∀ b : Fin 16, candidate m h b ω.2.1 ω.2.2.1 = z ↔
      ω.2.1 = decide (m < z) ∧ b.val = offset m z / h ∧ ω.2.2.1.val = offset m z % h := by
    intro b
    rw [candidate_eq]
    have hu := Nat.div_mod_unique hh (a := offset m z) (d := b.val) (c := ω.2.2.1.val)
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨e1, e2⟩ := hu.2 ⟨by rw [← h2]; ring, ω.2.2.1.isLt⟩
      exact ⟨h1, e1.symm, e2.symm⟩
    · rintro ⟨h1, h2, h3⟩
      have e := (hu.1 ⟨h2.symm, h3.symm⟩).1
      exact ⟨h1, by rw [← e]; ring⟩
  unfold outcome
  cases hb : bucket ω.1 with
  | none => simp
  | some b =>
    simp only [Option.bind_some, Option.some.injEq, exists_eq_left']
    constructor
    · intro hz
      split_ifs at hz with hlt
      · have hc := Option.some.inj hz
        obtain ⟨h1, h2, h3⟩ := (key b).1 hc
        exact ⟨h2, h1, h3, hc ▸ hlt⟩
    · rintro ⟨h2, h1, h3, hlt⟩
      have hc := (key b).2 ⟨h1, h2, h3⟩
      rw [hc]
      simp [hlt]

theorem uniformOfFintype_map_apply {α β : Type*} [Fintype α] [Nonempty α] [DecidableEq β]
    (f : α → β) (y : β) :
    (Cslib.Probability.PMF.uniformOfFintype α).map f y = (#{a | f a = y} : ENNReal) / Fintype.card α := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp [Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_ite, eq_comm, div_eq_mul_inv]

theorem trialWith_some (m : ℤ) (h N : ℕ) [NeZero h] [NeZero N] (threshold : ℤ → ℕ)
    (ht : ∀ z, threshold z ≤ N) (z : ℤ) :
    trialWith m h N threshold (some z) =
      if offset m z / h < 16 then
        ENNReal.ofReal (((threshold z : ℝ) / N) / (4 * (h : ℝ) * 2 ^ (offset m z / h)))
      else 0 := by
  have hh : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [trialWith, uniformOfFintype_map_apply]
  split_ifs with hlt
  · have hset : ({ω | outcome m h N threshold ω = some z} : Finset (Fields h N)) =
        bucketBits ⟨offset m z / h, hlt⟩ ×ˢ ({decide (m < z)} : Finset Bool) ×ˢ
          ({⟨offset m z % h, Nat.mod_lt _ hh⟩} : Finset (Fin h)) ×ˢ
          ({r | r.val < threshold z} : Finset (Fin N)) := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, mem_bucketBits,
        outcome_eq_some m h N threshold hh, Fin.ext_iff]
      constructor
      · rintro ⟨b, hb, hv, h1, h2, h3⟩
        have : b = ⟨offset m z / h, hlt⟩ := Fin.ext hv
        exact ⟨this ▸ hb, h1, h2, h3⟩
      · rintro ⟨hb, h1, h2, h3⟩
        exact ⟨_, hb, rfl, h1, h2, h3⟩
    rw [hset]
    simp only [card_product, card_singleton, card_bucketBits, Fin.card_filter_val_lt,
      Nat.min_eq_right (ht z), Fintype.card_prod, Fintype.card_pi, Fintype.card_bool,
      Fintype.card_fin, prod_const, card_univ, one_mul]
    generalize offset m z / h = b at hlt
    have h2 : (65536 : ℝ) = 2 ^ (15 - b) * 2 ^ b * 2 := by
      rw [show (65536 : ℝ) = 2 ^ 16 by norm_num, ← pow_add, ← pow_succ]
      congr 1
      omega
    have hreal : ((threshold z : ℝ) / N) / (4 * (h : ℝ) * 2 ^ b) =
        ((2 ^ (15 - b) * threshold z : ℕ) : ℝ) / ((2 ^ 16 * (2 * (h * N)) : ℕ) : ℝ) := by
      have : (h : ℝ) ≠ 0 := by positivity
      have : (N : ℝ) ≠ 0 := by positivity
      push_cast
      rw [h2]
      field_simp
      norm_num
    rw [hreal, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  · have hset : ({ω | outcome m h N threshold ω = some z} : Finset (Fields h N)) = ∅ := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, outcome_eq_some m h N threshold hh,
        notMem_empty, iff_false]
      rintro ⟨b, -, hv, -⟩
      exact hlt (hv ▸ b.isLt)
    rw [hset]
    simp

/-- The exact mass of each proposal outcome. The point `z` at magnitude `offset m z` lies in
bucket `offset m z / h`. It has proposal mass `2^-bucket / (4 h)` and is then kept with
probability `threshold z / 2^192`. Points beyond the sixteenth bucket are never returned. -/
theorem trial_some (m : ℤ) (h : ℕ) [NeZero h] (threshold : ℤ → ℕ)
    (ht : ∀ z, threshold z ≤ 2 ^ 192) (z : ℤ) :
    trial m h threshold (some z) =
      if offset m z / h < 16 then
        ENNReal.ofReal (((threshold z : ℝ) / 2 ^ 192) / (4 * (h : ℝ) * 2 ^ (offset m z / h)))
      else 0 := by
  rw [trial, trialWith_some m h (2 ^ 192) threshold ht z, Nat.cast_pow, Nat.cast_ofNat]

end SigabaNeo.Lattices.GPU.Trapdoor
