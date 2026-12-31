import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Placement

/-!
# Radix-independent descent from the lifted target

A successful step supplies the next signed residual to the smaller
prefix. Its coefficient is placed in the high slot after that prefix
succeeds. All arithmetic before truncation is modulo 2^128.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open SigabaNeo.Fixed.Unsigned (blockAt)
open SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric Lanes

variable {C : Context} {r : C.Input} {N b n i k m : ℕ} {u : Cursor} {α : Type}

def lastDigit (x : Word C 128) : Result C 1 :=
  (Word.constant 1 1).cat (x.slice 0 64)

theorem lastDigit_eq {x : Word C 128} {v : ℤ} (hx : x.bits r = BitVec.ofInt 128 v)
    (f : ZV 1 → α) : Stores r (lastDigit x) f (some (f (fun _ ↦ v))) := by
  constructor
  · rw [lastDigit, ok, isSet_eq, Word.bits_cat, Word.bits_constant, BitVec.testBit_toNat,
      BitVec.getLsbD_append, ite_eq_right (by decide : ¬64*1 < 64)]
    rfl
  · intro z h
    refine ⟨fun _ ↦ v, Option.some.inj h, ?_⟩
    intro i
    rw [lastDigit, values_cat, Word.bits_slice, hx, low_signed _ (by decide), blockAt,
      Fin.eq_zero i]
    exact BitVec.extractLsb'_eq_self

def weight (b i : ℕ) (x : Word C 128) : Word C 128 :=
  timesLow x (.constant 128 (b^(i+1))) (by decide)

theorem weight_eq {x : Word C 128} {v : ℤ} (hx : x.bits r = BitVec.ofInt 128 v) (b i : ℕ) :
    (weight b i x).bits r = BitVec.ofInt 128 (v * (b:ℤ)^(i+1)) := by
  rw [weight, timesLow_eq, hx, Word.bits_constant, BitVec.ofInt_mul, ← Nat.cast_pow,
    BitVec.ofInt_natCast]

def descend (b N : ℕ) : (i : ℕ) → {C : Context} →
    Word C 128 → Word C (65*N) → Result C (i+1)
  | 0, _, x, _ => lastDigit x
  | i+1, _, x, a =>
    let v := seek (digitHalf b) (digitShape b i) N (weight b i x) a
    continueWith v x fun t z w ↦
      insertDigit (i+1) 0 (descend b N i (t.sub (weight b i z)) w) z

variable (pr : Radix 2013265921 b n (Profile.G b) 0)

theorem run_done (u : Cursor) (x : α) (m : ℕ) :
    u.run (Script.done x : Script (1/2^18) m _) = some x := by
  unfold Cursor.run Script.read
  generalize u.left = n
  cases n <;> rfl

theorem descend_eq (i : ℕ) (hi : i ≤ n) {v : ℤ} (f : ZV (i+1) → α)
    {a : Word C (65*N)} {x : Word C 128} (ha : OnTape (a.bits r) u)
    (hx : x.bits r = BitVec.ofInt 128 v)
    (hv : |(v:ℝ)| ≤ 32 * Profile.G b * Real.sqrt (Digits.norm b i)) :
    Stores r (descend b N i x a) f (u.run (descendingScript pr i hi v f)) := by
  induction i generalizing C u v with
  | zero =>
    rw [descend]
    change Stores r (lastDigit x) f (u.run (Script.done (f (fun _ ↦ v)) :
      Script (1/2^18) (columnStep b n) _))
    rw [run_done]
    exact lastDigit_eq hx f
  | succ i ih =>
    rw [descend]
    have hp := digit_scale pr i hi
    have h := seek_eq hp (digit_ready pr hi v hv) (digitStep_le b n)
      (fun z ↦ descendingScript pr i (Nat.le_of_succ_le hi) (Digits.remaining b i v z)
        (fun y ↦ f (Fin.snoc y z))) (weight_eq hx b i) ha N (ha.length rfl)
    apply h.resume
    intro D s y z w j c hy hz hw hj
    let := hp.ne
    have hd := digit_range pr.base pr.g_pos v j (i := i) hv
      ((proposal_support hj).trans (by gcongr; exact hp.lower))
    have ht : (y.sub (weight b i z)).bits s = BitVec.ofInt 128 (Digits.remaining b i v j) := by
      rw [Word.bits_sub, hy, hx, weight_eq hz, Digits.remaining, mul_comm _ j, ofInt_sub]
    apply Stores.insert _ hz
    simp only [insertAfter_end]
    exact ih _ (fun y ↦ f (Fin.snoc y j)) hw ht hd.2

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
