import SigabaNeoStd.Machines.ComponentMachine.Gaussian.Blocks
import SigabaNeoStd.Lattices.Trapdoor.MP12.Tape

/-!
# The loops of the Gaussian tape reader as state machines

`Dyadic.readTape` reads its tape front to back. The machine keeps a small state per loop: a
running test (`TSt`), the tests of an attempt (`ESt`), the attempts of a coefficient (`ASt`). The
iterates of the step functions are the values of the reader on the coins left
(`stepT_iter_res`, `stepE_iter`, `stepA_iter_val`).
-/

namespace SigabaNeo.ComponentMachines.Gaussian

open SigabaNeo.Tape SigabaNeo.Lattices.Trapdoor.MP12

/-! ### Prefixes -/

theorem evenRun_take (h m : ℕ) : ∀ (j a : ℕ) (cs : List Bool),
    Dyadic.evenRun h m j a (cs.take (j * Dyadic.tripleBits h)) = Dyadic.evenRun h m j a cs
  | 0, _, _ => rfl
  | j + 1, a, cs => by
    have e : (j + 1) * Dyadic.tripleBits h = Dyadic.tripleBits h + j * Dyadic.tripleBits h := by
      ring
    have e1 : (cs.take ((j + 1) * Dyadic.tripleBits h)).take h = cs.take h := by
      rw [List.take_take, e, Dyadic.tripleBits]; congr 1; omega
    have e2 : ((cs.take ((j + 1) * Dyadic.tripleBits h)).drop h).take h = (cs.drop h).take h := by
      rw [List.drop_take, List.take_take, e, Dyadic.tripleBits]; congr 1; omega
    have e3 : ((cs.take ((j + 1) * Dyadic.tripleBits h)).drop (h + h)).take h =
        (cs.drop (h + h)).take h := by
      rw [List.drop_take, List.take_take, e, Dyadic.tripleBits]; congr 1; omega
    have e4 : (cs.take ((j + 1) * Dyadic.tripleBits h)).drop (Dyadic.tripleBits h) =
        (cs.drop (Dyadic.tripleBits h)).take (j * Dyadic.tripleBits h) := by
      rw [List.drop_take, e]; congr 1; omega
    simp only [Dyadic.evenRun, e1, e2, e3, e4, evenRun_take h m j]

theorem tests_take (x m : ℕ) : ∀ (i : ℕ) (cs : List Bool),
    Dyadic.tests x m i (cs.take (i * Dyadic.testBits x)) = Dyadic.tests x m i cs
  | 0, _ => rfl
  | i + 1, cs => by
    have e : (i + 1) * Dyadic.testBits x = Dyadic.testBits x + i * Dyadic.testBits x := by ring
    have e1 : (cs.take ((i + 1) * Dyadic.testBits x)).take (Dyadic.testBits x) =
        cs.take (Dyadic.testBits x) := by
      rw [List.take_take, e]; congr 1; omega
    have e2 : (cs.take ((i + 1) * Dyadic.testBits x)).drop (Dyadic.testBits x) =
        (cs.drop (Dyadic.testBits x)).take (i * Dyadic.testBits x) := by
      rw [List.drop_take, e]; congr 1; omega
    simp only [Dyadic.tests, e1, e2, tests_take x m i]

/-! ### A running test -/

/-- A running test: whether it is still active, its result so far, the preceding rank as a
word, and the coins left. -/
structure TSt where
  act : Bool
  res : Bool
  prev : List Bool
  cs : List Bool

/-- One triple of words of `h` bits against the threshold `m`. -/
def stepT (h m : ℕ) (σ : TSt) : TSt :=
  ⟨σ.act && decide (bitsVal (σ.cs.take h) < m) && decide (bitsVal ((σ.cs.drop h).take h) < m) &&
      decide (bitsVal ((σ.cs.drop (h + h)).take h) < bitsVal σ.prev),
    xor σ.res (σ.act && decide (bitsVal (σ.cs.take h) < m) &&
      decide (bitsVal ((σ.cs.drop h).take h) < m) &&
      decide (bitsVal ((σ.cs.drop (h + h)).take h) < bitsVal σ.prev)),
    false :: (σ.cs.drop (h + h)).take h, σ.cs.drop (h + h + h)⟩

theorem stepT_iter_cs (h m : ℕ) : ∀ (j : ℕ) (σ : TSt),
    ((stepT h m)^[j] σ).cs = σ.cs.drop (j * (h + h + h))
  | 0, σ => by simp
  | j + 1, σ => by
    rw [Function.iterate_succ_apply, stepT_iter_cs h m j, stepT, List.drop_drop]
    congr 1; ring

theorem stepT_iter_prev (h m : ℕ) : ∀ (j : ℕ) (σ : TSt), σ.prev.length = h + 1 →
    j * (h + h + h) ≤ σ.cs.length → ((stepT h m)^[j] σ).prev.length = h + 1
  | 0, σ, hp, _ => hp
  | j + 1, σ, _, hc => by
    rw [Function.iterate_succ_apply]
    have e : (j + 1) * (h + h + h) = j * (h + h + h) + (h + h + h) := by ring
    refine stepT_iter_prev h m j _ ?_ ?_
    · simp only [stepT, List.length_cons, List.length_take, List.length_drop]; omega
    · simp only [stepT, List.length_drop]; omega

theorem stepT_iter_res (h m : ℕ) : ∀ (j : ℕ) (σ : TSt),
    ((stepT h m)^[j] σ).res =
      if σ.act then (σ.res == Dyadic.evenRun h m j (bitsVal σ.prev) σ.cs) else σ.res
  | 0, σ => by simp [Dyadic.evenRun]
  | j + 1, σ => by
    rw [Function.iterate_succ_apply, stepT_iter_res h m j]
    obtain ⟨a, r, p, cs⟩ := σ
    simp only [stepT, Dyadic.evenRun, Dyadic.tripleBits, bitsVal_cons_false]
    generalize Dyadic.evenRun h m j _ _ = E
    by_cases h1 : bitsVal (cs.take h) < m <;> by_cases h2 : bitsVal ((cs.drop h).take h) < m <;>
      by_cases h3 : bitsVal ((cs.drop (h + h)).take h) < bitsVal p <;>
      cases a <;> cases r <;> cases E <;> simp [h1, h2, h3]

/-! ### The tests of an attempt -/

/-- The tests of an attempt: whether all tests so far accept, and the coins left. -/
structure ESt where
  ok : Bool
  cs : List Bool

/-- One exponential test at precision `x` against the threshold `m`. -/
def stepE (x m : ℕ) (σ : ESt) : ESt :=
  ⟨σ.ok && Dyadic.evenRun (2 * x) m (4 * x) (2 ^ (2 * x)) σ.cs, σ.cs.drop (Dyadic.testBits x)⟩

theorem stepE_iter (x m : ℕ) : ∀ (i : ℕ) (σ : ESt),
    (stepE x m)^[i] σ = ⟨σ.ok && Dyadic.tests x m i σ.cs, σ.cs.drop (i * Dyadic.testBits x)⟩
  | 0, σ => by simp [Dyadic.tests]
  | i + 1, σ => by
    rw [Function.iterate_succ_apply, stepE_iter x m i]
    have := evenRun_take (2 * x) m (4 * x) (2 ^ (2 * x)) σ.cs
    rw [← Dyadic.testBits] at this
    simp only [stepE, Dyadic.tests, this, List.drop_drop, Bool.and_assoc]
    congr 2; ring

/-! ### The attempts of a coefficient -/

/-- The attempts of a coefficient: whether one was accepted, the value modulo `2^K − 1` of the
first accepted one, and the coins left. -/
structure ASt where
  found : Bool
  val : ℕ
  cs : List Bool

/-- Whether the attempt at the head of `cs` is accepted. -/
def okA (x : ℕ) (cs : List Bool) : Bool :=
  Dyadic.tests x (bitsVal ((cs.tail.take (Dyadic.magnitudeBits x)).take (2 * x))) x
    (cs.drop (1 + Dyadic.magnitudeBits x))

/-- The value modulo `2^K − 1` proposed by the attempt at the head of `cs`. -/
def candN (K x : ℕ) (cs : List Bool) : ℕ :=
  if hd cs = true then
    2 ^ K - 1 - 1 - bitsVal (cs.tail.take (Dyadic.magnitudeBits x)) % (2 ^ K - 1)
  else bitsVal (cs.tail.take (Dyadic.magnitudeBits x)) % (2 ^ K - 1)

/-- One attempt. -/
def stepA (K x : ℕ) (σ : ASt) : ASt :=
  ⟨σ.found || okA x σ.cs, if (okA x σ.cs && !σ.found) = true then candN K x σ.cs else σ.val,
    σ.cs.drop (Dyadic.attemptBits x)⟩

theorem stepA_iter_cs (K x : ℕ) : ∀ (i : ℕ) (σ : ASt),
    ((stepA K x)^[i] σ).cs = σ.cs.drop (i * Dyadic.attemptBits x)
  | 0, σ => by simp
  | i + 1, σ => by
    rw [Function.iterate_succ_apply, stepA_iter_cs K x i, stepA, List.drop_drop]
    congr 1; ring

theorem attemptVal_take (x : ℕ) (cs : List Bool) :
    Dyadic.attemptVal x (cs.take (Dyadic.attemptBits x)) =
      if okA x cs = true then
        some (if hd cs = true then -1 - (bitsVal (cs.tail.take (Dyadic.magnitudeBits x)) : ℤ)
          else (bitsVal (cs.tail.take (Dyadic.magnitudeBits x)) : ℤ))
      else none := by
  have e1 : (cs.take (Dyadic.attemptBits x)).tail.take (Dyadic.magnitudeBits x) =
      cs.tail.take (Dyadic.magnitudeBits x) := by
    rw [← List.drop_one, List.drop_take, List.take_take, List.drop_one, Dyadic.attemptBits]
    congr 1; omega
  have e2 : (cs.take (Dyadic.attemptBits x)).drop (1 + Dyadic.magnitudeBits x) =
      (cs.drop (1 + Dyadic.magnitudeBits x)).take (x * Dyadic.testBits x) := by
    rw [List.drop_take, Dyadic.attemptBits]; congr 1; omega
  have e3 : (cs.take (Dyadic.attemptBits x)).headD false = hd cs := by
    cases cs with
    | nil => simp [hd]
    | cons b cs =>
      have : Dyadic.attemptBits x =
          Dyadic.magnitudeBits x + x * Dyadic.testBits x + 1 := by
        simp only [Dyadic.attemptBits]; omega
      rw [this, List.take_succ_cons]; rfl
  simp only [Dyadic.attemptVal, e1, e2, e3, tests_take, okA]
  split_ifs <;> simp_all

theorem val_neg {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    ((-1 - (n : ℤ) : ℤ) : ZMod (2 ^ K - 1)).val = 2 ^ K - 1 - 1 - n % (2 ^ K - 1) := by
  have h2 : 2 ≤ 2 ^ K := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK
  haveI : NeZero (2 ^ K - 1) := ⟨by omega⟩
  have hr : n % (2 ^ K - 1) < 2 ^ K - 1 := Nat.mod_lt _ (by omega)
  have e : ((-1 - (n : ℤ) : ℤ) : ZMod (2 ^ K - 1)) =
      ((2 ^ K - 1 - 1 - n % (2 ^ K - 1) : ℕ) : ZMod (2 ^ K - 1)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_mod]
    push_cast; ring
  rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem val_pos (K n : ℕ) : (((n : ℤ) : ℤ) : ZMod (2 ^ K - 1)).val = n % (2 ^ K - 1) := by
  rw [Int.cast_natCast, ZMod.val_natCast]

theorem val_neg' {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    (-1 - (n : ZMod (2 ^ K - 1))).val = 2 ^ K - 1 - 1 - n % (2 ^ K - 1) := by
  have := val_neg hK n
  push_cast at this
  exact this

/-- **The attempts**: the value of the first accepted attempt, or of the reader on the coins
left. -/
theorem stepA_iter_val {K : ℕ} (hK : 1 ≤ K) (x : ℕ) : ∀ (i : ℕ) (σ : ASt),
    (σ.found = false → σ.val = 0) →
    ((stepA K x)^[i] σ).val =
      if σ.found = true then σ.val
      else ((Dyadic.readAttempts x i σ.cs : ℤ) : ZMod (2 ^ K - 1)).val
  | 0, σ, h0 => by
    have h2 : 2 ≤ 2 ^ K := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK
    haveI : NeZero (2 ^ K - 1) := ⟨by omega⟩
    cases hf : σ.found
    · simp [Dyadic.readAttempts, h0 hf]
    · simp
  | i + 1, σ, h0 => by
    obtain ⟨fd, v, cs⟩ := σ
    rw [Function.iterate_succ_apply, stepA_iter_val hK x i _ (by
      cases fd <;> by_cases ho : okA x cs = true <;> simp_all [stepA])]
    simp only [stepA, Dyadic.readAttempts, attemptVal_take]
    cases fd
    · by_cases ho : okA x cs = true
      · by_cases hs : hd cs = true
        · simp [ho, hs, candN, val_neg' hK]
        · simp [ho, hs, candN]
      · simp [ho]
    · simp

theorem readAttempts_take (x : ℕ) : ∀ (n : ℕ) (cs : List Bool),
    Dyadic.readAttempts x n (cs.take (n * Dyadic.attemptBits x)) = Dyadic.readAttempts x n cs
  | 0, _ => rfl
  | n + 1, cs => by
    have e : (n + 1) * Dyadic.attemptBits x = Dyadic.attemptBits x + n * Dyadic.attemptBits x := by
      ring
    have e1 : (cs.take ((n + 1) * Dyadic.attemptBits x)).take (Dyadic.attemptBits x) =
        cs.take (Dyadic.attemptBits x) := by
      rw [List.take_take, e]; congr 1; omega
    have e2 : (cs.take ((n + 1) * Dyadic.attemptBits x)).drop (Dyadic.attemptBits x) =
        (cs.drop (Dyadic.attemptBits x)).take (n * Dyadic.attemptBits x) := by
      rw [List.drop_take, e]; congr 1; omega
    simp only [Dyadic.readAttempts, e1, e2, readAttempts_take x n]

/-- The coefficient modulo `2^K − 1` of a tape. -/
def gaussN (K x : ℕ) (cs : List Bool) : ℕ := ((Dyadic.readTape x cs : ℤ) : ZMod (2 ^ K - 1)).val

theorem gaussN_take (K x : ℕ) (cs : List Bool) :
    gaussN K x (cs.take (Dyadic.tapeBits x)) = gaussN K x cs := by
  rw [gaussN, gaussN, Dyadic.readTape, Dyadic.readTape, Dyadic.tapeBits, readAttempts_take]

end SigabaNeo.ComponentMachines.Gaussian
