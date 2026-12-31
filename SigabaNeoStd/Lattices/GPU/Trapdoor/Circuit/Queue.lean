import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Tiles
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Bind

/-!
# Fixed-capacity queues of words

The logical length can vary while the gate count stays fixed. Unused
blocks are zero, including every block beyond the physical register.
A shift by a whole number of blocks advances the read cursor.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open SigabaNeo.Fixed.Unsigned (blockAt)

variable {C : Context} {r : C.Input} {m n k t j : ℕ}

def atBlock (a : Word C n) (m i : ℕ) : Word C m := a.slice (m*i) m

theorem atBlock_eq (a : Word C n) (m i : ℕ) (r : C.Input) :
    (atBlock a m i).bits r = blockAt m (a.bits r) i :=
  Word.bits_slice _ _ _ _

def advance (a : Word C n) (m j : ℕ) : Word C n := a.slice (m*j) n

theorem extract_shift (a : BitVec n) (i j m : ℕ) :
    (a.extractLsb' i n).extractLsb' j m = a.extractLsb' (i+j) m := by
  apply BitVec.eq_of_getLsbD_eq
  intro l hl
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_extractLsb', Nat.add_assoc]
  by_cases h : j+l < n
  · simp [h]
  · rw [BitVec.getLsbD_of_ge a _ (by omega)]
    simp

theorem advance_eq (a : Word C n) (m j i : ℕ) (r : C.Input) :
    blockAt m ((advance a m j).bits r) i = blockAt m (a.bits r) (j+i) := by
  rw [advance, Word.bits_slice, blockAt, extract_shift, blockAt, Nat.mul_add]

theorem past (a : BitVec n) {i : ℕ} (hi : n ≤ i) (m : ℕ) :
    a.extractLsb' i m = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro l _
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_of_ge _ _ (by omega)]
  simp

def Queue (r : C.Input) (a : Word C n) (v : Fin k → BitVec m) : Prop :=
  ∀ i, blockAt m (a.bits r) i = if h : i < k then v ⟨i,h⟩ else 0

variable {a : Word C n} {v : Fin k → BitVec m}

theorem Queue.of_eq {a : Word C (m*k)} (ha : a.bits r = arrayBits k v) : Queue r a v := by
  intro i
  rw [ha]
  split
  · next h => exact arrayBits_at v ⟨i,h⟩
  · next h => exact past _ (Nat.mul_le_mul_left m (not_lt.mp h)) _

theorem Queue.transport {D : Context} {s : D.Input} {b : Word D n}
    (h : Queue r a v) (hb : b.bits s = a.bits r) : Queue s b v := by
  intro i
  rw [hb, h i]

theorem Queue.get (h : Queue r a v) (i : Fin k) :
    (atBlock a m i.val).bits r = v i := by
  rw [atBlock_eq, h, dite_eq_left i.isLt]

theorem Queue.empty {v : Fin 0 → BitVec m} (h : Queue r a v) (i : ℕ) :
    (atBlock a m i).bits r = 0 := by
  rw [atBlock_eq, h i, dite_eq_right (by omega)]

theorem Queue.drop (h : Queue r a v) (hj : j ≤ k) :
    Queue r (advance a m j) (fun i : Fin (k-j) ↦ v ⟨j+i.val, by omega⟩) := by
  intro i
  rw [advance_eq, h]
  split <;> split <;> first | rfl | omega

theorem Queue.tail {v : Fin (k+1) → BitVec m} (h : Queue r a v) :
    Queue r (advance a m 1) (Fin.tail v) := by
  intro i
  rw [advance_eq, h, Nat.one_add]
  split <;> split <;> first | rfl | omega

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
