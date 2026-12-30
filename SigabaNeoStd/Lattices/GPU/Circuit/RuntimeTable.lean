import SigabaNeoStd.Lattices.GPU.Circuit.Vector
import SigabaNeoStd.Circuit.Unsigned.Division
import SigabaNeoStd.Circuit.Unsigned.Bind

namespace SigabaNeo.Lattices.GPU.RuntimeTable
open Fixed Hardware PtxSym PtxSym.Block
open Fixed.Unsigned (Word U64 Context)

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {C : Context}

/-!
The table format puts a modulus at the start of each table. Only the
words used as divisors must be positive. To define a total function on
all Fixed port bit strings the zero code denotes one at those offsets.
`raw` proves that the GPU receives the original words at every valid
input. This convention is outside the PTX entry.
-/

def Valid (stride count : ℕ) (t : Words) := ∀ j < count, 0 < (t (stride*j)).toNat

def divisor (q : UInt64) : UInt64 := if q = 0 then 1 else q

def field (stride count i : ℕ) : Bool := decide (i % stride = 0 ∧ i / stride < count)

def decode (stride count : ℕ) (t : Words) : Words :=
  fun i => if field stride count i then divisor (t i) else t i

def gate (q : U64 C) := Word.choose (q.eq (.lit 0)) (.lit 1) q

def wire (stride count : ℕ) (t : Wires C) : Wires C :=
  fun i => if field stride count i then gate (t i) else t i

variable {stride count j : ℕ} {t : Words}

theorem decoded (hs : 0 < stride) (hj : j < count) :
    decode stride count t (stride*j) = divisor (t (stride*j)) := by
  simp [decode,field,Nat.mul_div_cancel_left _ hs,hj]

theorem divisor_pos (q : UInt64) : 0 < (divisor q).toNat := by
  unfold divisor
  split
  · decide
  · rename_i hn
    exact Nat.pos_of_ne_zero fun h => hn (UInt64.toNat_inj.mp h)

theorem valid (hs : 0 < stride) (count : ℕ) (t : Words) :
    Valid stride count (decode stride count t) := by
  intro j hj
  rw [decoded hs hj]
  exact divisor_pos _

theorem raw (ht : Valid stride count t) : decode stride count t = t := by
  funext i
  unfold decode
  split
  · rename_i ok
    have h : i % stride = 0 ∧ i / stride < count := of_decide_eq_true ok
    have hi : stride * (i / stride) = i := by
      simpa only [h.1,Nat.add_zero] using Nat.div_add_mod i stride
    have hp := ht _ h.2
    rw [hi] at hp
    exact ite_eq_right (show t i ≠ 0 from fun he => by rw [he] at hp; exact (by decide : ¬0 < (0:UInt64).toNat) hp)
  · rfl

theorem eval (s n : ℕ) (w : Wires C) (r : C.Input) (i : ℕ) :
    (wire s n w i).value r = decode s n (fun k => (w k).value r) i := by
  simp only [wire,decode,gate,divisor]
  split
  · simp only [Word.value_choose,Word.value_eq,Word.value_lit,decide_eq_true_eq]
  · rfl

theorem half (q : U64 C) (r : C.Input) :
    (q.shr 1).value r = shrw 64 (q.value r) 1 := by
  rw [Word.value_shr,shrw,Nat.mod_eq_of_lt (q.value r).toNat_lt]
  rfl

end SigabaNeo.Lattices.GPU.RuntimeTable
