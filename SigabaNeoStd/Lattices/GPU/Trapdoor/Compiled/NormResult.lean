import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormArguments
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GramAddress
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RowEnergy
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PairStores
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AtomicSum
import SigabaNeoStd.GPU.PTX.Block.Atomic

/-! # Saturation and the two acceptance tests on the block sum -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Recovery

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000


def saturate (z : ℤ) := if Lachesis.toInt 64 (hi z) < 1 then lo z else 2^64-1

def permitted (s : Shape) (x : ℕ) := decide (x < 2^(s.gap-1) ∧ x < 108716359795)

def flag (s : Shape) (x : ℕ) := if permitted s x then 0 else 3

def threshold (s : Shape) :=
  (1 <<< Nat.min (((s.gap+4294967295)%2^32)%2^32) 64)%2^64

theorem clip (z : ℤ) :
    (if bit (Cmp.lt.on 64 true (hi z) 1) = 0 then 18446744073709551615 else lo z) =
      saturate z := by
  have e : Lachesis.toInt 64 1 = 1 := by decide
  simp only [saturate,bit,Cmp.on,ite_true,Cmp.test,e,decide_eq_true_eq]
  split <;> rfl

theorem saturate_lt (z : ℤ) : saturate z < 2^64 := by
  unfold saturate
  split
  · exact lo_lt _
  · decide

theorem flag_lt (s : Shape) (x : ℕ) : flag s x < 2^32 := by
  unfold flag
  split <;> decide

variable {s : Shape} {x : ℕ}

theorem threshold_eq (h : s.Valid) : threshold s = 2^(s.gap-1) ∧ 2^(s.gap-1) < 2^64 := by
  have log : s.logG ≤ 35 := by
    have le : min s.base s.largest ≤ 2^32 := (min_le_left _ _).trans h.base.2.le
    exact Nat.add_le_add_right (Nat.clog_le_of_le_pow le) 3
  have lo : 1 ≤ s.gap := by unfold Shape.gap Shape.gapCap; omega
  have hi := h.gap_le.1
  have lt : (2:ℕ)^(s.gap-1) < 2^64 := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [threshold,Nat.shiftLeft_eq,show Nat.min (((s.gap+4294967295)%2^32)%2^32) 64 =
    s.gap-1 by change min (((s.gap+4294967295)%2^32)%2^32) 64 = _; omega,
    Nat.one_mul,Nat.mod_eq_of_lt lt]
  exact ⟨rfl,lt⟩

private theorem both (a b : Bool) :
    taken ((bit b &&& bit a)%2^1) = (a && b) := by cases a <;> cases b <;> rfl

theorem within (h : s.Valid) (hx : x < 2^64) :
    taken ((bit (Cmp.lt.on 64 false x 108716359795) &&&
      bit (Cmp.lt.on 64 false x (threshold s)))%2^1) = permitted s x := by
  obtain ⟨e,lt⟩ := threshold_eq h
  rw [both,e,WideOp.less64 hx lt,WideOp.less64 hx (by decide),permitted]
  apply Bool.eq_iff_iff.mpr
  simp

def limit (s : Shape) := Word.target 6 s.bound 8 (.inr rfl)

def status (s : Shape) := Word.target 6 s.keyStatus 4 (.inl rfl)

def targets (s : Shape) := Maximum.pair (limit s) (status s)

theorem disjoint (s : Shape) (l : Loc) (a : (limit s).owns l) : ¬(status s).owns l := by
  rw [limit,Word.target_owns] at a
  rw [status,Word.target_owns,Shape.keyStatus]
  obtain ⟨i,hi,rfl⟩ := a
  rintro ⟨j,_,e⟩
  injection e with _ eq
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
