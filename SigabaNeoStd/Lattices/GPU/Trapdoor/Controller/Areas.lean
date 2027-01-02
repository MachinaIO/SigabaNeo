import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Keep

/-! # Key, proposal and scratch intervals of a runtime shape -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


namespace Area

def roots (_s : Shape) (m : Role) : Span := ⟨m.keySlot,0⟩
def row (s : Shape) (m : Role) (i : ℕ) : Span := ⟨m.keySlot,s.row+8*i*s.n⟩
def tail (s : Shape) (i : ℕ) := add (row s .key i) (8*s.m*s.count*s.n)
def secret (s : Shape) (m : Role) (z : ℕ) : Span := ⟨m.keySlot,s.secret z⟩
def gram (s : Shape) (m : Role) (z : ℕ) : Span := ⟨m.keySlot,s.gram z⟩
def temp : Span := ⟨3,0⟩

def ap (s : Shape) (i : ℕ) : Span := ⟨3,s.ap+8*i*s.n⟩
def left (s : Shape) (z : ℕ) : Span := ⟨3,s.drawBytes+s.left z⟩
def right (s : Shape) (z : ℕ) : Span := ⟨3,s.drawBytes+s.right z⟩
def bottom (s : Shape) (z : ℕ) := add (left s z) (4*s.components*s.m*s.n)
def keyFlag (s : Shape) : Span := ⟨6,s.keyStatus⟩
def drawFlag (s : Shape) : Span := ⟨3,s.drawStatus⟩
def outFlag (s : Shape) : Span := ⟨6,s.outStatus⟩

variable {m : Role} {s : Shape} {u : Buffers} {i j w n k z : ℕ} {a : Span}

theorem row_eq (s : Shape) :
    s.row = 8*(2*(s.count+2)*(2*s.n+2)) := by unfold Shape.row Shape.rootsSize; ring

theorem secret_eq (s : Shape) (z : ℕ) :
    s.secret z = s.secret 0 + 4*s.n*(s.width*s.m)*z := by
  unfold Shape.secret Shape.cells; ring

theorem gram_eq (s : Shape) (z : ℕ) :
    s.gram z = s.secret 0 + 4*s.n*(s.width*s.m)*2 + 4*s.n*(s.width*s.width)*z := by
  unfold Shape.secret Shape.gram Shape.cells; ring

theorem gram_zero (s : Shape) : s.gram 0 = s.secret 2 := by
  unfold Shape.secret Shape.gram; ring

theorem bound_eq (s : Shape) : s.bound = s.gram 2 := by
  unfold Shape.bound Shape.gram Shape.dim; ring

theorem secret_le (s : Shape) : s.row ≤ s.secret 0 := by unfold Shape.secret; omega

theorem secret_end (s : Shape) {z : ℕ} (hz : z < 2) :
    s.secret z+4*s.n*(s.width*s.m) ≤ s.gram 0 := by
  rw [gram_zero,secret_eq,secret_eq s 2,Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hz) _

theorem gram_le (s : Shape) : s.gram 0 ≤ s.bound := by
  rw [bound_eq,gram_eq,gram_eq s 2]; omega

theorem gram_end (s : Shape) {z : ℕ} (hz : z < 2) :
    s.gram z+4*s.n*(s.width*s.width) ≤ s.bound := by
  rw [bound_eq,gram_eq,gram_eq s 2]
  rw [Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hz) _

theorem key_align (s : Shape) (z : ℕ) : s.secret z%4 = 0 ∧ s.gram z%4 = 0 := by
  rw [Shape.secret,Shape.gram,row_eq]
  simp only [Nat.mul_assoc]
  omega

theorem pub_bound (s : Shape) (hi : i < s.count) (hn : 0 < n) :
    8*i*s.n+extent 8 s.n s.count n ≤ 8*n*s.count*s.n := by
  have lt := Nat.mul_le_mul_right (8*s.n) hi
  rw [Nat.succ_mul] at lt
  have e : 8*n*s.count*s.n = 8*s.n*s.count*(n-1)+s.count*(8*s.n) := by
    have e := congrArg (fun k => 8*k*s.count*s.n) (Nat.sub_add_cancel hn)
    dsimp at e
    rw [← e]; ring
  rw [e,extent,show 8*i*s.n = i*(8*s.n) by ring]
  omega

theorem row_before (s : Shape) (hi : i < s.count) (hn : 0 < n) :
    (row s m i).start+extent 8 s.n s.count n ≤ s.row+8*n*s.count*s.n :=
  (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (pub_bound s hi hn) _)

theorem row_end (s : Shape) (hi : i < s.count) (hn : 0 < n) (le : n ≤ s.dim) :
    (row s m i).start+extent 8 s.n s.count n ≤ s.secret 0 := by
  apply (row_before s hi hn).trans
  have e : s.secret 0 = s.row+8*s.dim*s.count*s.n := by
    unfold Shape.secret Shape.coords; ring
  rw [e]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ le))) _

theorem tail_end (h : s.Valid) (hi : i < s.count) :
    (tail s i).start+extent 8 s.n s.count s.width ≤ s.secret 0 := by
  have a := pub_bound s hi h.width_pos
  have e : s.secret 0 = s.row+8*s.m*s.count*s.n+8*s.width*s.count*s.n := by
    unfold Shape.secret Shape.coords Shape.dim; ring
  rw [e]
  simp only [tail,add,row]
  omega

theorem draw_align (s : Shape) : s.drawBytes%16 = 0 := by
  unfold Shape.drawBytes Shape.drawStatus Shape.v
  omega

theorem ap_end (s : Shape) (hi : i < s.count) :
    (ap s i).start + 8*s.n ≤ s.v := by
  have le := Nat.mul_le_mul_right (8*s.n) hi
  rw [Nat.succ_mul,show i*(8*s.n) = 8*i*s.n by ring,
    show s.count*(8*s.n) = 8*(s.count*s.n) by ring] at le
  simp only [ap,Shape.ap,Shape.v]
  omega

theorem v_le (s : Shape) : s.v ≤ s.drawBytes := by
  unfold Shape.drawBytes Shape.drawStatus; omega

theorem work (s : Shape) : 16*s.stride*s.n ≤ s.workBytes := by
  unfold Shape.workBytes Shape.comparison Shape.partialSum
  rw [Nat.mul_assoc]
  omega

theorem work_end (s : Shape) (hz : z < 4) :
    s.left z + 4*s.n*s.stride ≤ s.workBytes := by
  have h := Nat.mul_le_mul_right (4*s.n*s.stride) hz
  rw [Nat.succ_mul] at h
  rw [Shape.left,show 4*z*s.stride*s.n = z*(4*s.n*s.stride) by ring]
  exact h.trans (by rw [show 4*(4*s.n*s.stride) = 16*s.stride*s.n by ring]; exact work s)

theorem work_start (s : Shape) (z : ℕ) : s.left z = z*(4*s.n*s.stride) := by
  unfold Shape.left; ring

theorem work_align (s : Shape) (z : ℕ) : (s.drawBytes+s.left z)%4 = 0 := by
  have := draw_align s
  rw [Shape.left,Nat.mul_assoc,Nat.mul_assoc]
  omega

theorem left_right (s : Shape) (hz : z < 2) (t : ℕ) :
    (left s z).start+4*s.n*s.stride ≤ (right s t).start := by
  simp only [left,right,Shape.right,work_start]
  have h := Nat.mul_le_mul_right (4*s.n*s.stride) (show z+1 ≤ 2+t by omega)
  rw [Nat.succ_mul] at h
  omega

end Area

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
