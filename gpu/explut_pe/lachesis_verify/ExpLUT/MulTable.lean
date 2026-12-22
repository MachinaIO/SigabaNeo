import ExpLUT.MulWork

/-! Read-only global footprint of the pointwise loop. The digit polynomial comes from the scratch prefix, disjoint from all partial outputs. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulStage
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


open Replay LachesisReplayLink
open MulTail (Runs Stable Resident WordAt)
open Point (layout4 layout7 firstAccess followAccess)

def residue (L : Nat) := if L = 4 then 6976 else 15568
def recip (L : Nat) := if L = 4 then 6912 else 15456

structure Tables (p : MulUpdate) (u : ByteMemory) : Prop where
  ring : Resident p.toLane u
  range : p.Apart p.ring (residue p.L+8*p.L)
  reciprocal : ∀ j < p.L, WordAt u (p.ring+8*j+recip p.L) (B/p.q j)
  rem : ∀ j < p.L, WordAt u (p.ring+8*j+residue p.L) (B%p.q j)
  aligned : p.dst%8=0
  right : ∀ j < p.L, ∀ i < 16, WordAt u (p.digits+128*j+8*i) (p.ys j i)

def spec (L j : Nat) := if L=4 then layout4 j else layout7
def MulUpdate.dataAt (p : MulUpdate) (j : Nat) := if p.L=4 then p.data4 else p.data7 j

variable {p : MulUpdate} {h : Heap} {u : ByteMemory} {m : Bytes} {j i : Nat}

private theorem right (ok : p.Good) (data : Tables p u) (st : Stable h u m)
    (hj : j < p.L) (hi : i<16) :
    Runs p.toLane h m [.read (.sp .global) 8 (p.digits+128*j+8*i) (p.ys j i)] m := by
  have align := data.aligned
  have apart : p.Apart p.digits (bytes p.L) := by
    left
    have hk := ok.k
    unfold MulUpdate.digits MulTail.Lane.digit MulTail.Lane.dst
    rcases ok.ready.shape with hl|hl <;> rw [hl] at hk ⊢ <;> simp [bytes,MulTail.span] <;> omega
  refine MulTail.table_read ok.ready st ?_ apart (by omega) (by unfold bytes; omega)
    ((ok.y j hj i hi).trans ((ok.q j hj).2.trans (by decide))) (data.right j hj i hi)
  unfold MulTail.Lane.dst at align
  unfold MulUpdate.digits
  rcases ok.ready.shape with hl|hl <;> rw [hl] at align ⊢ <;> simp [bytes,MulTail.span] at align ⊢ <;> omega

private theorem addressY (ok : p.Good) (hj : j < p.L) (hi : i<16) :
    Point.read (p.dataAt j).digits ((spec p.L j).yoff+8*i) ((p.line j).y i) =
      Access.read (.sp .global) 8 (p.digits+128*j+8*i) (p.ys j i) := by
  have room := stage_digits ok
  unfold B at room
  unfold Point.read
  congr 1
  rcases ok.ready.shape with hl|hl <;>
    simp [MulUpdate.dataAt,spec,layout4,layout7,MulUpdate.data4,MulUpdate.data7,hl,address,ofInt,bytes] at room ⊢ <;> omega

end MulStage
open MulStage Replay LachesisReplayLink
open MulTail (Runs Stable)
open Point (layout4 layout7 firstAccess followAccess)

theorem stage_rhs {p : MulUpdate} {h : Heap} {u : ByteMemory} {m : Bytes} {j i : Nat}
    (ok : p.Good) (data : Tables p u) (st : Stable h u m) (hj : j < p.L) (hi : i<16) :
    Runs p.toLane h m (followAccess (MulStage.spec p.L j) (p.dataAt j) (p.line j) i) m := by
  rw [followAccess,MulStage.addressY ok hj hi]
  exact MulStage.right ok data st hj hi

theorem stage_table {p : MulUpdate} {h : Heap} {u : ByteMemory} {m : Bytes} {j : Nat}
    (ok : p.Good) (data : Tables p u) (st : Stable h u m) (hj : j < p.L) :
    Runs p.toLane h m (firstAccess (MulStage.spec p.L j) (p.dataAt j) (p.line j)) m := by
  have shape := ok.ready.shape
  have align := data.ring.ring
  have room := ok.ready.table
  unfold B at room
  have r := stage_line ok hj
  have rb : residue p.L ≤ 15568 ∧ residue p.L%8=0 ∧ recip p.L ≤ residue p.L ∧ recip p.L%8=0 :=
    by rcases shape with hl|hl <;> rw [hl] <;> decide
  have y := MulStage.right ok data st hj (i := 0) (by decide)
  have mod := MulTail.table_read ok.ready st (by omega) data.range (by omega) (by omega)
    (r.small.trans (by decide : 2^31<B)) (data.ring.modulus j hj)
  have rem := MulTail.table_read ok.ready st (by omega) data.range (by omega) (by omega)
    (r.low.trans (r.small.trans (by decide : 2^31<B))) (data.rem j hj)
  have div := MulTail.table_read ok.ready st (by omega) data.range (by omega) (by omega)
    r.carry (data.reciprocal j hj)
  have a := MulStage.addressY ok hj (i := 0) (by decide)
  rw [Nat.mul_zero,Nat.add_zero] at a
  have ea : address (p.dataAt j).ring (MulStage.spec p.L j).roff = p.ring+8*j+residue p.L ∧
      address (p.dataAt j).ring (MulStage.spec p.L j).voff = p.ring+8*j+recip p.L ∧
      address (p.dataAt j).ring (MulStage.spec p.L j).qoff = p.ring+8*j := by
    rcases shape with hl|hl <;>
      simp [MulUpdate.dataAt,MulStage.spec,layout4,layout7,MulUpdate.data4,MulUpdate.data7,
        residue,recip,hl,address,ofInt] <;> omega
  rw [firstAccess,a]
  simp only [Point.read,ea.1,ea.2.1,ea.2.2]
  exact y.append (rem.append (div.append mod))

#print axioms stage_rhs
#print axioms stage_table
end ExpLUT
