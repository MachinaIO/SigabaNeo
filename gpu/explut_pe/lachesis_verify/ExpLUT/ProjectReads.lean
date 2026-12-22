import ExpLUT.ProjectCode

/-! Packet and compact polynomial reads, including both words of every inverse pair. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Projection
open MulStage (MulUpdate)
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


open Replay LachesisReplayLink
open MulTail (Runs Stable WordAt)

structure Data (p : Column) (u : ByteMemory) : Prop where
  tables : MulStage.Tables p.work u
  aligned : p.poly%8=0
  apart : p.Apart p.poly 1024
  input : ∀ j < 8, ∀ i < 16, WordAt u (p.poly+8*i+128*j) (p.raw j i)
  qs : ∀ j < 8, WordAt u (p.ring+8*j) (p.modulus j)
  scalars : ∀ j < 8, WordAt u (p.factors+16*j) (p.scaleBy j) ∧
    WordAt u (p.factors+16*j+8) (p.weightPre j)
  inv : ∀ n < 4, ∀ j < 7-n, WordAt u (p.ring+off n j) (p.inv (7-n) j) ∧
    WordAt u (p.ring+off n j+8) (p.inv (7-n) j*B/p.modulus j)

variable {p : Column} {h : Heap} {u : ByteMemory} {m : Bytes} {i j n : Nat}

private theorem each {f : Nat → List Access} (i n : Nat)
    (all : ∀ j, i ≤ j → j < i+n → Runs p.toLane h m (f j) m) :
    Runs p.toLane h m (unroll f i n) m := by
  induction n generalizing i with
  | zero => exact Runs.nil _ _ _
  | succ n ih =>
    exact (all i le_rfl (by omega)).append (ih (i+1) (fun j lo hi => all j (by omega) (by omega)))

private theorem pre {x q : Nat} (hx : x<q) : x*B/q < B :=
  (Nat.div_lt_iff_lt_mul (by omega : 0<q)).mpr (by
    rw [Nat.mul_comm B]; exact Nat.mul_lt_mul_of_pos_right hx (by decide))

private theorem ring (ok : p.Good) (data : Data p u) (st : Stable h u m)
    {a v : Nat} (align : p.ring%8=0 → a%8=0) (lo : p.ring ≤ a) (hi : a+8 ≤ p.ring+7008)
    (bound : v < B) (atWord : WordAt u a v) : Runs p.toLane h m [load a v] m := by
  have range : p.Apart p.ring 7008 := by
    have r := data.tables.range
    change p.Apart p.ring (MulStage.residue p.L+8*p.L) at r
    rw [ok.shape] at r
    exact r
  exact MulTail.table_read ok.ready st (align data.tables.ring.ring) range lo hi bound atWord

private theorem scaleRead (ok : p.Good) (data : Data p u) (st : Stable h u m)
    (hi : i<16) : Runs p.toLane h m (p.scales i) m := by
  have input (j : Nat) (hj : j<8) : Runs p.toLane h m [p.scalar i j] m :=
    MulTail.table_read ok.ready st (by have := data.aligned; omega) data.apart
      (by omega) (by omega) ((ok.x j hj i hi).trans ((ok.q j hj).2.trans (by decide))) (data.input j hj i hi)
  refine (input 0 (by decide)).append (each (f := p.readAt i) 1 7 ?_)
  intro j _ hj
  obtain ⟨x,w⟩ := data.scalars j hj
  have small := (ok.q j hj).2.trans (show 2^31<B by decide)
  have a := ring ok data st (by unfold Column.factors; omega) (by unfold Column.factors; omega)
    (by unfold Column.factors; omega) ((ok.wt j hj).trans small) x
  have b := ring ok data st (by omega) (by omega) (by omega) small (data.qs j hj)
  have c := ring ok data st (by unfold Column.factors; omega) (by unfold Column.factors; omega)
    (by unfold Column.factors; omega) (pre (ok.wt j hj)) w
  exact a.append (b.append (c.append (input j hj)))

private theorem pair (ok : p.Good) (data : Data p u) (st : Stable h u m)
    (hn : n<4) (hj : j<7-n) : Runs p.toLane h m (p.inverses n j) m := by
  have wx := ok.div (7-n) (by omega) j hj
  obtain ⟨x,w⟩ := data.inv n hn j hj
  have a := ring ok data st (by unfold off; omega) (by omega) (by unfold off; omega)
    (wx.trans ((ok.q j (by omega)).2.trans (by decide))) x
  have b := ring ok data st (by unfold off; omega) (by omega) (by unfold off; omega) (pre wx) w
  exact a.append b

end Projection
open Projection Replay LachesisReplayLink
open MulTail (Runs Stable WordAt)

theorem projection_reads {p : Column} {h : Heap} {u : ByteMemory} {m : Bytes} {i : Nat}
    (ok : p.Good) (data : Projection.Data p u) (st : Stable h u m) (hi : i<16) :
    Runs p.toLane h m (p.scales i ++ Switch.unroll p.pass 0 4) m := by
  refine (Projection.scaleRead ok data st hi).append (Projection.each 0 4 ?_)
  intro n _ hn
  refine (Projection.pair (j := 0) ok data st hn (by omega)).append
    (Projection.each (f := p.inverses n) 1 (6-n) ?_)
  intro j _ hj
  exact Projection.pair ok data st hn (by omega)

#print axioms projection_reads
end ExpLUT
