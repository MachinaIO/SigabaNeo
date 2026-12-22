import ExpLUT.SeedCode
import ExpLUT.ProjectReads

/-! The 128 clears feed 64 accumulator reads under the same sparse byte policy. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Projection
open MulStage (MulUpdate)
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


open Replay LachesisReplayLink
open MulTail (Runs Stable Holds)
variable {p : Column} {h : Heap} {u : ByteMemory} {m : Bytes} {i n : Nat}

private theorem clearAll (ok : p.Good) (st : Stable h u m) (len : i+n=128)
    (old : ∀ z < i, Holds p.toLane m (128+z) 0) :
    ∃ t, Runs p.toLane h m (unroll clearWord i n) t ∧ Stable h u t ∧
      ∀ z < 128, Holds p.toLane t (128+z) 0 := by
  induction n generalizing m i with
  | zero => rw [Nat.add_zero] at len; subst i; exact ⟨m,Runs.nil _ _ _,st,old⟩
  | succ n ih =>
    have room : 128+i < MulTail.capacity p.L := by rw [ok.shape]; change 128+i<384; omega
    obtain ⟨s,run,mid,put⟩ := mul_clear (p := p.toLane) st room
    have next (z : Nat) (hz : z < i+1) : Holds p.toLane s (128+z) 0 := by
      by_cases eq : z=i
      · subst z; exact put.1
      exact put.2 _ _ (by omega) (old z (by omega))
    obtain ⟨t,more,out,all⟩ := ih mid (by omega) next
    rw [unroll,clearWord,show depot+1024+8*i=depot+8*(128+i) by omega]
    exact ⟨t,run.append more,out,all⟩

private theorem getAll (ok : p.Good) (h : Heap) (len : i+n=64)
    (old : ∀ z < 128, Holds p.toLane m (128+z) 0) :
    Runs p.toLane h m (unroll getWord i n) m := by
  induction n generalizing i with
  | zero => exact Runs.nil _ _ _
  | succ n ih =>
    have room : 128+i < MulTail.capacity p.L := by rw [ok.shape]; change 128+i<384; omega
    rw [unroll,getWord,show depot+1024+8*i=depot+8*(128+i) by omega]
    exact (mul_private_read h room (by decide) (old i (by omega))).append (ih (by omega))

end Projection
open Projection Replay LachesisReplayLink
open MulTail (Runs Stable)

theorem seed_memory {p : Column} {h : Heap} {u : ByteMemory} {m : Bytes}
    (ok : p.Good) (data : Projection.Data p u) (st : Stable h u m) :
    ∃ t, Runs p.toLane h m p.seed t ∧ Stable h u t := by
  obtain ⟨s,run,mid,all⟩ := Projection.clearAll (i := 0) (n := 128) ok st rfl (by intro z hz; omega)
  have input := data.tables.ring
  have small : p.q 0 < B := (ok.q 0 (by decide)).2.trans (by decide)
  have x := input.modulus 0 (by change 0<p.L; rw [ok.shape]; decide)
  simp only [Nat.mul_zero,Nat.add_zero] at x
  have read := MulTail.table_read ok.ready mid input.ring input.ringApart le_rfl
    (by rw [show p.work.L=4 from ok.shape]; omega) small x
  exact ⟨s,run.append ((Projection.getAll (i := 0) (n := 64) ok h rfl all).append read),mid⟩

#print axioms seed_memory
end ExpLUT
