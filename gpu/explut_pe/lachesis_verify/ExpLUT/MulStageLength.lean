import ExpLUT.MulStage
import ExpLUT.MulStageRank

/-! Exact access counts of a single reduction after conversion. The two schedules have different numbers of local moves and digit reads. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulStage
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


private theorem size {f : Nat → List Access} (i n k : Nat)
    (len : ∀ i, (f i).length = k) : (unroll f i n).length = n*k := by
  induction n generalizing i with
  | zero => simp [unroll]
  | succ n ih =>
    rw [unroll,List.length_append,Nat.succ_mul,len,ih,Nat.add_comm]

private theorem copyLen (x : Nat → Nat) (a n : Nat) :
    (copy x a n).length = n+n := by
  rw [copy,List.length_append,size 0 n 1 (fun _ => rfl),size 0 n 1 (fun _ => rfl),Nat.mul_one]

end MulStage
open MulStage
open Switch (words)

theorem stage_length {p : MulUpdate} (shape : p.L=4 ∨ p.L=7) :
    p.events.length = if p.L=4 then 784 else 2716 := by
  have f : ∀ j, (p.stageF j).length = 65 := by
    intro j; unfold MulUpdate.stageF
    rcases shape with h|h <;> rw [h] <;> rfl
  have a : p.small.length = 140 := by
    rw [MulUpdate.small,List.length_append,MulStage.size 0 64 1 (fun _ => rfl),
      MulStage.size 0 4 19 (fun _ => rfl)]
  have b : p.large.length = 1589 := by
    simp only [MulUpdate.large,List.length_append,MulStage.copyLen,
      MulStage.size (f := Switch.clearAt) 0 224 1 (fun _ => rfl),
      MulStage.size (f := p.point7) 0 7 67 (fun _ => rfl)]
  simp only [MulUpdate.events,List.length_append,MulStage.copyLen,
    MulStage.size (f := Switch.clearAt) 0 (words p.L) 1 (fun _ => rfl),
    MulStage.size (f := p.stageF) 0 p.L 65 f,MulUpdate.point]
  rcases shape with h|h <;> simp [h,a,b,Switch.words]

#print axioms stage_length
end ExpLUT
