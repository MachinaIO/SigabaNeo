import ExpLUT.ProjectReads

/-! The low four towers are populated by strided stores. Only the high, untouched half needs to be zero at entry. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Projection
open MulStage (MulUpdate)
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


open Replay LachesisReplayLink
open MulTail (Runs Stable Holds capacity)

def Filled (p : Column) (m : Bytes) (i j : Nat) :=
  ∀ z < 128, 64 ≤ z ∨ z%16 < i ∨ (z%16=i ∧ z/16 < j) → Holds p.toLane m z (p.work.converted z)

variable {p : Column} {h : Heap} {u : ByteMemory} {m : Bytes} {i j n : Nat}

private theorem storeAll (ok : p.Good) (st : Stable h u m) (hi : i<16) (len : j+n=4)
    (old : Filled p m i j) :
    ∃ t, Runs p.toLane h m (unroll (p.writeAt i) j n) t ∧ Stable h u t ∧ Filled p t (i+1) 0 := by
  induction n generalizing j m with
  | zero =>
    refine ⟨m,Runs.nil _ _ _,st,?_⟩
    intro z hz done
    exact old z hz (by omega)
  | succ n ih =>
    have room : i+16*j < capacity p.L := by rw [ok.shape]; unfold capacity; split <;> omega
    obtain ⟨s,run,next,put⟩ := mul_put (p := p.toLane) st room (p.value i 4 j)
    have data : Filled p s i (j+1) := by
      intro z hz done
      by_cases eq : z=i+16*j
      · change Holds p.toLane s z (if z<16*p.L then p.value (z%16) 4 (z/16) else 0)
        rw [ok.shape,ite_eq_left (by omega),show z%16=i by omega,show z/16=j by omega,eq]
        exact put.1
      · exact put.2 _ _ (by omega) (old z hz (by omega))
    obtain ⟨t,more,last,out⟩ := ih next (by omega) data
    rw [unroll,Column.writeAt,show depot+8*i+128*j=depot+8*(i+16*j) by omega]
    exact ⟨t,run.append more,last,out⟩

private theorem loop (ok : p.Good) (data : Data p u) (st : Stable h u m) (len : i+n=16)
    (old : Filled p m i 0) :
    ∃ t, Runs p.toLane h m (unroll p.iter i n) t ∧ Stable h u t ∧ MulStage.Source p.work t := by
  induction n generalizing i m with
  | zero =>
    have shape : p.work.L=4 := ok.shape
    refine ⟨m,Runs.nil _ _ _,st,?_,fun h => by omega⟩
    rw [shape]
    intro z hz
    change z < 128 at hz
    rw [Nat.zero_add]
    exact old z hz (by omega)
  | succ n ih =>
    have prefixRun := projection_reads ok data st (i := i) (by omega)
    obtain ⟨s,writes,next,filled⟩ := storeAll (i := i) (j := 0) (n := 4) ok st (by omega) rfl old
    obtain ⟨t,more,last,out⟩ := ih next (by omega) filled
    rw [unroll,Column.iter,← List.append_assoc (p.scales i)]
    exact ⟨t,(prefixRun.append writes).append more,last,out⟩

end Projection
open Projection Replay LachesisReplayLink
open MulTail (Runs Stable Holds)

theorem projection_memory {p : Column} {h : Heap} {u : ByteMemory} {m : Bytes}
    (ok : p.Good) (data : Projection.Data p u) (st : Stable h u m)
    (zero : ∀ z, 64 ≤ z → z < 128 → Holds p.toLane m z 0) :
    ∃ t, Runs p.toLane h m p.trace t ∧ Stable h u t ∧ MulStage.Source p.work t := by
  refine Projection.loop (i := 0) (n := 16) ok data st rfl ?_
  intro z hz done
  rw [MulStage.MulUpdate.converted,show p.work.L=4 from ok.shape,ite_eq_right (by omega)]
  exact zero z (by omega) hz

theorem projection_length (p : Column) : p.trace.length = 1232 := by
  have step (i : Nat) : (p.iter i).length = 77 := by rfl
  have each (i n : Nat) : (Switch.unroll p.iter i n).length = n*77 := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [Switch.unroll,List.length_append,step,ih,Nat.succ_mul,Nat.add_comm]
  exact each 0 16

#print axioms projection_memory
#print axioms projection_length
end ExpLUT
