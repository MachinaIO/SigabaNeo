import ExpLUT.FlowFactorLane

/-! All 32 physical lanes finish and publish on the same heap, in any chosen serial order. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 16000

open LachesisReplayLink

variable {s : FactorJob} {i a k n w w' : Nat} {m : Bytes}

theorem factor_serial (L : s.Layout) (ok : s.Memory m) (cert : s.cert)
    (hb : 2400000011 ≤ s.fuel) (is : List Nat) (bound : ∀ t ∈ is, t < 32) :
    ∃ u, Checked.serial s.batch s.heap s.accept is m = some u := by
  induction is generalizing m with
  | nil => exact ⟨_,rfl⟩
  | cons i is ih =>
    have hi := bound i List.mem_cons_self
    obtain ⟨r,drive,next⟩ := factor_lane L ok cert hi hb
    obtain ⟨u,pass⟩ := ih next (fun j hj => bound j (List.mem_cons_of_mem i hj))
    refine ⟨u,?_⟩
    rw [Checked.serial,ite_eq_left (show i < s.batch.grid*s.batch.dim from hi)]
    unfold FactorJob.env FactorJob.init at drive
    change Checked.drive _ _ _ _ s.batch.fuel _ _ = _ at drive
    simp only [drive]
    exact pass

theorem factor_grid (L : s.Layout) (ok : s.Memory m) (cert : s.cert)
    (hb : 2400000011 ≤ s.fuel) :
    ∃ u, Checked.grid s.batch s.heap s.out 16 m = some u :=
  factor_serial L ok cert hb (List.range 32) fun _ ht => List.mem_range.mp ht

theorem factor_accepted (L : s.Layout) (heaps : heapOK s.heap) :
    s.batch.accepted s.heap = true := by
  simp only [Batch.accepted,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,?_⟩,heaps⟩,rfl⟩,?_⟩,rfl⟩
  · change (decide (s.base < 256^8) && (decide (16 < 256^4) && true)) = true
    have := L.room
    simp; omega
  · change ((PTX.checkLaunchDirectives [] {grid := (1,1,1),block := (32,1,1),cluster := some (1,1,1)}).toOption == some (1,1,1)) = true
    simp [PTX.checkLaunchDirectives,PTX.vol]
    rfl

theorem output_limit {u : Bool} {base : Nat} {arr : PEArray}
    (mem : arr ∈ factorOut u base) : arr.limit ≤ base+fstatus u+16 := by
  simp only [factorOut,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;>
    simp only [PEArray.limit,denseArray,Nat.add_assoc] <;>
    apply Nat.add_le_add_left <;> cases u <;> decide

theorem factor_room {u : Bool} {p : Dense.Layout} {st : Stage} {steps : Nat}
    (endBound : p.sample+fstatus u+16 ≤ 2^64) :
    Dense.Room p (factorShape u steps) st .factor 16 := by
  constructor
  swap
  · intro bad; contradiction
  rw [factor_targets]
  intro x member
  exact Nat.le_trans (output_limit member) endBound

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_serial
#print axioms Flow.factor_grid
#print axioms Flow.factor_accepted
#print axioms Flow.output_limit
#print axioms Flow.factor_room
end ExpLUT
