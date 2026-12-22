import PE.ExpLUT.Practical.CircuitUniformWindow
/-! The last-layer bit is computed against the actual big-endian
depth field. Its constant is generated from the loop index. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

def test (a z : ℕ) (b : Bool) : Bin :=
  ⟨z,a,Recipe.table fun x y => x && (y == b),z⟩

def tests (a z : ℕ) (w : List Bool) :=
  w.zipIdx a |>.map fun t => test t.2 z t.1

def equal (a z : ℕ) (w : List Bool) := Param.constant z true :: tests a z w

theorem tests_keep (s : Mem) (a : ℕ) (w : List Bool) (e : i ≠ z) :
    exec (tests a z w) s i = s i := by
  apply exec_keep
  intro y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact e.symm

theorem equal_keep (s : Mem) (a : ℕ) (w : List Bool) (e : i ≠ z) :
    exec (equal a z w) s i = s i := by
  rw [equal,exec_cons,tests_keep _ _ _ e,Param.set,Function.update_of_ne e]

theorem tests_run (s : Mem) (w : List Bool) (h : a+w.length ≤ z) :
    exec (tests a z w) s z = (s z && decide (slice s a w.length = w)) := by
  induction w generalizing a s with
  | nil => simp [tests,slice]
  | cons b w ih =>
    simp only [List.length_cons] at h ⊢
    rw [tests,List.zipIdx_cons,List.map_cons,exec_cons,←tests,ih _ (by omega)]
    have e : slice (Bin.run s (test a z b)) (a+1) w.length = slice s (a+1) w.length :=
      slice_eq _ _ (fun i _ hi => Function.update_of_ne (show i ≠ z by omega) _ _)
    rw [e]
    apply Bool.eq_iff_iff.mpr
    simp [slice_cons,Bin.run,test,and_assoc]

theorem equal_run (s : Mem) (w : List Bool) (h : a+w.length ≤ z) :
    exec (equal a z w) s z = decide (slice s a w.length = w) := by
  rw [equal,exec_cons,tests_run _ _ h,Param.set,Function.update_self]
  rw [slice_eq _ s (fun i _ hi => Function.update_of_ne (show i ≠ z by omega) _ _)]
  simp

end ExpLUTSaved.Uniform.Depth
