import PE.ExpLUT.Practical.CircuitUniformSnapshots
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

namespace View
variable (V : View p α)

noncomputable def walk (t : ℕ) (x : List Bool) (j : ℕ) :=
  (List.range j).foldl ((scan h V).act (pass h V) x t) (seed h)
theorem walk_step (t : ℕ) (x : List Bool) (j : ℕ) :
    walk h V t x (j+1) = (scan h V).act (pass h V) x t (walk h V t x j) j := by
  rw [walk,List.range_succ,List.foldl_append]; rfl

theorem reg_ne (v : Reg p) : (regCode h).code.enc v ≠ [] := by
  change (v.1 :: _) ≠ []
  simp

theorem call_ok (a : α) (F : ProgramAt p t) (i : Fin t) :
    call h V (a,decide (i.val=0),decide (F.depth=i.val+1),readRow h F i,
      expect (V.pk a) (V.ct a) F i) = some (expect (V.pk a) (V.ct a) F (i.val+1)) := by
  unfold call
  dsimp only
  rw [compute_step]
  by_cases e : i.val < F.depth
  · simp [expect,e]
  · simp only [readRow,dite_eq_right e,decide_true,Bool.or_true,↓reduceIte]

theorem walk_ok (a : α) (F : ProgramAt p t) (j : ℕ) (l : j ≤ t) :
    walk h V t ((V.external t).code.enc (a,F)) j =
      (regCode h).code.enc (expect (V.pk a) (V.ct a) F j) := by
  induction j with
  | zero => rw [expect_zero]; rfl
  | succ j ih =>
    rw [walk_step,ih (by omega),Scan.act,ite_eq_right (reg_ne _ _),frame h V a F ⟨j,l⟩,
      pass,stage_eval,call_ok]
    rfl

theorem run_ok (a : α) (F : ProgramAt p t) :
    (scan h V).filter (pass h V) t ((V.external t).code.enc (a,F)) =
      (regCode h).code.enc (images F (V.pk a) (V.ct a)) := by
  rw [Scan.filter,ite_eq_left (((V.external t).code.length _).trans (size_eq h V _))]
  exact (walk_ok h V a F t le_rfl).trans (congrArg _ (expect_end _ _ _))

theorem submit_ok (T : Stage) (a : α) (F : ProgramAt p t) (w : List Bool) :
    (scan h V).submit (pass h V) T t ((V.external t).code.enc (a,F)) w =
      T.eval ((V.code.pair (regCode h)).code.enc (a,images F (V.pk a) (V.ct a))) w := by
  simp only [Scan.submit,run_ok]
  rw [ite_eq_left (by rfl)]
  have e : cut ((V.external t).code.enc (a,F)) 0 (scan h V).fixed = V.code.code.enc a :=
    (parts h V a F).head
  rw [e]
  rfl

end View
end ExpLUTSaved.Uniform.Depth
