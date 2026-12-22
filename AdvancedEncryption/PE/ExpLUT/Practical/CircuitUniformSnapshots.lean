import PE.ExpLUT.Practical.CircuitUniformFrame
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

variable (K : PK p) (C : CT p) (F : ProgramAt p t)
def partialEval (j : ℕ) : Pair p :=
  (List.range j).foldl (tick (p := atDepth p t) K C F) (start K C)

def snapshot (j : ℕ) : Box p := if j = 0 then 0 else pack (partialEval K C F j)
def expect (j : ℕ) : Reg p :=
  (decide (j < F.depth), snapshot K C F j,snapshot K 0 F j)

@[simp] theorem expect_zero : expect K C F 0 = initialReg p := by
  simp [expect,snapshot,F.positive,initialReg]

def images (F : ProgramAt p t) (K : PK p) (C : CT p) : Reg p :=
  (false,pack (p := p) (evaluate (p := atDepth p t) K C F),
   pack (p := p) (evaluate (p := atDepth p t) K 0 F))

theorem expect_end : expect K C F t = images F K C := by
  have l : F.depth ≤ t := F.bound
  have u : t ≠ 0 := (F.positive.trans_le l).ne'
  have f (x : CT p) : partialEval K x F t = evaluate (p := atDepth p t) K x F := unroll _ _ _
  simp only [expect,images,snapshot,ite_eq_right u,f,decide_eq_false (not_lt.mpr l)]
  rfl

theorem row_update (i : Fin t) (l : i.val < F.depth) (x : Pair p) :
    advance K C (readRow h F i) (!decide (F.depth=i.val+1)) x =
      updateAt (p := atDepth p t) K C F x i := by
  have a : (!decide (F.depth=i.val+1)) = decide (i.val+1 < F.depth) := by
    apply Bool.eq_iff_iff.mpr
    simp; omega
  rw [a]
  simp only [advance,mix,lookup,readRow,updateAt,weighted,layer,fields,dite_eq_left l]
  rfl

theorem snap_step (i : Fin t) :
    nextBox K C (readRow h F i) (decide (i.val=0)) (decide (i.val < F.depth))
      (!decide (F.depth=i.val+1)) (snapshot K C F i) = snapshot K C F (i.val+1) := by
  have s : snapshot K C F (i.val+1) = pack (p := p)
      (tick (p := atDepth p t) K C F (partialEval K C F i) i.val) := by
    simp only [snapshot,ite_eq_right (Nat.succ_ne_zero _),partialEval,List.range_succ]
    erw [List.foldl_append]; rfl
  rw [s]
  simp only [tick,dite_eq_left (show i.val < (atDepth p t).tMax from i.isLt)]
  by_cases l : i.val < F.depth
  · rw [ite_eq_left l,decide_eq_true l]
    refine Eq.trans ?_ (congrArg (pack (p := p)) (row_update h K C F i l (partialEval K C F i)))
    by_cases z : i.val = 0
    · simp only [z,decide_true]
      rfl
    · rw [decide_eq_false z,snapshot,ite_eq_right z,next_eq]
  · have z : i.val ≠ 0 := by have := F.positive; omega
    simp only [ite_eq_right l,decide_eq_false l,nextBox,Bool.false_eq_true,↓reduceIte,restored,
      snapshot,ite_eq_right z]
    rfl

theorem compute_step (i : Fin t) :
    compute K C (decide (i.val=0)) (decide (F.depth=i.val+1))
      (readRow h F i) (expect K C F i) = expect K C F (i.val+1) := by
  refine Prod.ext ?_ (Prod.ext (snap_step h K C F i) (snap_step h K 0 F i))
  apply Bool.eq_iff_iff.mpr
  simp [compute,expect]
  omega

end ExpLUTSaved.Uniform.Depth
