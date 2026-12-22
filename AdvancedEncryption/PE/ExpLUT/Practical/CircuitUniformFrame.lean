import PE.ExpLUT.Practical.CircuitUniformReconstruct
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

theorem depth_inj (h : i ≤ t) (g : j ≤ t) (e : msbBits (t+1) i = msbBits (t+1) j) : i = j := by
  have a := congrArg SigabaNeo.Tape.Reject.ofMSB e
  rwa [SigabaNeo.Tape.Reject.ofMSB_msbBits,SigabaNeo.Tape.Reject.ofMSB_msbBits,
    Nat.mod_eq_of_lt ((Nat.lt_succ_of_le h).trans Nat.lt_two_pow_self),
    Nat.mod_eq_of_lt ((Nat.lt_succ_of_le g).trans Nat.lt_two_pow_self)] at a

namespace View
variable (V : View p α)

def last (t i : ℕ) (x : List Bool) :=
  decide (V.depthBits t x = msbBits (t+1) (i+1))

include h in
theorem last_eq (a : α) (F : ProgramAt p t) (i : Fin t) :
    V.last t i ((V.external t).code.enc (a,F)) = decide (F.depth = i.val+1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [last,(parts h V a F).depth,decide_eq_true_eq]
  exact ⟨depth_inj F.bound i.isLt,fun e => congrArg _ e⟩

theorem concat (x : List Bool) (t i : ℕ) (y : List Bool) :
    (scan h V).arg x t i y = V.headBits x ++
      (decide (i=0) :: V.last t i x :: (V.getCol t i x ++ V.getRow t i x ++ y)) := rfl

theorem frame (a : α) (F : ProgramAt p t) (i : Fin t) (y : Reg p) :
    (scan h V).arg ((V.external t).code.enc (a,F)) t i ((regCode h).code.enc y) =
      (fieldsCode h V).code.enc (a,decide (i.val=0),decide (F.depth=i.val+1),readRow h F i,y) := by
  have z := parts h V a F
  rw [concat,z.head,z.reads,z.rows,last_eq h V a F i]
  rfl

end View
end ExpLUTSaved.Uniform.Depth
