import PE.ExpLUT.Practical.CircuitUniformPortableGenerator

/-! Effective construction of the reusable, parameter-independent
parts of all four stages and both retry probes. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Portable
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 350000
set_option maxRecDepth 6000

open Batch Batch.Macro
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open ExpLUTSaved.Recipe (Table)
open Assembler (Op truth)
variable {A B : Type} {E : A ↪ List Bool} {F : B ↪ List Bool}
variable {a b c d i j m n r u v : A → ℕ}

open Depth (View master cipher)
open Depth.EndKey (input run retryRun)
open BlockSampler
open Adjustable (totalCost)
open Calibrated (key basic indexed retried pickTest rowTest anchorCharge retryCharge classicCharge)
variable {p : Params} {J : KeyNet.InputData p} {f : BlockSampler.Factors}
  (h : FinitePE.Fits p) (z : Initialized J.profile f) (k : ℕ)

open FinitePE (keyBits columnBits setupBits)
def classicBlock : Block :=
  ⟨keyBits p,(input h).bits,key h (J := J) (k := k) (m := keyBits p)
      (u := classicCharge p J.data.bits J.working)
      (ρ := fun d => Depth.EndKey.classic h d.r.profile (generated d.r.profile d.r.bank d.r.z) d.g) (basic h z k)⟩

def indexBlock : Block :=
  ⟨Batch.Indexed.size p,(input h).bits,key h (J := J) (k := k) (m := Extension.allocated p 0)
      (u := totalCost p k 0 (anchorCharge p J.data.bits J.working))
      (ρ := fun d => run h d.r.profile (generated d.r.profile d.r.bank d.r.z) d.spec.a 0) (indexed h z k 0)⟩

def rowBlock (r : ℕ) : Block :=
  ⟨ColumnRetry.allocation p r,(input h).bits,key h (J := J) (k := k) (m := ColumnRetry.allocation p r)
      (u := totalCost p k 4 (retryCharge p J.data.bits J.working r))
      (ρ := fun d => retryRun h d.r.profile (generated d.r.profile d.r.bank d.r.z) d.spec.a r) (retried h z k r)⟩

def tests : Schedules :=
  ⟨Batch.Indexed.front p,Batch.Rows.gap p,columnBits p,probe (pickTest h J k (input h).bits).test,
    probe (rowTest h z k).test⟩

def keyShape : Key :=
  ⟨View.scan h (master h),tests h z k,classicBlock h z k,rowBlock h z k 0,
    indexBlock h z k,rowBlock h z k 1⟩

def shape : Shape :=
  ⟨⟨setupBits p,0,Variable.Setup.kernel h⟩,
    ⟨FinitePE.encBits p,(ExpLUTSaved.EncNet.input h).bits,Variable.Encryption.kernel h⟩,
    ⟨0,(Depth.Final.input h).bits,Kernel.of (Uniform.emit (Depth.Final.plan h))⟩,
    View.scan h (cipher h),keyShape h z k⟩

theorem indexed_eq (bs : List Bool) (r : ℕ) :
    (keyShape h z k).indexedCall bs r = Calibrated.iCall h z k bs r := by
  simp only [Key.indexedCall,keyShape,indexBlock,tests,schedule_eq]
  rfl

theorem row_eq (bs : List Bool) (r : ℕ) :
    (keyShape h z k).rowCall bs r = Calibrated.rCall h z k bs r := by
  simp only [Key.rowCall,keyShape,rowBlock,tests,schedule_eq,Block.call,Calibrated.rCall,
    Calibrated.pCall,Calibrated.zeroCall,Batch.Rows.size]
  have c : (fun i : Fin (ColumnRetry.allocation p 1) => rowAddr (Batch.Indexed.front p)
      (Batch.Rows.gap p) (columnBits p) i.val) = Batch.Rows.coeffs p := by funext i; rfl
  rw [c]

theorem call_eq (x : Variable.Task) :
    (keyShape h z k).call x = Calibrated.selectCall h z k x := by
  simp only [Key.call,indexed_eq,row_eq,Calibrated.selectCall]
  have e (bs) : (keyShape h z k).basic.call bs = Calibrated.baseCall h z k bs := by
    simp only [Block.call,keyShape,classicBlock,Calibrated.baseCall]
  rw [e]

theorem coins_eq (x : Variable.Task) :
    (keyShape h z k).coins x = Depth.EndKey.required p x := by
  simp only [Key.coins,keyShape,classicBlock,indexBlock,rowBlock,tests,Depth.EndKey.required,
    Batch.Indexed.total,Batch.Rows.alloc_eq]
  simp only [Nat.mul_zero,Nat.add_zero]

theorem shape_eq (x : Calibrated.Task) :
    applyShape (shape h z k) x = Calibrated.generate h z k x := by
  rcases x with ⟨t,w,f,g,⟨_|_,_|_⟩,s,r⟩
  all_goals simp only [applyShape,shape,coins_eq,call_eq,Calibrated.generate,Calibrated.linkKey,
    Variable.generate,Variable.request,Depth.Final.generate,Bool.false_eq_true,↓reduceIte]
  all_goals rfl

end ExpLUTSaved.Uniform.Portable
