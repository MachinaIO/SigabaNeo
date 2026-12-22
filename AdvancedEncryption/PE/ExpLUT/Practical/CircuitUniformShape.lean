import PE.ExpLUT.Practical.CircuitUniformRetryCompiler

/-! The architecture input contains only reusable bodies: no table values,
tape offsets for retries, loop copies, program layers or linked gates. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Portable
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Batch Batch.Macro
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open ExpLUTSaved.Recipe (Table)
open Assembler (Op truth)
variable {A B : Type} {E : A ↪ List Bool} {F : B ↪ List Bool}
variable {a b c d i j m n r u v : A → ℕ}

open Depth (Num Scan)

structure Block where
  coins : ℕ
  inputs : ℕ
  body : Kernel

structure Schedules where
  front : ℕ
  gap : ℕ
  col : ℕ
  pick : Probe
  column : Probe

structure Key where
  scan : Scan
  schedules : Schedules
  basic : Block
  none : Block
  indexed : Block
  rows : Block

structure Shape where
  setup : Block
  enc : Block
  dec : Block
  scan : Scan
  key : Key

def encBlock : Block ↪ List Bool :=
  ⟨fun x => (encPair encUnary (encPair encUnary (encKernel))) (x.coins,x.inputs,x.body),by
    intro x y e
    have h := (encPair encUnary (encPair encUnary (encKernel))).injective e
    cases x; cases y
    simpa using h⟩

theorem splitBlock : ComputableTidilyInPolyTime
    (fun x : Block => (x.coins,x.inputs,x.body)) encBlock
    (encPair encUnary (encPair encUnary (encKernel))) := of_eq (fun _ => rfl)

@[fun_prop] theorem Block_coins : ComputableTidilyInPolyTime Block.coins encBlock encUnary :=
  splitBlock.fst'
@[fun_prop] theorem Block_inputs : ComputableTidilyInPolyTime Block.inputs encBlock encUnary :=
  splitBlock.snd'.fst'
@[fun_prop] theorem Block_body : ComputableTidilyInPolyTime Block.body encBlock encKernel :=
  splitBlock.snd'.snd'

def encSchedules : Schedules ↪ List Bool :=
  ⟨fun x => (encPair encUnary (encPair encUnary (encPair encUnary (encPair encProbe (encProbe))))) (x.front,x.gap,x.col,x.pick,x.column),by
    intro x y e
    have h := (encPair encUnary (encPair encUnary (encPair encUnary (encPair encProbe (encProbe))))).injective e
    cases x; cases y
    simpa using h⟩

theorem splitSchedules : ComputableTidilyInPolyTime
    (fun x : Schedules => (x.front,x.gap,x.col,x.pick,x.column)) encSchedules
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encProbe (encProbe))))) := of_eq (fun _ => rfl)

@[fun_prop] theorem Schedules_front : ComputableTidilyInPolyTime Schedules.front encSchedules encUnary :=
  splitSchedules.fst'
@[fun_prop] theorem Schedules_gap : ComputableTidilyInPolyTime Schedules.gap encSchedules encUnary :=
  splitSchedules.snd'.fst'
@[fun_prop] theorem Schedules_col : ComputableTidilyInPolyTime Schedules.col encSchedules encUnary :=
  splitSchedules.snd'.snd'.fst'
@[fun_prop] theorem Schedules_pick : ComputableTidilyInPolyTime Schedules.pick encSchedules encProbe :=
  splitSchedules.snd'.snd'.snd'.fst'
@[fun_prop] theorem Schedules_column : ComputableTidilyInPolyTime Schedules.column encSchedules encProbe :=
  splitSchedules.snd'.snd'.snd'.snd'

def encKey : Key ↪ List Bool :=
  ⟨fun x => (encPair encScan (encPair encSchedules (encPair encBlock (encPair encBlock (encPair encBlock (encBlock)))))) (x.scan,x.schedules,x.basic,x.none,x.indexed,x.rows),by
    intro x y e
    have h := (encPair encScan (encPair encSchedules (encPair encBlock (encPair encBlock (encPair encBlock (encBlock)))))).injective e
    cases x; cases y
    simpa using h⟩

theorem splitKey : ComputableTidilyInPolyTime
    (fun x : Key => (x.scan,x.schedules,x.basic,x.none,x.indexed,x.rows)) encKey
    (encPair encScan (encPair encSchedules (encPair encBlock (encPair encBlock (encPair encBlock (encBlock)))))) := of_eq (fun _ => rfl)

@[fun_prop] theorem Key_scan : ComputableTidilyInPolyTime Key.scan encKey encScan :=
  splitKey.fst'
@[fun_prop] theorem Key_schedules : ComputableTidilyInPolyTime Key.schedules encKey encSchedules :=
  splitKey.snd'.fst'
@[fun_prop] theorem Key_basic : ComputableTidilyInPolyTime Key.basic encKey encBlock :=
  splitKey.snd'.snd'.fst'
@[fun_prop] theorem Key_none : ComputableTidilyInPolyTime Key.none encKey encBlock :=
  splitKey.snd'.snd'.snd'.fst'
@[fun_prop] theorem Key_indexed : ComputableTidilyInPolyTime Key.indexed encKey encBlock :=
  splitKey.snd'.snd'.snd'.snd'.fst'
@[fun_prop] theorem Key_rows : ComputableTidilyInPolyTime Key.rows encKey encBlock :=
  splitKey.snd'.snd'.snd'.snd'.snd'

def encShape : Shape ↪ List Bool :=
  ⟨fun x => (encPair encBlock (encPair encBlock (encPair encBlock (encPair encScan (encKey))))) (x.setup,x.enc,x.dec,x.scan,x.key),by
    intro x y e
    have h := (encPair encBlock (encPair encBlock (encPair encBlock (encPair encScan (encKey))))).injective e
    cases x; cases y
    simpa using h⟩

theorem splitShape : ComputableTidilyInPolyTime
    (fun x : Shape => (x.setup,x.enc,x.dec,x.scan,x.key)) encShape
    (encPair encBlock (encPair encBlock (encPair encBlock (encPair encScan (encKey))))) := of_eq (fun _ => rfl)

@[fun_prop] theorem Shape_setup : ComputableTidilyInPolyTime Shape.setup encShape encBlock :=
  splitShape.fst'
@[fun_prop] theorem Shape_enc : ComputableTidilyInPolyTime Shape.enc encShape encBlock :=
  splitShape.snd'.fst'
@[fun_prop] theorem Shape_dec : ComputableTidilyInPolyTime Shape.dec encShape encBlock :=
  splitShape.snd'.snd'.fst'
@[fun_prop] theorem Shape_scan : ComputableTidilyInPolyTime Shape.scan encShape encScan :=
  splitShape.snd'.snd'.snd'.fst'
@[fun_prop] theorem Shape_key : ComputableTidilyInPolyTime Shape.key encShape encKey :=
  splitShape.snd'.snd'.snd'.snd'

def Block.call (x : Block) (bs : List Bool) : Call :=
  (once x.coins x.inputs (Param.install x.coins x.inputs bs x.body),0)

def Block.plain (x : Block) : Call := (once x.coins x.inputs x.body,0)

def Key.indexedCall (x : Key) (bs : List Bool) (r : ℕ) : Call :=
  let s := x.schedules
  let b := x.indexed
  (schedule b.coins b.inputs s.front s.pick b.body (indexAddr s.front s.gap) bs,r)

def Key.rowCall (x : Key) (bs : List Bool) (r : ℕ) : Call :=
  let s := x.schedules
  let b := x.rows
  if r = 0 then x.none.call bs else
    (schedule b.coins b.inputs s.gap s.column b.body (rowAddr s.front s.gap s.col) bs,r-1)

variable {w : A → List Bool} {x : A → Block} {y : A → Key}
@[fun_prop] theorem block_pt (p : ComputableTidilyInPolyTime x E encBlock)
    (q : ComputableTidilyInPolyTime w E encBits) :
    ComputableTidilyInPolyTime (fun t => (x t).call (w t)) E encCall := by
  have a := Block_coins.comp p
  have b := Block_inputs.comp p
  exact prod (once_pt a b (install_pt a b q (Block_body.comp p))) (const _)

@[fun_prop] theorem direct_pt (p : ComputableTidilyInPolyTime x E encBlock) :
    ComputableTidilyInPolyTime (fun t => (x t).plain) E encCall :=
  prod (once_pt (Block_coins.comp p) (Block_inputs.comp p) (Block_body.comp p)) (const _)

theorem indexed_pt (h : ComputableTidilyInPolyTime y E encKey)
    (q : ComputableTidilyInPolyTime w E encBits) (v : Num E r) :
    ComputableTidilyInPolyTime (fun t => (y t).indexedCall (w t) (r t)) E encCall := by
  have j := Key_indexed.comp h
  have s := Key_schedules.comp h
  have a := Schedules_front.comp s
  have b := Schedules_gap.comp s
  exact prod (schedule_pt (loc := fun t => indexAddr (y t).schedules.front (y t).schedules.gap)
    (Block_coins.comp j) (Block_inputs.comp j) a (Schedules_pick.comp s) (Block_body.comp j)
    (indexAddr_pt (a.comp (fst _ _)) (b.comp (fst _ _)) (snd _ _)) q) v

theorem rows_pt (h : ComputableTidilyInPolyTime y E encKey)
    (q : ComputableTidilyInPolyTime w E encBits) (v : Num E r) :
    ComputableTidilyInPolyTime (fun t => (y t).rowCall (w t) (r t)) E encCall := by
  have j := Key_rows.comp h
  have s := Key_schedules.comp h
  have a := Schedules_front.comp s
  have b := Schedules_gap.comp s
  have c := Schedules_col.comp s
  exact ite_decide (decide_eq' v (const 0)) (block_pt (Key_none.comp h) q)
    (prod (schedule_pt (loc := fun t => rowAddr (y t).schedules.front (y t).schedules.gap (y t).schedules.col)
      (Block_coins.comp j) (Block_inputs.comp j) b (Schedules_column.comp s) (Block_body.comp j)
      (rowAddr_pt (a.comp (fst _ _)) (b.comp (fst _ _)) (c.comp (fst _ _)) (snd _ _)) q)
      (unary_sub.comp (prod v (const 1))))

end ExpLUTSaved.Uniform.Portable
