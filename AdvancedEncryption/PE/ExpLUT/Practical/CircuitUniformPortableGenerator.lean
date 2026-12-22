import PE.ExpLUT.Practical.CircuitUniformShape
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
open Calibrated (Task encTask)

def Key.call (s : Key) (x : Variable.Task) :=
  let q := x.2.2.2
  let l := Variable.concat x
  if q.2.1.1 then
    (if q.2.1.2 then s.rowCall l q.2.2 else s.indexedCall l q.2.2)
  else s.basic.call l

def Key.coins (s : Key) (x : Variable.Task) :=
  let q := x.2.2.2
  if q.2.1.1 then
    (if q.2.1.2 then s.none.coins+s.schedules.gap*q.2.2
     else s.indexed.coins+s.schedules.front*q.2.2)
  else s.basic.coins

def applyShape (s : Shape) (x : Task) :=
  let j := x.2.2.2.2.1
  if j.2 then
    (if j.1 then s.scan.link 0 x.1 s.dec.plain
     else s.key.scan.link (s.key.coins x.2) x.1 (s.key.call x.2))
  else codeword (if j.1 then s.enc.call (Variable.active x.2) else s.setup.call (Variable.active x.2))

variable {s : A → Shape} {y : A → Key} {x : A → Variable.Task} {t : A → Task}
theorem call_pt (h : ComputableTidilyInPolyTime y E encKey)
    (v : ComputableTidilyInPolyTime x E Variable.encTask) :
    ComputableTidilyInPolyTime (fun a => (y a).call (x a)) E encCall := by
  have q := v.snd'.snd'.snd'.snd'
  have a := Variable.concat_pt.comp v
  exact q.fst'.fst'.cond (q.fst'.snd'.cond (rows_pt h a q.snd') (indexed_pt h a q.snd'))
    (block_pt (Key_basic.comp h) a)

theorem coins_pt (h : ComputableTidilyInPolyTime y E encKey)
    (v : ComputableTidilyInPolyTime x E Variable.encTask) :
    Num E (fun a => (y a).coins (x a)) := by
  have q := v.snd'.snd'.snd'.snd'
  have u := Key_schedules.comp h
  exact q.fst'.fst'.cond (q.fst'.snd'.cond
    (unary_add.comp (prod (Block_coins.comp (Key_none.comp h))
      (unary_mul.comp (prod (Schedules_gap.comp u) q.snd'))))
    (unary_add.comp (prod (Block_coins.comp (Key_indexed.comp h))
      (unary_mul.comp (prod (Schedules_front.comp u) q.snd')))))
    (Block_coins.comp (Key_basic.comp h))

theorem apply_pt (a : ComputableTidilyInPolyTime s E encShape)
    (u : ComputableTidilyInPolyTime t E encTask) :
    ComputableTidilyInPolyTime (fun i => applyShape (s i) (t i)) E encBits := by
  have x := u.snd'
  have k := Shape_key.comp a
  have j := x.snd'.snd'.snd'.fst'
  have y := Variable.active_pt.comp x
  exact j.snd'.cond (j.fst'.cond
    (link_pt (Shape_scan.comp a) (const 0) u.fst' (direct_pt (Shape_dec.comp a)))
    (link_pt (Key_scan.comp k) (coins_pt k x) u.fst' (call_pt k x)))
    (gen_pt.comp (j.fst'.cond (block_pt (Shape_enc.comp a) y) (block_pt (Shape_setup.comp a) y)))

abbrev Source := Shape × Task
abbrev encSource := encPair encShape encTask
def compile (x : Source) := applyShape x.1 x.2
theorem compile_pt : ComputableTidilyInPolyTime compile encSource encBits :=
  apply_pt (fst _ _) (snd _ _)
theorem effective : Pipeline encSource compile := pipeline compile_pt

abbrev Raw := (Shape × RationalTape.Layout) × RationalTape.Work
abbrev encRaw := encPair (encPair encShape RationalTape.encLayout) RationalTape.encWork
def generate (x : Raw) := applyShape x.1.1 (RationalTape.expand x.1.2 x.2)
theorem generate_pt : ComputableTidilyInPolyTime generate encRaw encBits := by
  have d := fst (encPair encShape RationalTape.encLayout) RationalTape.encWork
  have u := snd (encPair encShape RationalTape.encLayout) RationalTape.encWork
  exact apply_pt d.fst' (prod u.fst' (prod (RationalTape.render_pt d.snd' u.snd'.fst') u.snd'.snd'))

theorem machine : Pipeline encRaw generate := pipeline generate_pt

end ExpLUTSaved.Uniform.Portable
