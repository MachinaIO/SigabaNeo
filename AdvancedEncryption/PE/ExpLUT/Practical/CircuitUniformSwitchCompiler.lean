import PE.ExpLUT.Practical.CircuitUniformSwitchProgram

/-! All finite transitions, including the skipped blocks, are generated
by a single polynomial-time algorithm. The size input is unary. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Switch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

open Turing.MultiTapeTM
open Wiring (Tick Script Field get getCode send right left mark mark_read)
variable {i j n r m t k u : ℕ} {x y z o : List Bool}

open Batch (Query Mode encMode)
open Portable (Shape encShape)
open Wiring (script count pins)
open FinitePE BlockSampler

open ComputableTidilyInPolyTime
abbrev encOp := encPair encUnary Wiring.encTick
abbrev encCode := encList encOp
abbrev Source := Board × ℕ
abbrev encSource := encPair encBoard encUnary
variable {A : Type} {E : A ↪ List Bool}
abbrev Emits (E : A ↪ List Bool) (p : A → Code) := ComputableTidilyInPolyTime p E encCode
variable {P Q : A → Code} {c : A → ℕ}

theorem leaf_pt : ComputableTidilyInPolyTime leaf Wiring.encScript encCode := by
  unfold leaf
  apply listAppend' _ (const _)
  apply mapWithInput (f := fun _ a => tick a) id'
  exact prod (const _) (snd _ _)

theorem test_pt (v : Emits E P) :
    Emits E (fun a => branch (P a).length :: P a) :=
  cons' (prod (unary_add.comp (prod ((length_list _).comp v) (const 2))) (const right)) v

theorem fork_pt (v : Emits E P) (w : Emits E Q) : Emits E (fun a => fork (P a) (Q a)) :=
  listAppend' (test_pt v) w

theorem pair_pt {F : A → Mode → Code} (v : ∀ j, Emits E (fun a => F a j)) :
    Emits E (fun a => pairRead (F a)) :=
  fork_pt (fork_pt (v _) (v _)) (fork_pt (v _) (v _))

theorem choose_pt {F : A → ℕ → Code} (b : Depth.Num E c)
    (v : Emits (encPair E encUnary) (fun x => F x.1 x.2)) :
    Emits E (fun a => choose (c a) (F a)) := by
  unfold Emits choose
  apply listAppend' _ (const _)
  exact flatMapWithInput (f := fun a i => branch (F a i).length :: F a i)
    (range.comp (unary_add.comp (prod b (const 1)))) (test_pt v)

theorem program_pt : Emits encSource (fun x => program x.1 x.2) := by
  unfold program
  apply pair_pt
  intro a
  apply pair_pt
  intro m
  apply choose_pt (snd _ _)
  apply choose_pt ((snd _ _).comp (fst _ _))
  have b := fst encSource encUnary
  have d := fst (encPair encSource encUnary) encUnary
  have c := (b.comp d).fst'
  have w : Depth.Num (encPair (encPair encSource encUnary) encUnary)
      (fun x => width x.1.1.1 a) := by
    unfold width
    split_ifs
    · exact const _
    · exact c.snd'
    · exact const _
  exact leaf_pt.comp (Wiring.script_pt.comp
    (prod c.fst' (prod (prod (const a) (prod (const m) (snd _ _))) (prod d.snd' w))))

theorem compile : Batch.Timed encSource (fun x => encCode (program x.1 x.2)) :=
  Batch.timed ((show ComputableTidilyInPolyTime (fun p => encCode p) encCode encBits
    from of_eq (fun _ => rfl)).comp program_pt)

end ExpLUTSaved.Uniform.Switch
