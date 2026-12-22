import PE.ExpLUT.Practical.CircuitUniformDepthGenerator

/-! Full tape replay at every positive depth, independently of which
stage and retry protocol the public tape selects. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 430000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

open Variable (Header)
open Param (Rotation)
open Turing.MultiTapeTM BlockSampler
variable {p : Params} {J : KeyNet.InputData p} {f : Factors}
  (h : FinitePE.Fits p) (a : Extension.Profile) (z : Initialized J.profile f)

noncomputable def target (H : FinitePE.Fits (atDepth p t)) (a : Extension.Profile)
    (d : Header J) (x : Query) : Stage :=
  let D := shifted (generated J.profile d.f d.z) t
  let P := resized H d.rot.profile
  ExpLUTSaved.Uniform.select
    (if x.2.1.1 then
      if x.2.1.2 then ColumnRetry.core H P D x.2.2 a
      else Extension.indexedCore H P D a x.2.2
    else FinitePE.core H P d.g D)
    (which x.1)

def input (t : ℕ) (d : Header J) (x : Query) : Task := (t,Variable.input d x)
def length (J : KeyNet.InputData p) (t r : ℕ) :=
  2*t+1+(2*Rotation.count J+2*(70*64)+2*(70*64)+r+21)

theorem input_length (d : Header J) (x : Query) :
    (encTask (input t d x)).length = length J t x.2.2 := by
  unfold encTask input
  rw [length_encPair]
  dsimp only
  rw [Variable.input_length,encUnary_apply,List.length_replicate,length]

theorem key_call (d : Header J) (s : Mode) (r : ℕ) :
    generate h a z (input t d ((false,true),s,r)) =
      (View.scan h (master h)).link
        (if s.1 then (if s.2 then ColumnRetry.allocation p r else Extension.allocated p r)
          else keyBits p) t
        (if s.1 then
           (if s.2 then EndKey.rCall h a z (Param.bits Header.wire d) r
             else EndKey.iCall h a z (Param.bits Header.wire d) r)
         else EndKey.static h z (Param.bits Header.wire d)) := by
  simp only [Header.flat,generate,key,input,EndKey.required,EndKey.selectCall,Variable.input,Variable.concat,
    Bool.false_eq_true,↓reduceIte]
  rfl

theorem replay (H : FinitePE.Fits (atDepth p t)) (d : Header J) (x : Query)
    (y w : List Bool) (l : w.length = (target H a d x).coinCount) :
    eval y (Assembler.decode (generate h a z (input t d x))).gates w =
      (target H a d x).eval y w := by
  rcases x with ⟨⟨_|_,_|_⟩,s,r⟩
  · rcases s with ⟨_|_,_|_⟩
    · exact Variable.exact_stage h a z d ((false,false),(false,false),r) y w l
    · exact Variable.exact_stage h a z d ((false,false),(false,true),r) y w l
    · exact Variable.exact_stage h a z d ((false,false),(true,false),r) y w l
    · exact Variable.exact_stage h a z d ((false,false),(true,true),r) y w l
  · rw [key_call]
    rcases s with ⟨_|_,_|_⟩
    · exact EndKey.core_ok h z H d y w l
    · exact EndKey.core_ok h z H d y w l
    · exact EndKey.indexed_ok h a z H d r y w l
    · exact EndKey.retry_ok h a z H d r y w l
  · rcases s with ⟨_|_,_|_⟩
    · exact Variable.exact_stage h a z d ((true,false),(false,false),r) y w l
    · exact Variable.exact_stage h a z d ((true,false),(false,true),r) y w l
    · exact Variable.exact_stage h a z d ((true,false),(true,false),r) y w l
    · exact Variable.exact_stage h a z d ((true,false),(true,true),r) y w l
  · rcases s with ⟨_|_,_|_⟩ <;> exact Final.correct h H y w l

theorem run :
    ∃ (k : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM k Bool S) (b e : ℕ),
      let M := fun n => Machine.ofTM tm (b*(n+1)^e)
      (∀ n, (M n).Deterministic) ∧ (∀ n, (M n).descLen = (M 0).descLen) ∧
      PolyCost (fun n => (M n).cost) e ∧
      ∀ {t : ℕ} (H : FinitePE.Fits (atDepth p t)) (d : Header J) (x : Query) (n : ℕ), length J t x.2.2 ≤ n →
        (M n).run (encTask (input t d x)) = PMF.pure (generate h a z (input t d x)) ∧
        ∀ y w, w.length = (target H a d x).coinCount →
          PMF.map (fun b => eval y (Assembler.decode b).gates w)
            ((M n).run (encTask (input t d x))) =
              PMF.pure ((target H a d x).eval y w) := by
  obtain ⟨k,S,hS,tm,b,e,det,desc,cost,s⟩ := generator h a z
  refine ⟨k,S,hS,tm,b,e,det,desc,cost,?_⟩
  intro t H d x n l
  have t := s (input t d x) n ((input_length (t := t) d x).trans_le l)
  refine ⟨t,?_⟩
  intro y w hw
  rw [t,PMF.pure_map]
  exact congrArg PMF.pure (replay h a z H d x y w hw)

end ExpLUTSaved.Uniform.Depth
