import PE.ExpLUT.Practical.CircuitUniformCalibratedGenerator
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace Calibrated
open Batch FinitePE BlockSampler
open Depth (atDepth)
open Turing.MultiTapeTM ComputableTidilyInPolyTime Batch.Macro
open Param (once_pt both_pt)
variable {p : Params} {J : KeyNet.InputData p} {f : BlockSampler.Factors}
  (h : FinitePE.Fits p) (z : Initialized J.profile f) (k : ℕ) {t : ℕ}

open Param (Rotation bits)
open Variable (bankPins)
variable {k : ℕ}
noncomputable def target (H : FinitePE.Fits (atDepth p t))
    (d : Request J k) (x : Query) : Stage :=
  let D := Depth.shifted (generated d.r.profile d.r.bank d.r.z) t
  let P := Depth.resized H d.r.profile
  ExpLUTSaved.Uniform.select
    (if x.2.1.1 then
      if x.2.1.2 then ColumnRetry.core H P D x.2.2 d.spec.a
      else Extension.indexedCore H P D d.spec.a x.2.2
    else FinitePE.core H P d.g D)
    (which x.1)

def prefixBits (d : Request J k) :=
  let a := d.r.pack.data
  let b := J.data.bits
  bits Adjustable.wireSpec d.spec ++ bits Rotation.wire d.r.rotation ++
  bits (realPins b) a.baseQ ++ bits (realPins b) a.alphaQ ++ bits (realPins b) a.crossQ ++
  bits (realPins b) a.bottomQ ++ bits (scalePins b) d.r.round ++ bits (matrix p b) d.r.digit

def input (t : ℕ) (d : Request J k) (x : Query) : Task :=
  (t,prefixBits d,bits bankPins d.r.bank,bits bankPins d.g,x)

theorem flat (t : ℕ) (d : Request J k) (x : Query) :
    Variable.concat (input t d x).2 = bits Request.wire d := by
  change _ = bits (Request.format J k) d.values
  simp only [input,prefixBits,Variable.concat,Request.format,Request.values,bits_join,List.append_assoc]

def prefixSize (J : KeyNet.InputData p) (k : ℕ) :=
  Adjustable.fields k + Rotation.count J + 8*J.data.bits + choiceCount J.data.bits + spread p J.data.bits

theorem input_length (d : Request J k) (x : Query) :
    (encTask (input t d x)).length =
      2*t+1+(2*prefixSize J k+2*(70*64)+2*(70*64)+x.2.2+21) := by
  simp only [input,encTask,Depth.encTask,Variable.encTask,encQuery,encMode,length_encPair,encBits_apply,
    prefixBits,Param.bits,List.length_append,List.length_ofFn,encUnary_apply,List.length_replicate,
    encBool_apply,List.length_singleton,prefixSize]
  omega

theorem key_call (d : Request J k) (s : Mode) (r : ℕ) :
    generate h z k (input t d ((false,true),s,r)) =
      (Depth.View.scan h (Depth.master h)).link
        (if s.1 then (if s.2 then ColumnRetry.allocation p r else Extension.allocated p r)
          else keyBits p) t
        (if s.1 then
           (if s.2 then rCall h z k (Param.bits Request.wire d) r
             else iCall h z k (Param.bits Request.wire d) r)
         else baseCall h z k (Param.bits Request.wire d)) := by
  rw [←flat t d ((false,true),s,r)]
  rfl

open Variable (setupCall encCallFor)
private theorem setup (w : BlockSampler.Factors) :
    Assembler.Implements (codeword (setupCall h (bits bankPins w))) (ExpLUTSaved.SetupNet.stage h w) := by
  constructor
  · unfold setupCall
    exact Depth.single_coins _ _ _
  unfold codeword setupCall
  dsimp only
  rw [once_compiled]
  exact (Variable.Setup.correct h w).packet

private theorem enc (w : BlockSampler.Factors) :
    Assembler.Implements (codeword (encCallFor h (bits bankPins w))) (ExpLUTSaved.EncNet.stage h w) := by
  constructor
  · unfold encCallFor
    exact Depth.single_coins _ _ _
  unfold codeword encCallFor
  dsimp only
  rw [once_compiled]
  exact (Variable.Encryption.correct h w).packet

theorem implements (H : FinitePE.Fits (atDepth p t)) (d : Request J k) (x : Query) :
    Assembler.Implements (generate h z k (input t d x)) (target H d x) := by
  rcases x with ⟨⟨_|_,_|_⟩,s,r⟩
  · rcases s with ⟨_|_,_|_⟩ <;>
      simp only [input,generate,Variable.generate,Variable.request,Variable.active,Bool.false_eq_true,↓reduceIte]
    · exact setup h d.g
    · exact setup h d.g
    · exact setup h FinitePE.factors
    · exact setup h FinitePE.factors
  · rw [key_call]
    constructor
    · rw [Depth.Scan.coins_eq]
      rcases s with ⟨_|_,_|_⟩ <;> rfl
    · intro y w l
      rcases s with ⟨_|_,_|_⟩
      · exact core_ok h z H d y w l
      · exact core_ok h z H d y w l
      · exact indexed_ok h z H d r y w l
      · exact retry_ok h z H d r y w l
  · rcases s with ⟨_|_,_|_⟩ <;>
      simp only [input,generate,Variable.generate,Variable.request,Variable.active,Bool.false_eq_true,↓reduceIte]
    · exact enc h d.g
    · exact enc h d.g
    · exact enc h FinitePE.factors
    · exact enc h FinitePE.factors
  · constructor
    · simp only [input,generate,Depth.Final.generate,↓reduceIte,Depth.Scan.coins_eq]
      rcases s with ⟨_|_,_|_⟩ <;> rfl
    · intro y w l
      rcases s with ⟨_|_,_|_⟩ <;> exact Depth.Final.correct h H y w l

end Calibrated
end ExpLUTSaved.Uniform
