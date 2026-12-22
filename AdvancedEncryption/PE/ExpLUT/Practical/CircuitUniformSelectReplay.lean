import PE.ExpLUT.Practical.CircuitUniformSelectGenerator
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 560000
set_option maxRecDepth 6000

namespace Adjustable
open Batch FinitePE BlockSampler
open Depth (atDepth)
open Turing.MultiTapeTM ComputableTidilyInPolyTime Batch.Macro
open Param (once_pt both_pt)
variable {p : Params} {J : KeyNet.InputData p} {f : BlockSampler.Factors}
  (h : FinitePE.Fits p) (z : Initialized J.profile f) (k : ℕ) {t : ℕ}

open Param (bits)
open Variable (Header)
variable {k : ℕ}

def input (t : ℕ) (d : Request J k) (x : Query) : Task :=
  (bits wireSpec d.spec,Depth.input t d.toHeader x)

theorem input_length (d : Request J k) (x : Query) :
    (encTask (input t d x)).length = 2*fields k+1+Depth.length J t x.2.2 := by
  unfold encTask input
  rw [length_encPair]
  dsimp only
  rw [Depth.input_length,encBits_apply]
  simp only [bits,List.length_ofFn]

theorem args_eq (d : Request J k) (x : Query) :
    args (input t d x) = bits Request.wire d := by
  simp only [Request.flat,Header.flat,args,input,Depth.input,Variable.input,Variable.concat]

theorem selected (d : Request J k) (l : Bool) (r : ℕ) :
    generate h z k (input t d ((false,true),(true,l),r)) =
      (Depth.View.scan h (Depth.master h)).link
        (if l then ColumnRetry.allocation p r else Extension.allocated p r) t
        (if l then rCall h z k (bits Request.wire d) r else iCall h z k (bits Request.wire d) r) := by
  have q : query (input t d ((false,true),(true,l),r)) = ((false,true),(true,l),r) := rfl
  simp only [generate,needed,q,Bool.false_eq_true,↓reduceIte,link,dispatch,args_eq]
  simp only [input,Depth.input,Variable.input,Depth.EndKey.required,↓reduceIte]
  rfl

theorem implements (H : FinitePE.Fits (atDepth p t)) (d : Request J k) (x : Query) :
    Assembler.Implements (generate h z k (input t d x))
      (Depth.target H d.spec.a d.toHeader x) := by
  by_cases l : needed (input t d x)
  · rcases x with ⟨⟨_|_,_|_⟩,⟨_|_,e⟩,r⟩ <;> try cases (show false = true from l)
    rw [selected]
    constructor
    · rw [Depth.Scan.coins_eq]
      cases e <;> rfl
    · intro y w hw
      cases e
      · exact indexed_ok h z H d r y w hw
      · exact retry_ok h z H d r y w hw
  · rw [generate,ite_eq_right l]
    have eq : Depth.target H d.spec.a d.toHeader x = Depth.target H ⟨0,0,0⟩ d.toHeader x := by
      rcases x with ⟨⟨_|_,_|_⟩,⟨_|_,_|_⟩,r⟩ <;>
        simp only [input,Depth.input,Variable.input,needed,query,Bool.false_eq_true,↓reduceIte,
          not_true_eq_false] at l
      all_goals
        simp only [Depth.target,Batch.which,Bool.false_eq_true,↓reduceIte,
          ExpLUTSaved.Uniform.select,Extension.indexedCore,ColumnRetry.core]
    rw [eq]
    exact Depth.implements h _ z H d.toHeader x

end Adjustable
end ExpLUTSaved.Uniform
