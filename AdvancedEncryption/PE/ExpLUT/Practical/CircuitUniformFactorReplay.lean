import PE.ExpLUT.Practical.CircuitUniformFactorGenerator
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Variable
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet
open FixedPoint SpectralSampler PreimageSampling
open ExpLUTSaved.KeyNet (Static Limits WideEnough raw raw_decode height assembled)
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {p : Params} {J : InputData p}
variable {S : Type} {G H : Ctx S} {k m n u v : ℕ}

open Param (Rotation Spectrum rootW init pins parse coins bits body body_correct install FrameP Pins)

open Turing Turing.MultiTapeTM Batch
open FinitePE BlockSampler CoinLoader.Gates

variable {f : BlockSampler.Factors} (h : FinitePE.Fits p) (a : Extension.Profile)
  (z : Initialized J.profile f)

noncomputable def target (d : Header J) (x : Query) : Stage :=
  let t := generated J.profile d.f d.z
  ExpLUTSaved.Uniform.select
    (if x.2.1.1 then
       if x.2.1.2 then ColumnRetry.core h d.rot.profile t x.2.2 a
       else Extension.indexedCore h d.rot.profile t a x.2.2
     else FinitePE.core h d.rot.profile d.g t)
    (which x.1)

def input (d : Header J) (x : Query) : Task := (bits Rotation.wire d.rot,bits bankPins d.f,bits bankPins d.g,x)

theorem input_length (d : Header J) (x : Query) :
    (encTask (input d x)).length = 2*Rotation.count J + 2*(70*64) + 2*(70*64) + x.2.2+21 := by
  simp only [input,encTask,encQuery,encMode,length_encPair,encBits_apply,Param.bits,
    List.length_ofFn,encUnary_apply,List.length_replicate,encBool_apply,List.length_singleton]
  omega

private theorem setup (w : BlockSampler.Factors) :
    Computes (setupCall h (bits bankPins w)) (ExpLUTSaved.SetupNet.stage h w) := by
  unfold Batch.Computes codeword setupCall
  dsimp only
  rw [once_compiled]
  exact (Setup.correct h w).packet

private theorem enc (w : BlockSampler.Factors) :
    Computes (encCallFor h (bits bankPins w)) (ExpLUTSaved.EncNet.stage h w) := by
  unfold Batch.Computes codeword encCallFor
  dsimp only
  rw [once_compiled]
  exact (Encryption.correct h w).packet

private theorem dec :
    Computes (single (Image.build (decFile h))) (ExpLUTSaved.DecNet.stage h) :=
  single_ok (dec_valid h).realizes

theorem exact_stage (d : Header J) (x : Query) :
    Computes (request h a z (input d x)) (target h a d x) := by
  rcases x with ⟨⟨_|_,_|_⟩,s,r⟩
  · rcases s with ⟨_|_,_|_⟩ <;>
      simp only [request,input,active,Bool.false_eq_true,↓reduceIte]
    · exact setup h d.g
    · exact setup h d.g
    · exact setup h factors
    · exact setup h factors
  · simp only [request,input,concat,← Header.flat,Bool.false_eq_true,↓reduceIte]
    rcases s with ⟨_|_,_|_⟩
    · exact static_ok h z d
    · exact static_ok h z d
    · exact iCall_ok h a z d r
    · exact rCall_ok h a z d r
  · rcases s with ⟨_|_,_|_⟩ <;>
      simp only [request,input,active,Bool.false_eq_true,↓reduceIte]
    · exact enc h d.g
    · exact enc h d.g
    · exact enc h factors
    · exact enc h factors
  · rcases s with ⟨_|_,_|_⟩ <;> exact dec h

theorem run :
    ∃ (k : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM k Bool S) (b e : ℕ),
      let M := fun n => Machine.ofTM tm (b*(n+1)^e)
      (∀ n, (M n).Deterministic) ∧ (∀ n, (M n).descLen = (M 0).descLen) ∧
      PolyCost (fun n => (M n).cost) e ∧
      ∀ (d : Header J) (x : Query) (n : ℕ), 2*Rotation.count J + 2*(70*64) + 2*(70*64) + x.2.2+21 ≤ n →
        (M n).run (encTask (input d x)) = PMF.pure (generate h a z (input d x)) ∧
        ∀ y w, w.length = (target h a d x).coinCount →
          PMF.map (fun b => eval y (Assembler.decode b).gates w)
            ((M n).run (encTask (input d x))) =
              PMF.pure ((target h a d x).eval y w) := by
  obtain ⟨k,S,hS,tm,b,e,det,desc,cost,s⟩ := generator h a z
  refine ⟨k,S,hS,tm,b,e,det,desc,cost,?_⟩
  intro d x n l
  have t := s (input d x) n ((input_length d x).trans_le l)
  refine ⟨t,?_⟩
  intro y w hw
  rw [t,PMF.pure_map]
  exact congrArg PMF.pure (exact_stage h a z d x y w hw)

end ExpLUTSaved.Uniform.Variable
