import PE.ExpLUT.Practical.CircuitUniformGenerator

/-! Replay for every legal integer root table and every unary schedule.
Only the selector and table bits are supplied to the generator TM.
No encoding of a gate or a wiring function appears on that tape. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Param
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet
open FixedPoint SpectralSampler PreimageSampling
open ExpLUTSaved.KeyNet (Static Limits WideEnough raw raw_decode height assembled)
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {p : Params} {J : InputData p}
variable {S : Type} {G H : Ctx S} {k m n u v : ℕ}

open Turing Turing.MultiTapeTM Batch
open FinitePE BlockSampler CoinLoader.Gates

variable {f : BlockSampler.Factors} (h : FinitePE.Fits p) (a : Extension.Profile)
  (z : Initialized J.profile f) (g : Vector (Fin (2^64)) 70)

noncomputable def target (d : Rotation J) (x : Query) : Stage :=
  let t := generated J.profile f z
  ExpLUTSaved.Uniform.select
    (if x.2.1.1 then
       if x.2.1.2 then ColumnRetry.core h d.profile t x.2.2 a
       else Extension.indexedCore h d.profile t a x.2.2
     else FinitePE.core h d.profile (fun i => g[i]) t)
    (which x.1)

def input (d : Rotation J) (x : Query) : Task := (bits Rotation.wire d,x)

theorem input_length (d : Rotation J) (x : Query) :
    (encTask (input d x)).length = 2*Rotation.count J + x.2.2+19 := by
  simp only [input,encTask,encQuery,encMode,length_encPair,encBits_apply,bits,
    List.length_ofFn,encUnary_apply,List.length_replicate,encBool_apply,List.length_singleton]
  omega

private theorem setup (w : BlockSampler.Factors) :
    Computes (single (Image.build (setupFile h w))) (ExpLUTSaved.SetupNet.stage h w) :=
  single_ok (setup_valid h w).realizes

private theorem enc (w : BlockSampler.Factors) :
    Computes (single (Image.build (encFile h w))) (ExpLUTSaved.EncNet.stage h w) :=
  single_ok (enc_valid h w).realizes

private theorem dec :
    Computes (single (Image.build (decFile h))) (ExpLUTSaved.DecNet.stage h) :=
  single_ok (dec_valid h).realizes

theorem exact_stage (d : Rotation J) (x : Query) :
    Computes (request h a z g (input d x)) (target h a z g d x) := by
  rcases x with ⟨⟨_|_,_|_⟩,s,r⟩
  · rcases s with ⟨_|_,_|_⟩ <;> exact setup h _
  · rcases s with ⟨_|_,_|_⟩
    · exact static_ok h z d (fun i => g[i])
    · exact static_ok h z d (fun i => g[i])
    · exact iCall_ok h a z d r
    · exact rCall_ok h a z d r
  · rcases s with ⟨_|_,_|_⟩ <;> exact enc h _
  · rcases s with ⟨_|_,_|_⟩ <;> exact dec h

theorem run :
    ∃ (k : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM k Bool S) (b e : ℕ),
      let M := fun n => Machine.ofTM tm (b*(n+1)^e)
      (∀ n, (M n).Deterministic) ∧ (∀ n, (M n).descLen = (M 0).descLen) ∧
      PolyCost (fun n => (M n).cost) e ∧
      ∀ (d : Rotation J) (x : Query) (n : ℕ), 2*Rotation.count J + x.2.2+19 ≤ n →
        (M n).run (encTask (input d x)) = PMF.pure (generate h a z g (input d x)) ∧
        ∀ y w, w.length = (target h a z g d x).coinCount →
          PMF.map (fun b => eval y (Assembler.decode b).gates w)
            ((M n).run (encTask (input d x))) =
              PMF.pure ((target h a z g d x).eval y w) := by
  obtain ⟨k,S,hS,tm,b,e,det,desc,cost,s⟩ := generator h a z g
  refine ⟨k,S,hS,tm,b,e,det,desc,cost,?_⟩
  intro d x n l
  have t := s (input d x) n ((input_length d x).trans_le l)
  refine ⟨t,?_⟩
  intro y w hw
  rw [t,PMF.pure_map]
  exact congrArg PMF.pure (exact_stage h a z g d x y w hw)

end ExpLUTSaved.Uniform.Param
