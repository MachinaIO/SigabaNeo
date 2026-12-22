import PE.ExpLUT.Practical.CircuitUniformWireStage
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Wiring
open Turing.MultiTapeTM
variable {m n i j k r u : ℕ} {x y z : List Bool}

open Portable (shape)
open Batch (Query)
open Calibrated (Request input prefixSize)
open BlockSampler FinitePE
variable {p : Params} {J : KeyNet.InputData p} {f : Factors} (h : Fits p)
  (b : Initialized J.profile f) {t : ℕ}

def count (J : KeyNet.InputData p) (k : ℕ) (q : Query) :=
  if q.1.2 then (if q.1.1 then 0 else prefixSize J k+70*64+70*64)
  else 70*64

def pins (d : Request J k) (q : Query) := fields (input 0 d q)

theorem pin_eq (d : Request J k) (q : Query) : fields (input t d q) = pins d q := rfl

theorem pin_length (d : Request J k) (q : Query) : (pins d q).length = count J k q := by
  rcases q with ⟨⟨_|_,_|_⟩,⟨_|_,c⟩,r⟩ <;>
    simp only [pins,fields,input,count,Variable.active,Variable.concat,Calibrated.prefixBits,
      Param.bits,List.length_nil,List.length_ofFn,List.length_append,prefixSize,Bool.false_eq_true,↓reduceIte] <;>
    omega

def build (k t : ℕ) (q : Query) :=
  engine (shape h b k) q t (count J k q)

theorem run_pins (t : ℕ) (d : Request J k) (q : Query) :
    (build h b k t q).run (pins d q) = PMF.pure (Calibrated.generate h b k (input t d q)) := by
  have e := apply (shape h b k) (input t d q) (pin_length d q)
  rw [Portable.shape_eq] at e
  exact e

theorem registers (H : Fits (Depth.atDepth p t)) (d : Request J k) (q : Query) :
    Tables.Result (fun _ => build h b k t q) (pins d q)
      (Calibrated.generate h b k (input t d q)) (Calibrated.target H d q) := by
  have y := Calibrated.implements h b H d q
  exact ⟨fun _ => Wired.deterministic _,fun _ _ => run_pins h b t d q,y,y.law⟩

open RationalTape (Job)
theorem output_eq (a : Job J k) (e : RationalTape.Auto.Sized a) :
    RationalTape.Auto.program h b a = Calibrated.generate h b k (input a.depth a.d a.query) := by
  rw [RationalTape.Auto.equation h b a e,Job.image,Job.args,RationalTape.generate,
    Function.comp_apply,RationalTape.expand_eq a.d a.agree]

theorem exact (a : Job J k) (e : RationalTape.Auto.Sized a) :
    Tables.Result (fun _ => build h b k a.depth a.query) (pins a.d a.query)
      (RationalTape.Auto.program h b a) (a.target h) := by
  rw [output_eq h b a e]
  exact registers h b (Depth.resize h a.pos) a.d a.query

theorem time (a : Job J k) (e : RationalTape.Auto.Sized a) :
    (build h b k a.depth a.query).time ≤
      (RationalTape.Auto.program h b a).length * (2*count J k a.query+1) := by
  have t := cycles (shape h b k) (input a.depth a.d a.query) (pin_length a.d a.query)
  rw [Portable.shape_eq] at t
  rw [output_eq h b a e]
  exact t

end Wiring
end ExpLUTSaved.Uniform
