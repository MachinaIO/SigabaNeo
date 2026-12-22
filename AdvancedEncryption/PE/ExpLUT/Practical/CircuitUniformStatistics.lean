import PE.ExpLUT.Practical.CircuitUniformFees

/-! Prepared input length, response length and the cost of generating the
bits are bounded in the same family index. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM Batch
namespace Public

variable {D : ℕ → Public} (c : ∀ i, (D i).Certificate) {d : ℕ}

theorem setup_length
    (h : ExpLUTSaved.SetupNet.Linear (fun i => (D i).p) (fun i => (D i).weights)) :
    PolyCost (fun i => ((D i).request (c i) .setup).length) 12 :=
  static_poly (setup_growth c h) (fun i => (D i).correct (c i) .setup)

theorem enc_length
    (h : ExpLUTSaved.EncNet.Scales (fun i => (D i).p) (fun i => (D i).weights) d) :
    PolyCost (fun i => ((D i).request (c i) .enc).length) (2*(6*d)) :=
  static_poly (enc_growth c h) (fun i => (D i).correct (c i) .enc)

theorem dec_length (h : PolyCost (fun i => (D i).p.tMax) d) :
    PolyCost (fun i => ((D i).request (c i) .dec).length) (2*(d+d)) :=
  static_poly (dec_growth c h) (fun i => (D i).correct (c i) .dec)

variable {j : StageId}

theorem response_length (h : PolyCost (fun i => ((D i).request (c i) j).length) d) :
    ∃ e, PolyCost (fun i => ((D i).response (c i) j).length) (d*e) := by
  obtain ⟨b,e,u⟩ := Macro.gen_pt.polyBounded_length.exists_le
  have a := (h.add (PolyCost.const 1)).weaken (b := d) (by simp)
  refine ⟨e,(((PolyCost.const b).mul (a.pow e)).weaken (by simp)).mono ?_⟩
  exact fun i => u ((D i).prepare (c i) j)

theorem scheduled_cost (h : PolyCost (fun i => ((D i).request (c i) j).length) d) :
    ∃ (k : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM k Bool S) (b e : ℕ),
      let run := fun i => Machine.ofTM tm (b*(((D i).request (c i) j).length+1)^e)
      PolyCost (fun i => (run i).cost) (d*e) ∧
      ∀ i, (run i).run ((D i).request (c i) j) = PMF.pure ((D i).response (c i) j) := by
  obtain ⟨k,S,hS,tm,b,e,_,_,⟨u,hu⟩,g⟩ := Batch.universal
  refine ⟨k,S,hS,tm,b,e,?_,fun i => g ((D i).prepare (c i) j) _ le_rfl⟩
  have a := (h.add (PolyCost.const 1)).weaken (b := d) (by simp)
  exact (((PolyCost.const u).mul (a.pow e)).weaken (by simp)).mono (fun i => hu _)

end Public
end ExpLUTSaved.Uniform
