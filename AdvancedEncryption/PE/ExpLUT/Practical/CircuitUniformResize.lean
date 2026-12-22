import PE.ExpLUT.Practical.CircuitUniformProject

/-! Changing only the public depth bound preserves all arithmetic
dimensions, the generated sampler law, and the input-independent widths. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 330000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

open SpectralSampler PreimageSampling BlockSampler

theorem resize (h : FinitePE.Fits p) (l : 0 < t) : FinitePE.Fits (atDepth p t) := by
  obtain ⟨a,b,c,d,e,f,g,_,r⟩ := h.alg
  exact ⟨⟨a,b,c,d,e,f,g,l,r⟩,h.hn,h.hq,h.hQ,h.qBits,h.QBits,h.towers,h.limb,h.dimension,h.indices⟩

variable (H : FinitePE.Fits (atDepth p t)) (P : Profile p)
noncomputable def resized : Profile (atDepth p t) where
  ok := H.alg
  gadget := ⟨P.gadget.s,P.gadget.f,P.gadget.c,P.gadget.k,P.gadget.M,P.gadget.hw,P.gadget.hc⟩
  gadgetStd := P.gadgetStd
  gadgetPos := P.gadgetPos
  widthEq := P.widthEq
  roundingStd := P.roundingStd
  roundingPos := P.roundingPos
  grid := P.grid
  seedCut := P.seedCut
  roundCut := P.roundCut
  tailIndex := P.tailIndex
  roots := P.roots
  reference := P.reference

noncomputable def shifted (D : BlockSampler.Tables p) (t : ℕ) : BlockSampler.Tables (atDepth p t) :=
  ⟨D.seed,D.rounding,fun v e d => D.gadget v e ⟨d.t,d.a⟩⟩

theorem resized_init {f : Factors} (z : Initialized P f) : Initialized (resized H P) f :=
  ⟨z.grid,z.precision,z.seed_range,z.seed,z.rounding,fun v e d => z.gadget v e ⟨d.t,d.a⟩⟩

theorem resized_generated {f : Factors} (z : Initialized P f) :
    generated (resized H P) f (resized_init H P z) = shifted (generated P f z) t := by rfl

def convertInput (I : Input p) (t : ℕ) : Input (atDepth p t) := ⟨I.a,I.T,I.u⟩

end ExpLUTSaved.Uniform.Depth
