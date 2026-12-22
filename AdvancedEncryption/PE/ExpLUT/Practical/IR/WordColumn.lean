import PE.ExpLUT.Practical.IR.WordProgram

/-! The generated center buffer is consumed by rounding, residual computation, SampleG and the retry loop. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

open ExpLUTIR.Micro SpectralSampler
variable {P : Profile p} {I : Input p} {d : ℕ} {u : Output}


theorem present {A B : Type} (x : A) (f : A → Option B) : (some x).bind f = f x := rfl

theorem bind_return {A B : Type} (x : Option A) (f : A → B) :
    (x.bind fun a => some (f a)) = x.map f := by cases x <;> rfl

theorem Prepared.online_eq (w : Prepared P I d u) (o : OnlineDomain P I d)
    (D : Tables p) (t : List Bool) :
    online P D u I t = (FiniteSampler.column I P D).read t := by
  rw [online,Word.split,Chain.composition (V:=Ports p) (L:=Kernel) (op P D I t) prefixProgram
    suffixProgram u,front,← Sampler.direct_produce]
  simp only [Ports,Sampler.produce,funext (w.exact o)]
  cases (Sampler.seeds P D).read ((t.take (Sampler.budget P D)).take (Sampler.seeds P D).size) with
  | none => rfl
  | some z =>
    simp only [suffixProgram,Chain.run,op,Ports,retain,present,Option.bind_map,
      Function.comp_def,bind_return,Option.map_map]

def direct : Sampling → Prop
  | .radix .. => False
  | _ => True

def reader (c : Config p) (u : Output) (I : Input p) :=
  Sampler.retry c.sampling (online c.profile c.tables u I)

theorem retry_eq (c : Config p) (h : direct c.sampling) (I : Input p) :
    Sampler.retry c.sampling (FiniteSampler.column I c.profile c.tables).read =
      columnRead c I := by
  obtain ⟨H,F,D,s,gate⟩ := c
  cases s with
  | plain | indexed | retry => rfl
  | radix => exact False.elim h

theorem read_eq (c : Config p) (h : direct c.sampling) (I : Input p)
    (w : Prepared c.profile I d u) (o : OnlineDomain c.profile I d) :
    reader c u I = columnRead c I := by
  rw [reader,funext (w.online_eq o c.tables),retry_eq c h]

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
