import PE.ExpLUT.Practical.IR.WordColumn
import PE.ExpLUT.Practical.IR.WordProfiles

/-! One offline PEIR word bank for all residual targets and all column retries, including aborts. -/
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


variable {q : Settings P} {init : ℕ → Buffer} {T : Trap p}

def prepare (q : Settings P) (init : ℕ → Buffer) (T : Trap p) : Option Output :=
  value ((packet ⟨0,T,0⟩ q.depth q.bytes).batch init)

theorem Certified.publish (b : Certified q) (h : q.accepts T = true) (init : ℕ → Buffer) :
    ∃ u, prepare q init T = some u := by
  obtain ⟨u,ok,_⟩ := (b.domain ⟨0,T,0⟩ h).whole b.loaded b.safe init
  exact ⟨u,ok⟩

theorem packet_uniform (q : Settings P) (h : I.T = T) :
    packet I q.depth q.bytes = packet ⟨0,T,0⟩ q.depth q.bytes := by
  have e : coeff I = coeff ⟨0,T,0⟩ := by
    funext a
    simp only [coeff,h]
  rw [packet,e,packet]

theorem Certified.cached (b : Certified q) (h : q.accepts T = true)
    (mem : prepare q init T = some u) (same : I.T = T) :
    Prepared P I q.depth u := by
  have o := b.domain I (by rw [same,h])
  refine published o.bits o.root o.depth o.length b.loaded b.safe (init:=init) ?_
  rw [packet_uniform q same]
  exact mem

/-- Only one call to prepare is made. Each attempt uses its own
reserved suffix without recomputing the transform or the LDL bank. -/
def columns (c : Config p) (q : Settings c.profile) (init : ℕ → Buffer)
    (w : List Bool) (T : Trap p) (A : Fin p.W → Input p) :=
  (prepare q init T).bind fun v =>
    (FiniteSampler.Draw.rows (finCongr (Fintype.card_fin p.W).symm)
      (c.sampling.block p) (fun i => reader c v (A i))).read (banks p c.sampling w).2

theorem columns_eq (c : Config p) {q : Settings c.profile} (b : Certified q)
    (g : direct c.sampling) (init : ℕ → Buffer) (w : List Bool) (A : Fin p.W → Input p)
    (same : ∀ i, (A i).T = T) (h : q.accepts T = true) :
    columns c q init w T A = sampleFamily c w A := by
  obtain ⟨v,mem⟩ := b.publish h init
  have e (i : Fin p.W) : reader c v (A i) = columnRead c (A i) :=
    read_eq c g (A i) (b.cached h mem (same i)) (b.domain _ (by rw [same,h]))
  rw [columns,mem,present,sampleFamily]
  simp only [e]

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
