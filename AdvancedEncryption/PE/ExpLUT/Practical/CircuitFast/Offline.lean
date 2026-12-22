import PE.ExpLUT.Practical.CircuitFast.Assembly

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
open FinitePE PreimageSampling SpectralSampler FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v d : ℕ} {α β : Type}
variable {p : Params} {P : Profile p} {f : BlockSampler.Factors}
  {X : S → Seeds P} {A : S → Input p} {c : S → List Bool}
open FastTransform (slots factorsQ)
def capacity (p : Params) (k d : ℕ) := 3^p.mBar*(matWidth p k d + 65)
def offlineCost (p : Params) (k d : ℕ) :=
  p.tau*(p.mBar*fwCost p k d)+p.mBar*(p.mBar*matCost p k d)+factorCost (capacity p k d) p.mBar

variable (L : Static P k) (d : ℕ)
include L
theorem offlineNet (h : FinitePE.Fits p) (w : TrapW p G (fun t => (A t).T)) (j : Fin p.n) :
    ∃ H, Plan G H (offlineCost p k d) ∧
      Factors p.mBar (capacity p k d) H (fun t => factorsQ d (A t) P j) := by
  let asm := fun t => LDL.assemble 64 (base P) (alpha P) (slots d (A t).T j)
  obtain ⟨_,r,b⟩ := vector (sv _ sc) (x := fun t => slots d (A t).T j)
    (fun i => Calc.vec sc (fun a => blockNet L d h w j i a))
  obtain ⟨_,s,a⟩ := vector (sv _ sc) (x := asm)
    (fun i => Calc.vec sc (fun a => assembledNet L d j b i a))
  have pos : 1 ≤ capacity p k d := by unfold capacity;exact Nat.succ_le_of_lt (by positivity)
  have ht (t : S) : peak (asm t) ≤ capacity p k d :=
    (Nat.le_add_right _ 65).trans (peakBound a (by unfold matWidth;omega) t)
  obtain ⟨_,q,f⟩ := factorNet (A:=asm) pos a ht
  exact ⟨_,(r.seq s).seq q,f⟩

end
end ExpLUTSaved.KeyNet.Fast
