import PE.ExpLUT.Practical.CircuitFast.Network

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

open FastTransform (slots)
variable (L : Static P k) (d : ℕ)
def blk (p : Params) (d : ℕ) (k : ℕ) (G : Ctx S) (B : S → Fin p.tau → Fin p.mBar → ℂ) :=
  Vec p.tau (Vec p.mBar (C (fwBits p k d))) G B

def prodWidth (p : Params) (k d : ℕ) := fwBits p k d+fwBits p k d+1
def covWidth (p : Params) (k d : ℕ) := prodWidth p k d+p.tau
def covCost (p : Params) (k d : ℕ) := sumC p.tau (prodWidth p k d)
  (0+0+timesC (fwBits p k d) (fwBits p k d))
def matWidth (p : Params) (k d : ℕ) := max k (covWidth p k d+k)+1
def matCost (p : Params) (k d : ℕ) := 0+(covCost p k d+0+scaleC (covWidth p k d) k)+
  addC k (covWidth p k d+k)

include L
theorem assembledNet {T : S → Trap p} (j : Fin p.n)
    (w : blk p d k G (fun t => slots d (T t) j)) (a b : Fin p.mBar) :
    CP G (matCost p k d) (matWidth p k d) (fun t => LDL.assemble 64 (base P) (alpha P) (slots d (T t) j) a b) := by
  let M (t : S) (i l : Fin p.mBar) :=
    (if i = l then (base P : ℂ) else 0) -
    LDL.roundC 64 ((∑ r, LDL.times 64 (slots d (T t) j r i)
      (conj (slots d (T t) j r l))) * alpha P)
  have body (i l : Fin p.mBar) : CP G (matCost p k d) (matWidth p k d) (fun t => M t i l) := by
    have diag : C k G (fun _ => if i = l then (base P : ℂ) else 0) := by
      split
      · exact ⟨rStatic (gridBase L.precision) (L.coeff _ (by simp)),rwZero⟩
      exact cZero
    have al := rStatic (G := G) (gridAlpha L.precision) (L.coeff _ (by simp))
    unfold M
    apply cSub (cv diag)
    apply cScale _ (rv al)
    apply cSum
    intro r
    exact cTimes (cv (w r i)) (adjC (cv (w r l)))
  change CP _ _ _ (fun t => LDL.mirror (M t) a b)
  by_cases e : a = b
  · simp only [LDL.mirror,ite_eq_left e]
    exact diagC (body a b)
  by_cases l : b < a
  · simp only [LDL.mirror,ite_eq_right e,ite_eq_left l]
    exact body a b
  simp only [LDL.mirror,ite_eq_right e,ite_eq_right l]
  exact adjC (body b a)



end
end ExpLUTSaved.KeyNet.Fast
