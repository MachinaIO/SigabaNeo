import PE.ExpLUT.Practical.IR.WordDivide
import PE.ExpLUT.Practical.IR.WordColor

/-! Exact unscaled sums, division and status for every physical center position. -/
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

open FixedPoint FastTransform

open SpectralSampler Source ConcreteTV ConcreteSpectral
open scoped ComplexConjugate Matrix
variable {P : Profile p} {I : Input p} {d : ℕ} {s γ K L U e : ℝ} {u : Output}


theorem inverse_index (P : Profile p) (x : Seeds P) (u : Output) (i : Row p) (k : Fin p.n) :
    let g := device u P x
    g.inverseAt g.colored (index i k) =
      invert u.data.roots p.n g.colored (rowId i) k := by
  change invert u.data.roots p.n _ ((index i k).val/p.n) ((index i k).val%p.n) = _
  rw [offset,Nat.mul_comm (rowId i) p.n,Nat.mul_add_div (Nat.zero_lt_of_lt k.isLt),
    Nat.mul_add_mod,Nat.div_eq_of_lt k.isLt,Nat.mod_eq_of_lt k.isLt,Nat.add_zero]

theorem index_covers (idx : Fin (p.mB*p.n)) :
    ∃ (i : Row p) (k : Fin p.n), idx = index i k := by
  obtain ⟨⟨row,k⟩,rfl⟩ := (finProdFinEquiv (m:=p.mB) (n:=p.n)).surjective idx
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m:=p.mBar) (n:=p.tau)).surjective row
  exact ⟨i,k,rfl⟩

variable (w : Prepared P I d u) (o : OnlineDomain P I d) (x : Seeds P)
include w o

theorem Prepared.inverse_sum (i : Row p) (k : Fin p.n) :
    Reads (value (inverseSum u.data.roots p.n (device u P x).colored (rowId i) k))
      (invPrefix I P x i k Finset.univ) := by
  unfold inverseSum invPrefix
  refine read_all _ _ ?_ (inv_prefix o x i k)
  intro j
  exact (w.root o.toDomain j k).conjugate.product (w.colored o x i j) (inv_term o x i k j)

theorem Prepared.real (i : Row p) (k : Fin p.n) :
    let g := device u P x
    let q := value (g.inverseAt g.colored (index i k))
    q.bad = false ∧ q.num = centers I P x (i,k) := by
  have e := inverse_index P x u i k
  dsimp only at e ⊢
  rw [e,invert,value_seq,value,value]
  exact divides o x i k (w.inverse_sum o x i k)

theorem Prepared.ready : (device u P x).Ready := by
  refine ⟨w.fits o x,?_⟩
  intro a ha
  obtain ⟨i,k,h⟩ := index_covers (p:=p) ⟨a,ha⟩
  have eq : a = (index i k).val := congrArg Fin.val h
  rw [eq]
  exact (w.real o x i k).1

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
