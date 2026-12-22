import PE.ExpLUT.Practical.IR.Branches
import PE.ExpLUT.Practical.IR.Family

/-! Individual digit, projection and product kernels. The online and offline rows read identical public digits. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Eval
open ExpLUTIR.Micro

/-- Each address in the digit bank is determined by a public matrix
column and a decomposition place. -/
abbrev Bank (p : Params) := Fin p.tau → Fin (2*p.tau) → R p
abbrev Pieces (p : Params) := ℕ → ℕ → Fin p.tau → R p

def digits (A : Mat p) : Bank p := fun d k =>
  Compact.dec p (k.val%p.tau) (A (k.val/p.tau) (p.tau+d.val))

def dot (A : Mat p) (D : Bank p) (r : ℕ) (d : Fin p.tau) : R p :=
  ∑ k : Fin (2*p.tau), negacyclicMul (A r k) (D d k)

def parts (source : ℕ → ℕ → Big p) (a : ℕ) (D : Bank p) : Pieces p :=
  fun r j d => dot (fun u k =>
    dc p (source u (offset p a j d (k/p.tau))) (k%p.tau)) D r d

def finish (K : PK p) (a : ℕ) (A : Mat p) (V : Pieces p) : Mat p :=
  fun r j => ∑ d : Fin p.tau, (negacyclicMul (A r d)
    (Compact.dec p d ((toPublic K).top a j)) + V r j d)

theorem finish_eq (K : PK p) (a : ℕ) (A : Mat p) :
    finish K a A (parts (toPublic K).compressed a (digits A)) = Compact.mulPK (toPublic K) a A := by
  funext r j
  rw [finish,Finset.sum_add_distrib]
  rfl

abbrev Under (p : Params) := ℕ → R p

def finishCT (K : PK p) (C : CT p) (a : ℕ) (A : Under p) (V : Pieces p) : Under p :=
  fun j => ∑ d : Fin p.tau,
    (negacyclicMul (A d) (Compact.dec p d ((toPublic K).top a j)) +
    negacyclicMul (A (p.tau+d.val)) (Compact.dec p d (bottom K C a j)) + V 0 j d)

def fromCT (C : CT p) : ℕ → ℕ → Big p := fun _ t => atD C.2.2.2.2.2 t

theorem finishCT_eq (K : PK p) (C : CT p) (a : ℕ) (A : FinitePE.Pair p) :
    finishCT K C a A.2 (parts (fromCT C) a (digits A.1)) = (multiply K C a A).2 := by
  funext j
  rw [finishCT,Finset.sum_add_distrib]
  rfl
end Eval

end
end AdvancedEncryption.ExpLUT.Practical.IR
