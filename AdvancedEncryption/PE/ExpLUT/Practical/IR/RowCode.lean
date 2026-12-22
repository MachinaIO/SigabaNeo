import PE.ExpLUT.Practical.IR.Walk
import PE.ExpLUT.Practical.IR.RowMath

/-! Two interpretations of the same instruction stream. The ciphertext pass sees the published route and pre-helper matrix. -/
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

def rotated (s : ℕ) (x : R p) : R p := autCoeffs p.n (group p s) x

theorem identity (h : p.AlgOK) (x : R p) : rotated 0 x = x := by
  rw [rotated,Correctness.group_zero h]
  have e := congrArg Negacyclic.coeffs (aut_one (Negacyclic.ofCoeffs x))
  simp only [aut,Negacyclic.coeffs_ofCoeffs] at e
  exact e

structure Cache (p : Params) where
  routed : Mat p
  product : Mat p
  output : Mat p

def Offline (p : Params) : Micro.State → Type
  | .input | .routed => Mat p
  | .digits => Mat p × Bank p
  | .partials => Mat p × Pieces p
  | .product => Mat p × Mat p
  | .output => Cache p

def publish (K : PK p) : {i j : Micro.State} → Work i j → Offline p i → Offline p j
  | _,_,.permute s,A => fun u j => rotated s (A u j)
  | _,_,.decompose,A => (A,digits A)
  | _,_,.project a,x => (x.1,parts (toPublic K).compressed a x.2)
  | _,_,.accumulate a,x => (x.1,finish K a x.1 x.2)
  | _,_,.save,x => ⟨x.1,x.2,x.2⟩
  | _,_,.helper s,x => ⟨x.1,x.2,product p ((toPublic K).H (group p s)) x.2⟩

def Online (p : Params) : Micro.State → Type
  | .digits => Under p × Bank p
  | .partials => Under p × Pieces p
  | _ => Under p

def consume (K : PK p) (C : CT p) (b : Cache p) :
    {i j : Micro.State} → Work i j → Online p i → Online p j
  | _,_,.permute s,A => fun j => rotated s (A j)
  | _,_,.decompose,A => (A,digits b.routed)
  | _,_,.project a,x => (x.1,parts (fromCT C) a x.2)
  | _,_,.accumulate a,x => finishCT K C a x.1 x.2
  | _,_,.save,x => x
  | _,_,.helper s,x => fun j => x j +
    product p (fun _ l => atD C.2.2.2.1 (base p (group p s) l)) b.product 0 j

def offline (K : PK p) {e : ℕ} (x : Edge e) (A : Mat p) : Cache p :=
  x.code.compute (V:=Offline p) (L:=Work) (publish K) A

def online (K : PK p) (C : CT p) {e : ℕ} (x : Edge e) (b : Cache p)
    (A : Under p) : Under p :=
  x.code.compute (V:=Online p) (L:=Work) (consume K C b) A
end Eval

end
end AdvancedEncryption.ExpLUT.Practical.IR
