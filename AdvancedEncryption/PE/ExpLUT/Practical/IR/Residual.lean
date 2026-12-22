import PE.ExpLUT.Practical.IR.Values
import PE.ExpLUT.Practical.FiniteEvaluation

/-! Key and decryption operands of the shared public and online evaluation nodes. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

open SigabaNeo.Foundations

/-- Materialize the public output block once, prior to drawing any
target-dependent randomness. -/
def systemWith (K : PK p) (publicRows : Mat p) : KeySystem p :=
  let S := system (toPublic K)
  let start := p.keyLength - m p
  { S with matrix := fun i j =>
      if j.val < start then S.matrix i j else
      if i.val = 0 then publicRows 0 (j.val-start) else 0 }

def residuals (K : PK p) (T : Trap p) (Y : Mat p) (v : Key p) (i : Fin p.W) : Input p :=
  let M := systemWith K Y
  let u := M.target i - ∑ j : Fin p.keyLength,
    if j.val < p.W*p.mB then 0 else negacyclicMul (M.matrix i j) (v j)
  ⟨fun j => down p (atD (K.1 0) j), T, autCoeffs p.n (group p (p.W-i.val)) u⟩

theorem targets_exact (K : PK p) (T : Trap p) (F : FinitePE.BP p) (v : Key p) :
    residuals K T (evalPublic K F) v = target K T F v := by
  rw [← projection K 0 F]
  rfl

def expanded (K : PK p) (C : CT p) (Y : Mat p) (Z : ℕ → R p) (c : Fin p.keyLength) : R p :=
  let h := p.helperIndices.length
  let j := c.val - p.W*p.mB
  let d := j - p.W*h*m p
  let u := d - p.W*p.mc*p.tau
  if c.val < p.W*p.mB then
    autCoeffs p.n (group p (c.val/p.mB))
      (down p (atD C.1 (c.val%p.mB)) - down p (atD (K.1 1) (c.val%p.mB)))
  else if j < p.W*h*m p then
    autCoeffs p.n (group p (j/(h*m p))) (atD C.2.2.2.1 (j%(h*m p)) -
      atD (K.2.2.2.1 1) (j%(h*m p))) + gad p 1 (j%m p)
  else if d < p.W*p.mc*p.tau then
    let i := d/p.tau%p.mc
    autCoeffs p.n (group p (d/(p.mc*p.tau)))
      (dc p (atD C.1 i) (d%p.tau) - dc p (atD (K.1 1) i) (d%p.tau))
  else if u < p.W then 0
  else Z (u-p.W) - Y 1 (u-p.W)

def innerProduct (K : PK p) (C : CT p) (k : Key p) (Z : Key p) : RingOf p :=
  Negacyclic.ofCoeffs C.2.1 - Negacyclic.ofCoeffs (K.2.1 1) -
    ∑ j, Negacyclic.ofCoeffs (Z j) * Negacyclic.ofCoeffs (k j)

def roundBit (h : Fits p) (v : RingOf p) : Bool :=
  let _ : NeZero p.q := ⟨h.hq.ne'⟩
  decodeBit h.hn v

theorem phase_exact (K : PK p) (F : FinitePE.BP p) (k : Key p) (C : CT p) :
    innerProduct K C k (expanded K C (evalPublic K F) (evaluate K C F).2) =
      phase K F k C := by
  rw [← projection K 0 F]
  rfl

end
end AdvancedEncryption.ExpLUT.Practical.IR
