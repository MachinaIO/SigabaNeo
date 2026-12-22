import PE.ExpLUT.Practical.IR.Values

/-! Semantics of public-parameter sampling and lifting from the short to the extended CRT basis. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

open FinitePE

/-- q draws reserve one stride. The Q draws start at even displacements
within their own blocks of the same base tape. -/
def setupStart (p : Params) := p.mBar*p.tau*p.n*db
def setupStride (p : Params) := p.qPrimes.length*p.n*ub
def afterLift (p : Params) := p.mBar+4*p.mB
def afterInit (p : Params) := afterLift p+2+2*m p
def afterHelpers (p : Params) := afterInit p+2*helpers p

def trapDraw (p : Params) (w : List Bool) : Option (Trap p) :=
  gather fun i => gather fun j =>
    noisePoly factors p.n p.q p.sigmaT none w ((i.val*p.tau+j.val)*p.n*db)

def qDraw (p : Params) (w : List Bool) (i : ℕ) : Option (R p) :=
  rns p.n p.q (primes p .narrow) w (setupStart p+i*setupStride p)

def wideDraw (p : Params) (w : List Bool) (i : ℕ) : Option (Big p) :=
  rns p.n p.Q (primes p .wide) w (setupStart p+i*setupStride p)

def leftDraw (p : Params) (w : List Bool) : Option (Left p) :=
  gather fun i => qDraw p w i.val

def anchorDraw (w : List Bool) (L : Left p) (T : Trap p) : Option (Anchor p) :=
  let I : Input p := ⟨L,T,0⟩
  let B : Fin p.mB → R p := Fin.addCases L (right I)
  gather fun r => gather fun j => do
    let u ← wideDraw p w (p.mBar+2*(r.val*p.mB+j.val))
    return if r.val = 0 then fun i =>
      u i + (p.p : ZMod p.Q) * ((B j i - down p u i).val : ℕ) else u

def messageDraw (p : Params) (w : List Bool) : Option (Fin 2 → R p) :=
  gather fun j => qDraw p w (afterLift p+j.val)

def initialDraw (p : Params) (w : List Bool) : Option (Fin 2 → Fin (m p) → R p) :=
  gather fun r => gather fun j => qDraw p w (afterLift p+2+r.val*m p+j.val)

def helperDraw (p : Params) (w : List Bool) : Option (Fin 2 → Fin (helpers p) → R p) :=
  gather fun r => gather fun j =>
    qDraw p w (afterInit p+((j.val/m p)*2+r.val)*m p+j.val%m p)

def topDraw (p : Params) (w : List Bool) : Option (Inputs p) :=
  gather fun j => qDraw p w (afterHelpers p+j.val)

def compactDraw (p : Params) (w : List Bool) : Option (Fin 2 → Fin (companions p) → Big p) :=
  gather fun r => gather fun j =>
    wideDraw p w (afterHelpers p+p.ell*m p+2*(r.val*companions p+j.val))

end
end AdvancedEncryption.ExpLUT.Practical.IR
