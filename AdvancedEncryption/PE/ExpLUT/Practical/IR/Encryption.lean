import PE.ExpLUT.Practical.IR.Values

/-! Encryption is split across two operations that share the same secret. The second consumes the published lower rows of the first. -/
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

def secretDraw (p : Params) (w : List Bool) : Option (Big p) :=
  gather fun i => do
    let u ← bounded w (i.val*ub) 3
    return (u : ZMod p.Q) - 1

def errorAt (p : Params) (w : List Bool) (q i : ℕ) :=
  noisePoly factors p.n q p.sigmaChi (some p.errorCutoff) w (p.n*ub + i*p.n*db)

def errorsAt (p : Params) (w : List Bool) (q start len : ℕ) :=
  gather fun i : Fin len => errorAt p w q (start + i.val)

def helpersStart (p : Params) := p.mB + 1 + m p

/-- Public rows and messages can be published before companion generation.
The final vector is the noise reserved for the next operation. -/
def baseCipher (K : PK p) (x : Attr p) (b : Bool) (s : Big p) (E : CT p) : CT p :=
  let P := toPublic K
  let sq := secret p s
  let payload := fun k j => negacyclicMul (autCoeffs p.n k sq) (gad p 0 j) + gad p 1 j
  let h := fun i : Fin (helpers p) =>
    let k := p.helperIndices[i.val/m p]?.getD 1
    let j := i.val % m p
    negacyclicMul sq (P.H k 0 j) + P.H k 1 j + E.2.2.2.1 i - payload k j
  let bot := fun i : Fin (p.ell*m p) =>
    let a := i.val / m p
    let j := i.val % m p
    let v := if ha : a < p.ell then (x ⟨a,ha⟩).val else 0
    negacyclicMul (mono (p.w*v) 1) (payload 1 j) -
      negacyclicMul sq (P.top a j) + E.2.2.2.2.1 i
  (fun i => negacyclicMul s (K.1 0 i) + K.1 1 i + E.1 i,
   negacyclicMul sq (P.messageRow 0) + P.messageRow 1 + E.2.1 + mono 0 (Compact.payload p.q b),
   fun j => negacyclicMul sq (P.init 0 j) + P.init 1 j + E.2.2.1 j - payload 1 j,
   h, bot, E.2.2.2.2.2)

def attach (K : PK p) (s : Big p) (Y : CT p) : CT p :=
  let P := toPublic K
  (Y.1,Y.2.1,Y.2.2.1,Y.2.2.2.1,Y.2.2.2.2.1, fun t =>
    let a := t.val/2/p.tau/m p
    let u := autCoeffs p.n (mask p a) s
    let y := bottom K Y a (t.val/2/p.tau%m p)
    let z : Big p := fun i => (p.p : ZMod p.Q) * (digit p (t.val/2%p.tau) y i : ZMod p.Q)
    negacyclicMul u (P.compressed 0 t) + P.compressed 1 t + Y.2.2.2.2.2 t -
      (if t.val % 2 = 0 then negacyclicMul u z else z))

theorem companion_exact (K : PK p) (x : Attr p) (b : Bool) (s : Big p) (E : CT p) :
    attach K s (baseCipher K x b s E) = encrypt K x b s E := rfl

end
end AdvancedEncryption.ExpLUT.Practical.IR
