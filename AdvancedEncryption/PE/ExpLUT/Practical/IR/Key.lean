import PE.ExpLUT.Practical.IR.Values

/-! Addressed extension banks, adaptive whole-column retries and immutable per-row slices. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

open Extension (slots gap indexed inflate)
open ColumnRetry (region)

/-- A plain tape has one leading extension and a suffix of anchor
blocks. Extra extension banks follow that anchor region. -/
def banks (p : Params) (s : Sampling) (w : List Bool) : Option (Key p) × List Bool :=
  let split := fun a g e =>
    let x := indexed a (Extension.encode p) (slots p) g e w
    (x.1.map (inflate p), x.2)
  match s with
  | .plain =>
    let d := extensionDraw p factors
    (d.read (w.take d.size), w.drop d.size)
  | .indexed a e => split a (gap p) e
  | .retry a r => split a (region p r) 4
  | .radix a _ r e => split a (region p r) e

def Sampling.attempts : Sampling → ℕ
  | .plain | .indexed .. => 1
  | .retry _ r | .radix _ _ r _ => r

def Sampling.block (p : Params) : Sampling → ℕ
  | .plain | .indexed .. => columnBits p
  | .retry _ r | .radix _ _ r _ => r * columnBits p

def columnRead (c : Config p) (I : Input p) : List Bool → Option (Column p) :=
  let _ : NeZero p.q := ⟨c.fit.hq.ne'⟩
  match c.sampling with
  | .plain | .indexed .. => (FiniteSampler.column I c.profile c.tables).read
  | .retry _ r => ColumnRetry.read c.fit c.profile c.tables r I
  | .radix _ d r _ => Reliability.RadixTwo.read d c.profile c.tables r I

def sampleFamily (c : Config p) (w : List Bool) (A : Fin p.W → Input p) :=
  let d := FiniteSampler.Draw.rows (finCongr (Fintype.card_fin p.W).symm)
    (c.sampling.block p) (fun i => columnRead c (A i))
  d.read (banks p c.sampling w).2

def selectKey (c : Config p) (F : FinitePE.BP p) (K : PK p) (T : Trap p) :
    List Bool → Option (Key p) :=
  match c.sampling with
  | .plain => FinitePE.keyGen c.fit c.profile factors c.tables F K T
  | .indexed a e => Extension.key c.fit c.profile c.tables F K T a e
  | .retry a r => ColumnRetry.key c.fit c.profile c.tables r F K T a
  | .radix a d r e => Reliability.RadixTwo.key d c.profile c.tables r F K T a e

private theorem bindInflate {α β γ : Type} (x : Option α) (g : α → β)
    (f : β → Option γ) : (x.map g).bind f = x.bind (fun a => f (g a)) := by
  cases x <;> rfl

theorem banks_exact (c : Config p) (w : List Bool) (F : FinitePE.BP p)
    (K : PK p) (T : Trap p) :
    ((banks p c.sampling w).1.bind fun v =>
      (sampleFamily c w (target K T F v)).bind (checkedKey v)) = selectKey c F K T w := by
  obtain ⟨h,P,D,s,g⟩ := c
  cases s with
  | plain => rfl
  | indexed | retry | radix =>
    simp only [banks,bindInflate]
    rfl

end
end AdvancedEncryption.ExpLUT.Practical.IR
