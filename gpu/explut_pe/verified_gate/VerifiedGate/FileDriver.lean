import VerifiedGate.Packed
import PE.ExpLUT.Practical.Correctness.Deliver

/-! Read, validate and execute a four-stage program using only its serialized files, the supplied wiring and the entropy bytes. -/
namespace VerifiedGate
open Lachesis Lachesis.Front
open AdvancedEncryption.ExpLUT.Practical
open AdvancedEncryption.ExpLUT.Practical.FinitePE
open AdvancedEncryption.ExpLUT.Practical.Correctness
open AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler
open scoped ENNReal
open ExpLUTSaved.Uniform
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

namespace FileDriver

def stage (bits : List Bool) : ProgramImage :=
  let d := Assembler.decode bits
  ⟨d.radius+1,d.gates.map compileGate⟩

def load (f : Listing.Files) : Bundle :=
  ⟨stage (f .setup), stage (f .keyGen), stage (f .enc), stage (f .dec)⟩

def budget (f : Listing.Files) : Entropy.Budget :=
  ⟨Listing.size f .setup,Listing.size f .keyGen,Listing.size f .enc⟩

/-- Use the coin and cell counts from the files themselves. The protocol
has no fourth coin slice, so a decoder requesting coins is rejected. -/
def install (m : Listing.Media) : Option (Entropy.Budget × Bundle) :=
  match Listing.read m with
  | none => none
  | some f =>
    if Listing.size f .dec = 0 then some (budget f, load f) else none

def process {M : Type → Type} [Monad M] (send : Packet → M Nat)
    (m : Listing.Media) (i : _root_.ExpLUT.Inputs) (raw : ByteArray) :
    M (Option _root_.ExpLUT.Transcript) :=
  match install m with
  | none => pure none
  | some (d,B) => Entropy.process send d B i raw

/-- Read one byte per bit from the four named files. The entropy stream
has eight bits per byte. Program bits and entropy have distinct formats. -/
def readFiles (paths : StageId → System.FilePath) : IO Listing.Media := do
  let a ← IO.FS.readBinFile (paths .setup)
  let k ← IO.FS.readBinFile (paths .keyGen)
  let e ← IO.FS.readBinFile (paths .enc)
  let d ← IO.FS.readBinFile (paths .dec)
  return fun j => match j with
    | .setup => a
    | .keyGen => k
    | .enc => e
    | .dec => d

def run (driver : System.FilePath) (paths : StageId → System.FilePath)
    (i : _root_.ExpLUT.Inputs) (raw : ByteArray) := do
  let files ← readFiles paths
  withDriver driver fun send => process send files i raw

theorem rejects {M : Type → Type} [Monad M] (send : Packet → M Nat)
    (m : Listing.Media) (i : _root_.ExpLUT.Inputs) (raw : ByteArray)
    (h : Listing.read m = none) : process send m i raw = pure none := by
  rw [process,install,h]

theorem malformed {M : Type → Type} [Monad M] (send : Packet → M Nat)
    (m : Listing.Media) (i : _root_.ExpLUT.Inputs) (raw : ByteArray)
    (h : ∀ f, m = Listing.put f → (∀ j, Listing.Canonical (f j)) → Listing.size f .dec ≠ 0) :
    process send m i raw = pure none := by
  cases e : Listing.read m with
  | none => exact rejects send m i raw e
  | some f =>
    obtain ⟨a,b⟩ := (Listing.read_iff m f).mp e
    simp only [process,install,e,h f a b,↓reduceIte]

variable {p : Params} {C : Core p} {f : Listing.Files}

theorem load_eq (h : Listing.Implements f C) : load f = bundle (Listing.decode h) := rfl

theorem budget_eq (h : Listing.Implements f C) : budget f = Entropy.budget C := by
  rw [budget,Listing.size,Listing.size,Listing.size,(h .setup).coins,
    (h .keyGen).coins,(h .enc).coins]
  rfl

theorem install_eq {m : Listing.Media} (l : Listing.read m = some f)
    (h : Listing.Implements f C) (d : C.dec.coinCount = 0) :
    install m = some (Entropy.budget C, bundle (Listing.decode h)) := by
  simp only [install,l,Listing.size,(h .dec).coins,select]
  rw [d,ite_eq_left rfl,budget_eq h,load_eq h]

theorem installed {M : Type → Type} [Monad M] (send : Packet → M Nat)
    (m : Listing.Media) (i : _root_.ExpLUT.Inputs) (raw : ByteArray)
    (l : Listing.read m = some f) (h : Listing.Implements f C) (d : C.dec.coinCount = 0) :
    process send m i raw =
      Entropy.process send (Entropy.budget C) (bundle (Listing.decode h)) i raw := by
  rw [process,install_eq l h d]

#print axioms malformed
#print axioms install_eq
#print axioms installed
end FileDriver

end VerifiedGate
