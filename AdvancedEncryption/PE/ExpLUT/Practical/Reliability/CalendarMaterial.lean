import PE.ExpLUT.Practical.Reliability.CalendarGather
import PE.ExpLUT.Practical.Reliability.CalendarPrepare

/-! Queued ternary, ciphertext error, trapdoor and tower-major public draws. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Queued
open CalendarTape.Uniform
set_option maxRecDepth 2500

variable (l : List Packet)

def secret : Option (Big calendar) :=
  Batch.indexed (Equiv.refl (Fin calendar.n))
    (fun i t => Uniform.secret (atWord l (i.val*128) t))
    (fun z => some (z : ZMod calendar.Q))

theorem secret_eq : secret l = Load.secretPoly l := by
  rw [secret,Batch.indexed_eq]
  exact Batch.apply_map _ _

def cutoff (M : ℕ) (cut : Option ℕ) (z : ℤ) : Option (ZMod M) :=
  if cut.any (fun a => decide (Cursor.outside a z)) then none else some z

def noiseDraw (j M : ℕ) (s : ℚ) (cut : Option ℕ) : Option (Poly calendar.n M) :=
  Batch.gaussian (Equiv.refl (Fin calendar.n)) (fun _ => Shape.noiseParams s)
    l (fun i => j+i.val*384) (cutoff M cut)

theorem noise_eq (j M : ℕ) (s : ℚ) (cut : Option ℕ) :
    noiseDraw l j M s cut = Load.errorPoly l j M s cut := by
  rw [noiseDraw,Batch.gaussian_eq]
  rfl

def residueDraw (j : ℕ) (basis : List ℕ) :=
  (Batch.indexed (finProdFinEquiv (m := basis.length) (n := calendar.n))
    (fun a t => (attempt (atWord l (j+(a.1.val*32768+a.2.val)*128) t)
      (UInt64.ofNat (basis.get a.1))).map UInt32.toNat) some).map Function.curry

theorem residue_eq (j : ℕ) (basis : List ℕ) :
    residueDraw l j basis =
      gather fun a : Fin basis.length => gather fun i : Fin calendar.n =>
        Load.residueAt l (j+(a.val*32768+i.val)*128) (basis.get a) := by
  rw [residueDraw,Batch.indexed_eq]
  have h (x : Option ℕ) : x.bind some = x := by cases x <;> rfl
  simp only [h]
  exact Batch.matrix (fun a : Fin basis.length => fun i : Fin calendar.n =>
    Load.residueAt l (j+(a.val*32768+i.val)*128) (basis.get a))

def publicDraw (j M : ℕ) (basis : List ℕ) : Option (Poly calendar.n M) := do
  let u ← residueDraw l j basis
  return fun i => ∑ a : Fin basis.length,
    let q := basis.get a
    let c := M/q
    ((c * ((c : ZMod q)⁻¹).val * u a i : ℕ) : ZMod M)

theorem public_eq (j M : ℕ) (basis : List ℕ) :
    publicDraw l j M basis = Load.publicPoly l j M basis := by
  rw [publicDraw,residue_eq]
  rfl

#print axioms secret_eq
#print axioms noise_eq
#print axioms public_eq
end Queued

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
