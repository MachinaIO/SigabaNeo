import PE.ExpLUT.Practical.Reliability.CalendarCursor
import PE.ExpLUT.Practical.Reliability.CalendarShape

/-! Public, secret, trapdoor and ciphertext polynomial draws from independent slices in the store. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Load
open CalendarTape.Uniform

/-- Each limb of a public draw has a private segment of 128 words.
The last CRT step specifies its coefficient interpretation. -/
def residueAt (l : List Packet) (j q : ℕ) :=
  (List.range 128).findSome? fun i => (attempt (atWord l j i) (UInt64.ofNat q)).map UInt32.toNat

theorem residueAt_eq (l : List Packet) (j q : ℕ) (h : j+128 ≤ l.length) (hq : Good q) :
    residueAt l j q = bounded (tape l) (j*64) q := by
  have e : (UInt64.ofNat q).toNat = q := Nat.mod_eq_of_lt (by have := hq.2.1;omega)
  exact (Uniform.indexed l j h (UInt64.ofNat q) (e.symm ▸ hq)).trans
    (congrArg (bounded _ _) e)

def publicPoly (l : List Packet) (j M : ℕ) (basis : List ℕ) : Option (Poly calendar.n M) := do
  let u ← gather fun a : Fin basis.length =>
    gather fun i : Fin calendar.n =>
      residueAt l (j+(a.val*32768+i.val)*128) (basis.get a)
  return fun i => ∑ a : Fin basis.length,
    let q := basis.get a
    let c := M/q
    ((c * ((c : ZMod q)⁻¹).val * u a i : ℕ) : ZMod M)

theorem public_eq (l : List Packet) (j M : ℕ) (basis : List ℕ)
    (h : j+basis.length*32768*128 ≤ l.length) (hq : ∀ q ∈ basis, Good q) :
    publicPoly l j M basis = rns calendar.n M basis (tape l) (j*64) := by
  have H (a : Fin basis.length) (i : Fin calendar.n) :
      residueAt l (j+(a.val*32768+i.val)*128) (basis.get a) =
      bounded (tape l) (j*64+(a.val*calendar.n+i.val)*ub) (basis.get a) := by
    have ha := a.isLt
    have hi : i.val < 32768 := i.isLt
    rw [residueAt_eq _ _ _ (by omega) (hq _ (List.get_mem _ _)),
      show ub = 128*64 by rfl, Nat.add_mul, Nat.mul_assoc]
    rfl
  simp only [publicPoly,rns,H]

def errorPoly (l : List Packet) (j M : ℕ) (s : ℚ) (cut : Option ℕ) : Option (Poly calendar.n M) :=
  gather fun i : Fin calendar.n => do
    let z ← Lookup.read (Shape.noiseParams s) l (j+i.val*384) 128
    if cut.any (fun a => decide (Cursor.outside a z)) then none else some (z : ZMod M)

theorem error_eq (l : List Packet) (j M : ℕ) (s : ℚ) (cut : Option ℕ)
    (hs : s = calendar.sigmaT ∨ s = calendar.sigmaChi) (h : j+noise ≤ l.length) :
    errorPoly l j M s cut = noisePoly factors calendar.n M s cut (tape l) (j*64) := by
  have hn : s ≠ 0 := by rcases hs with rfl|rfl <;> norm_num [calendar,trapdoorStdDev]
  rw [errorPoly,noisePoly,ite_eq_right hn]
  refine congrArg gather ?_
  funext i
  have hi : i.val < 32768 := i.isLt
  change j+32768*384 ≤ l.length at h
  have he : (j+i.val*384)*64 = j*64+i.val*db := by rw [show db = 384*64 by rfl,Nat.add_mul,Nat.mul_assoc]
  rw [Lookup.gaussian _ (Shape.noise_size hs) rfl _ _ (by omega),he]
  simp only [Shape.noiseParams, Cursor.outside_iff]

def secretPoly (l : List Packet) : Option (Big calendar) :=
  gather fun i : Fin calendar.n =>
    ((List.range 128).findSome? fun t => secret (atWord l (i.val*128) t)).map Int.cast

theorem secret_eq (l : List Packet) (h : errors ≤ l.length) :
    secretPoly l = gather (fun i : Fin calendar.n => do
      let u ← bounded (tape l) (i.val*ub) 3
      return (u : ZMod calendar.Q)-1) := by
  refine congrArg gather ?_
  funext i
  have hi : i.val < 32768 := i.isLt
  change 32768*128 ≤ l.length at h
  rw [ternary _ _ (by omega),Nat.mul_assoc,show 128*64=ub by rfl]
  cases bounded (tape l) (i.val*ub) 3 <;> simp

#print axioms public_eq
#print axioms error_eq
#print axioms secret_eq
end Load

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
