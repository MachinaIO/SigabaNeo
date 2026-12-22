import PE.ExpLUT.Practical.CircuitUniformPatch

/-! Spectral roots are an actual variable input of the generator.
Coordinates are signed Q64 integers, encoded as pairs of nonnegative
parts. No table of possible assignments is enumerated. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Param
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet
open FixedPoint SpectralSampler PreimageSampling
open ExpLUTSaved.KeyNet (Static Limits WideEnough raw raw_decode height assembled)
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {p : Params} {J : InputData p}
variable {S : Type} {G H : Ctx S} {k m n u v : ℕ}

structure Rotation (J : InputData p) where
  point : Fin p.n → Fin p.n → ℤ × ℤ
  fits : ∀ j i, max (point j i).1.natAbs.size (point j i).2.natAbs.size ≤ J.data.bits

namespace Rotation
variable (a : Rotation J)

noncomputable def profile (a : Rotation J) : Profile p :=
  {J.profile with roots := fun j i => Tables.value (a.point j i)}

def given (J : InputData p) : Rotation J :=
  ⟨J.data.roots,by
    intro j i
    have h : max (J.data.roots j i).1.natAbs.size (J.data.roots j i).2.natAbs.size ≤
        J.data.rotBits :=
      (Finset.le_sup (f := fun i => max (J.data.roots j i).1.natAbs.size
        (J.data.roots j i).2.natAbs.size) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun j => Finset.univ.sup fun i =>
          max (J.data.roots j i).1.natAbs.size (J.data.roots j i).2.natAbs.size) (Finset.mem_univ j))
    unfold Data.bits
    omega⟩

@[simp] theorem profile_given : (given J).profile = J.profile := by
  have e : (fun j i => Tables.value ((given J).point j i)) = J.profile.roots := by
    funext j i
    exact Complex.ext (J.cert.re j i) (J.cert.im j i)
  unfold profile
  rw [e]

theorem restore (L : Static J.profile k) (h : J.data.bits ≤ k) : Static a.profile k := by
  refine ⟨L.precision,L.grid,?_,L.one,L.modulus,L.seed,L.coeff,?_,L.sigma,L.rounding,L.digit⟩
  · exact fun j i => ⟨⟨(a.point j i).1,rfl⟩,⟨(a.point j i).2,rfl⟩⟩
  · intro j i
    simp only [profile,Tables.value,height,raw_decode]
    exact (a.fits j i).trans h

variable {f : BlockSampler.Factors}
theorem limits (h : FinitePE.Fits p) (z : BlockSampler.Initialized J.profile f) :
    Limits a.profile J.data.precision := by
  have lo := ExpLUTSaved.KeyNet.staticEnough z J.cert.roots J.cert.bits.ge
  refine ⟨a.restore (widths h z).1.toStatic (Nat.le_add_right _ _),?_⟩
  exact fun T j => (ExpLUTSaved.KeyNet.publicPeak h (a.restore lo le_rfl) T j).trans
    (Nat.le_add_left _ _)

def count (J : InputData p) := (p.n*p.n)*(2*(2*J.data.bits))

def coord (j i : Fin p.n) (part : Fin 2) : ℤ :=
  if part.val = 0 then (a.point j i).1 else (a.point j i).2

def word (j i : Fin p.n) (part side : Fin 2) : ℕ :=
  if side.val = 0 then (a.coord j i part).toNat else (-(a.coord j i part)).toNat

def pos (J : InputData p) (j i : Fin p.n) (part side : Fin 2) (l : Fin J.data.bits) :
    Fin (count J) :=
  finProdFinEquiv (finProdFinEquiv (j,i),finProdFinEquiv (part,finProdFinEquiv (side,l)))

def wire : Pins (Rotation J) (count J) := fun a t =>
  let (x,b) := (finProdFinEquiv (m := p.n*p.n) (n := 2*(2*J.data.bits))).symm t
  let (j,i) := (finProdFinEquiv (m := p.n) (n := p.n)).symm x
  let (u,c) := (finProdFinEquiv (m := 2) (n := 2*J.data.bits)).symm b
  let (v,l) := (finProdFinEquiv (m := 2) (n := J.data.bits)).symm c
  (a.word j i u v).testBit l.val

theorem wire_pos (j i : Fin p.n) (part side : Fin 2) (l : Fin J.data.bits) :
    wire a (pos J j i part side l) = (a.word j i part side).testBit l.val := by
  simp [wire,pos]

theorem bounded (j i : Fin p.n) (part : Fin 2) :
    (a.coord j i part).natAbs < 2^J.data.bits := by
  apply Nat.size_le.mp
  unfold coord
  split
  · exact (max_le_iff.mp (a.fits j i)).1
  · exact (max_le_iff.mp (a.fits j i)).2

theorem small (j i : Fin p.n) (part side : Fin 2) :
    a.word j i part side < 2^J.data.bits := by
  have := a.bounded j i part
  unfold word
  split <;> omega

end Rotation

variable {R : S → Rotation J}
def Spectrum (k : ℕ) (G : Ctx S) (R : S → Rotation J) :=
  ∀ j i, C k G (fun t => (R t).profile.roots j i)

def Spectrum.inc (w : Spectrum k G R) (e : G ≼ₛ H) : Spectrum k H R :=
  fun j i => sc e (w j i)

def rootW (l : J.data.bits ≤ k) {g : S → Rotation J}
    (w : ∀ i, Known G (fun t => Rotation.wire (g t) i)) : Spectrum k G g := by
  intro j i
  have word (a b : Fin 2) : Word G (fun t => (g t).word j i a b) := by
    intro d
    by_cases h : d < J.data.bits
    · simpa only [Rotation.wire_pos] using w (Rotation.pos J j i a b ⟨d,h⟩)
    · have e (t : S) := Nat.testBit_eq_false_of_lt (((g t).small j i a b).trans_le
        (Nat.pow_le_pow_right (by decide) (not_lt.mp h)))
      simp only [e]
      exact kc false
  have part (a : Fin 2) : RealW k G (fun t => decode 64 ((g t).coord j i a)) :=
    ⟨_,⟨word a 0,word a 1,fun t => ((g t).bounded j i a).trans_le
      (Nat.pow_le_pow_right (by decide) l)⟩,fun _ => rfl⟩
  exact ⟨part 0,part 1⟩

end ExpLUTSaved.Uniform.Param
