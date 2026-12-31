import PE.ExpLUT.MP12.Trapdoor
import PE.ExpLUT.SimKeys

/-!
# The two trapdoor matrices of the games

* **The real keys**: on the support of `Setup`, `realX msk.T` is a trapdoor matrix of `M_F` for
  every `F` (`isTrap_realX_of_setupLaw`).
* **The keys of the reduction**: for the view `view2` programmed at the attribute `x`, the matrix
  `redX` (`simXFull` of `R̂_F = simKey … (progOf zr)`) is a trapdoor matrix of `M_F` for every
  unauthorized `F` (`F(x) = 1`, `isTrap_redX`).

Both satisfy the same equation `M_F X = I_W ⊗ g` (`IsTrap`), so a sampler whose output law depends
on `M_F`, the gadget and the public width only can be run with either.
-/

namespace AdvancedCryptography.ExpLUT.MP12

open SigabaNeo.Lattices Matrix

variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R] {S : Setting R} {Wb J Pos : Type}
  [Fintype Wb] [DecidableEq Wb] [Fintype J] [DecidableEq J] [Fintype Pos] [DecidableEq Pos]
  (M : HelperMap S J)

omit [DecidableEq R] in
/-- **The real trapdoor matrix on the support of `Setup`.** -/
theorem isTrap_realX_of_setupLaw {χT : PMF R} {v : MPK S Wb J Pos × MSK S Wb J Pos}
    (hv : v ∈ (setupLaw S Wb J Pos χT).support) (F : BP Pos) :
    IsTrap M v.1 F (realX v.2.T) :=
  isTrap_realX M v.1 F v.2.T (mem_support_setupLaw hv).2.1

variable (w : ℕ)

/-- **The trapdoor matrix of the reduction**: Lemma 11's `X` for the view `view2` and the
programming `zr`, on all the columns of `M_F`. -/
def redX (P : PubData S Wb J) (x : Pos → ℕ) (zr : PrI S Pos → Wb → Bool) (core : Core S Wb J)
    (fl : FloodV S Pos) (F : BP Pos) : Matrix (KCol Wb J S.τ S.E.W) (ZIdx S.τ S.E.W) R :=
  simXFull M (h1Of (view2 M w P x zr core fl).1) (keyPK M (view2 M w P x zr core fl).1 F)
    (simKey M (view2 M w P x zr core fl).1 F (view2 M w P x zr core fl).2 x (progOf zr))

omit [Fintype R] [DecidableEq R] [DecidableEq Wb] [Fintype Pos] [DecidableEq Pos] in
/-- **The reduction's matrix is a trapdoor** for every unauthorized `F` (`F(x) = 1`, `x` the
programmed attribute). -/
theorem isTrap_redX (h8 : Lemma8 S) (F : BP Pos) (hF : F.WF S.E.W) (hw : F.w = w)
    (P : PubData S Wb J) (x : Pos → ℕ) (hx : ∀ t, x t < F.nsym) (hFx : F.eval x = 1)
    (zr : PrI S Pos → Wb → Bool) (core : Core S Wb J) (fl : FloodV S Pos) :
    IsTrap M (view2 M w P x zr core fl).1 F (redX M w P x zr core fl F) := by
  subst hw
  have hP := programmed_view2 M F.w P x zr core fl
  have hS := corollary1 M h8 F hF hx hP
  rw [hFx, Nat.cast_one] at hS
  exact isTrap_simXFull M _ F hS

end AdvancedCryptography.ExpLUT.MP12
