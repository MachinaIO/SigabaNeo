import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Rows

/-!
# Final addition of the Gaussian preimage

The lower block reads the signed gadget digits directly. Only the
upper block needs matrix products. The base and digit count determine
at circuit construction whether the auxiliary product is present.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open Cslib Transform SigabaNeo.Lattices.Trapdoor.MP12 Profile
open SigabaNeo.Fixed.Unsigned (Word Context blockAt)
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

abbrev DigitVector (w : ℕ) := ZV (flatRows (Fin w) 1024)
variable {C : Context} {p n w b : ℕ} {r : C.Input} {t : Secret w} {z : DigitVector w}

section Limb

variable [Fact p.Prime] (tab : Table p)

def upper (v : Tiles C (w*136)) (y : Rows C w) : Tiles C 136 :=
  v.share (rowTransforms (.refl _) tab y) fun a d ↦
    tabulate 136 fun i ↦ inverseTile tab
      (productTile p w (fun j ↦ select finProdFinEquiv a (j,i)) (select (.refl _) d))

noncomputable def upperBits (p : ℕ) (t : Secret w) (z : DigitVector w) :=
  arrayBits 136 fun i ↦ coefficients (∑ j, keyLimb p t (j,i) * readMod p z j)

theorem upper_eq {v : Tiles C (w*136)} {y : Rows C w}
    (hv : v.bits r = tiles tab finProdFinEquiv (keyLimb p t))
    (hy : y.bits r = rowBits (.refl _) z) (hz : ∀ i, |z i| < 2^63) :
    (upper tab v y).bits r = upperBits (p := p) t z := by
  unfold upper
  apply Word.share_eq
  intro D s a d ha hd
  have he := hd.trans (rowTransforms_eq _ tab hy hz)
  apply tabulate_eq
  intro i
  apply inverseTile_eq
  exact productTile_eq tab (fun j ↦ selected tab _ (ha.trans hv) (j,i)) (selected tab _ he)

theorem upper_at (hw : w ≤ 196) {v : Tiles C 136} (hv : v.bits r = upperBits (p := p) t z)
    (i : Fin 136) (j : Fin 1024) :
    let x := tab.correctLimb (fun k ↦ t k i) (asPolys z) j
    (readDword (select (.refl _) v i) j).bits r = BitVec.ofNat 64 x ∧ x < p := by
  have he : (select (.refl _) v i).bits r =
      coefficients (∑ k, keyLimb p t (k,i) * readMod p z k) := by
    rw [select, Word.bits_slice, hv, upperBits]
    exact arrayBits_at _ i
  simp only [Table.correctLimb, tab.combine_eq hw, add_zero]
  exact ⟨(coefficient_at tab he j).bits, ZMod.val_lt _⟩

end Limb

def correction (b : ℕ) (key aux : Tiles C (w*136)) (y : Rows C w) : Rows C (136+w) :=
  let lo := upper mainTable key y
  let hi := if Recovery.corrections b w = 1 then Word.constant _ 0 else upper auxTable aux y
  lo.shareThree hi y fun l h z ↦ buildRows finSumFinEquiv fun i j ↦
    match i with
    | .inl k => finish b w (readDword (select (.refl _) l k) j)
        (readDword (select (.refl _) h k) j)
    | .inr k => atRow (.refl _) z k j

theorem correction_eq (b : ℕ) (hw : w ≤ 60) {v aux : Tiles C (w*136)} {y : Rows C w}
    (hv : v.bits r = secretBits t)
    (ha : aux.bits r = tiles auxTable finProdFinEquiv (keyLimb 1811939329 t))
    (hy : y.bits r = rowBits (.refl _) z) (hz : ∀ i, |z i| < 2^63) :
    (correction b v aux y).bits r = rowBits finSumFinEquiv (Recovery.outputCorrection b t z) := by
  unfold correction
  apply Word.shareThree_eq
  intro D s l h d hl hh hd
  apply buildRows_eq
  intro i j
  have hm : w ≤ 196 := hw.trans (by decide)
  cases i with
  | inr k =>
    simp only [Recovery.outputCorrection, coord, Equiv.symm_apply_apply]
    exact atRow_eq _ (hd.trans hy) k j
  | inl k =>
    simp only [Recovery.outputCorrection, coord, Equiv.symm_apply_apply]
    have h₀ := upper_at mainTable hm (hl.trans (upper_eq mainTable hv hy hz)) k j
    by_cases h1 : Recovery.corrections b w = 1
    · have he := finish_eq (r := s) b w h₀.2 (by decide : 0 < Recovery.aux)
        h₀.1 (Word.bits_constant s 64 0)
      simpa only [finish, Recovery.finish, h1, ↓reduceIte] using he
    · rw [ite_eq_right h1] at hh
      have h₁ := upper_at auxTable hm (hh.trans (upper_eq auxTable ha hy hz)) k j
      exact finish_eq b w h₀.2 h₁.2 h₀.1 h₁.1

def sumRows (x y : Rows C n) : Rows C n :=
  x.share y fun a d ↦ buildRows (.refl _) fun i j ↦
    (atRow (.refl _) a i j).add (atRow (.refl _) d i j)

theorem sumRows_eq {ι : Type} [Fintype ι] (e : ι ≃ Fin n) {a d : Rows C n}
    {x y : ZV (flatRows ι 1024)} (ha : a.bits r = rowBits e x) (hd : d.bits r = rowBits e y) :
    (sumRows a d).bits r = rowBits e (x+y) := by
  unfold sumRows
  apply Word.share_eq
  intro D s u v hu hv
  apply tabulate_eq
  intro k
  let ij := finProdFinEquiv.symm k
  let i := e.symm ij.1
  have hh (z : Rows D n) : atRow (.refl _) z ij.1 ij.2 = atRow e z i ij.2 := by
    rw [atRow, atRow, show e i = ij.1 from e.apply_symm_apply _]
    rfl
  change ((atRow (.refl _) u ij.1 ij.2).add (atRow (.refl _) v ij.1 ij.2)).bits s = _
  rw [Word.bits_add, hh, hh, atRow_eq e (hu.trans ha), atRow_eq e (hv.trans hd),
    ← BitVec.ofInt_add]
  rfl

theorem digit_fits (b : ℕ) (hz : ∀ j, |(z j : ℝ)| ≤ 64 * G b) (j) : |z j| < 2^63 := by
  have h : |(z j : ℝ)| < 2^63 :=
    (hz j).trans_lt ((mul_le_mul_of_nonneg_left (Geometric.G_le b) (by norm_num : (0:ℝ) ≤ 64)).trans_lt
      (by norm_num))
  exact_mod_cast h

theorem finishRows_eq {a : Public w} (h : Generated b a t) {v aux : Tiles C (w*136)}
    {u : Rows C (136+w)} {y : Rows C w} {x : Generated.Coordinates w}
    (hv : v.bits r = secretBits t)
    (ha : aux.bits r = tiles auxTable finProdFinEquiv (keyLimb 1811939329 t))
    (hu : u.bits r = rowBits finSumFinEquiv x) (hy : y.bits r = rowBits (.refl _) z)
    (hz : ∀ j, |(z j : ℝ)| ≤ 64 * G b) :
    (sumRows u (correction b v aux y)).bits r =
      rowBits finSumFinEquiv (x + flatFin (rowX t) *ᵥ z) := by
  rw [← Recovery.outputCorrection_eq h hz]
  exact sumRows_eq _ hu (correction_eq b h.digits hv ha hy (digit_fits b hz))

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
