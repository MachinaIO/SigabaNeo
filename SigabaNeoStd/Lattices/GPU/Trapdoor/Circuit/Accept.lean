import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Prepared

/-!
# Acceptance of one white proposal

Only the first term is needed to detect saturation. The initial tail
uses twice the row bound. All subsequent steps use the bound itself.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Cslib Transform PtxSym SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

variable {C : Context} {r : C.Input} {b w : ℕ} {pub : Public w} {t : Secret w}

variable {p : Generated.Coordinates w} {c : ComparisonCoin}
  {z : Prepared C w} {v : VectorReg C 80 w} {y : VectorReg C 264 w}
  {a : Word C 352} {coin : Word C 192}

def acceptTest (b : ℕ) (z : Prepared C w) (v : VectorReg C 80 w) (coin : Word C 192)
    (y : VectorReg C 264 w) (a : Word C 352) : Word C 1 :=
  let d := highPart z
  let f := costWord b a
  Word.choose (f.lt (.constant 256 (64 * 2^224)))
    (refinements b w 224 0 (highPart (lowPart z)) (lowPart (lowPart z))
      v coin d y a (shrink f (d.add d))) (.constant 1 0)

theorem acceptTest_eq (h : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (hz : z.bits r = preparedBits t) (hv : v.bits r = vectorBits 80 ((flatFin (rowX t))ᵀ *ᵥ p))
    (hc : (coin.bits r).toNat = c.val)
    (hy : y.bits r = iterationBits b t p 0) (ha : a.bits r = accumulated b t p 0) :
    (acceptTest b z v coin y a).bits r =
      BitVec.ofBool (Decision.accept (flatFin (rowX t)) (Decision.shift b) p c) := by
  have hf := firstWord_eq h hp ha
  have hr := preparedBound h hz
  have hg := highPart_eq (lowPart_eq hz)
  have hg' := lowPart_eq (lowPart_eq hz)
  have hh := rowBound_le h
  have hd : (((highPart z).add (highPart z)).bits r).toNat = 2 * rowBound (flatFin (rowX t)) := by
    rw [Word.bits_add, BitVec.toNat_add, hr, two_mul, Nat.mod_eq_of_lt (by omega)]
  have hu : ((shrink (costWord b a) ((highPart z).add (highPart z))).bits r).toNat =
      tailAt b t p 0 := shrink_eq hf hd (by omega)
  simp only [acceptTest, Word.bits_choose, Word.test_lt, hf, Word.bits_constant, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 64 * 2^224 < 2^256), decide_eq_true_eq]
  change _ = BitVec.ofBool (Decision.choose (Decision.word (leading b t p))
    (Decision.interval (flatFin (rowX t)) (Decision.shift b) p) c)
  rw [Decision.choose]
  split
  · rename_i hl
    rw [ite_eq_right (not_le.mpr hl)]
    exact refinements_eq h hp (leading_le t p hl) (by decide) hg hg' hv hc hr hy ha hu
  · rename_i hl
    rw [ite_eq_left (not_lt.mp hl)]
    rfl

def acceptImage (b : ℕ) (z : Prepared C w) (v : VectorReg C 80 w)
    (coin : Word C 192) : Word C 1 :=
  bind4 z v coin (initialVector b v) fun z v coin y ↦
    bind4 z v y (coin.cat (inner v y)) fun z v y pair ↦
      acceptTest b z v (highPart pair) y (lowPart pair)

theorem acceptImage_eq (h : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (hz : z.bits r = preparedBits t) (hv : v.bits r = vectorBits 80 ((flatFin (rowX t))ᵀ *ᵥ p))
    (hc : (coin.bits r).toNat = c.val) :
    (acceptImage b z v coin).bits r =
      BitVec.ofBool (Decision.accept (flatFin (rowX t)) (Decision.shift b) p c) := by
  have hy : (initialVector b v).bits r = iterationBits b t p 0 :=
    initialVector_eq hv (Lifting.image_bound h hp)
  unfold acceptImage
  apply bind4_eq
  intro D s d v' a u hd hv' ha hu
  have hs := startSum_eq h hp (hv'.trans hv) (hu.trans hy)
  apply bind4_eq
  intro E f e x y pair he hx hy' hpair
  rw [Word.bits_cat, ha, hs] at hpair
  exact acceptTest_eq h hp (he.trans (hd.trans hz)) (hx.trans (hv'.trans hv))
    (by rw [highPart_eq hpair, hc]) (hy'.trans (hu.trans hy)) (lowPart_eq hpair)

def acceptProposal (b : ℕ) (key aux : Tiles C (w*136)) (z : Prepared C w)
    (x : Rows C (136+w)) (coin : Word C 192) :=
  z.shareThree (proposalImage b key aux x) coin fun z v a ↦ acceptImage b z v a

theorem acceptProposal_eq (h : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    {key aux : Tiles C (w*136)} {x : Rows C (136+w)} (hk : key.bits r = secretBits t)
    (hd : aux.bits r = tiles auxTable finProdFinEquiv (keyLimb 1811939329 t))
    (hz : z.bits r = preparedBits t) (hx : x.bits r = rowBits finSumFinEquiv p)
    (hc : (coin.bits r).toNat = c.val) :
    (acceptProposal b key aux z x coin).bits r =
      BitVec.ofBool (Decision.accept (flatFin (rowX t)) (Decision.shift b) p c) := by
  unfold acceptProposal
  apply Word.shareThree_eq
  intro D s u v a hu hv ha
  exact acceptImage_eq h hp (hu.trans hz) (hv.trans (proposalImage_eq h hk hd hx hp))
    (by rw [ha, hc])

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
