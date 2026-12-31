import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Cost
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Frame

/-!
# Unrolling the bounded acceptance test

The coin, image and Gram caches are fixed. At each step the network
replaces the vector, adds one dot product and contracts the remaining
tail. The final step has no continuation.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Cslib Transform PtxSym SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

variable {C : Context} {r : C.Input} {b w : ℕ} {pub : Public w} {t : Secret w}

set_option exponentiation.threshold 1024

variable {p : Generated.Coordinates w} {c : ComparisonCoin} {k fuel : ℕ}

noncomputable def tailAt (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) :=
  tailWord (Decision.word (leading b t p)) (rowBound (flatFin (rowX t)))

def roundOutput (b k fuel : ℕ) (a : Word C 352) (u : Word C 256)
    (coin : Word C 192) (later : Word C 1) :=
  let part := costWord b a
  decideRound k fuel (lower part) (upperBound part u) coin later

theorem roundOutput_eq (h : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (hd : leading b t p ≤ 64) (hk : k ≤ 224)
    {a : Word C 352} {u : Word C 256} {coin : Word C 192} {later : Word C 1}
    (ha : a.bits r = accumulated b t p k) (hu : (u.bits r).toNat = tailAt b t p k)
    (hc : (coin.bits r).toNat = c.val)
    (hn : ∀ n, fuel = n+1 → later.bits r = BitVec.ofBool (Decision.rounds
      (Decision.interval (flatFin (rowX t)) (Decision.shift b) p) c (k+1) n)) :
    (roundOutput b k fuel a u coin later).bits r = BitVec.ofBool (Decision.rounds
      (Decision.interval (flatFin (rowX t)) (Decision.shift b) p) c k fuel) := by
  have hr := rowBound_le h
  have hs := Decision.shift_le b
  have hw := coordinates_le h
  have hl := costWord_eq h hp ha hk (costAt_nonneg h hd hk)
  have hf := Decision.interval_fits hr hs hw (p := p) hd hk
  have he := Decision.interval_spec hr hs hw (p := p) hd hk
  exact decideRound_eq (bd := Decision.interval (flatFin (rowX t)) (Decision.shift b) p)
    (k := k) (lower_eq hl) (upperBound_eq hl hu hf.2.1) hc hf.2.2
    (he.1.trans he.2.1) hn

def refinements (b w : ℕ) : ℕ → ℕ → {C : Context} →
    Cache C w → Cache C w → VectorReg C 80 w → Word C 192 → U64 C →
    VectorReg C 264 w → Word C 352 → Word C 256 → Word C 1
  | 0, k, _, _, _, _, coin, _, _, a, u =>
    roundOutput b k 0 a u coin (.constant 1 0)
  | n+1, k, _, g, ga, v, coin, d, y, a, u =>
    roundOutput b k (n+1) a u coin
      (bind8 g ga v coin d (advanceVector g ga y) a (shrink u d) fun g ga v coin d z a u ↦
        bind8 g ga v coin d z (a.add (inner v z)) u fun g ga v coin d z a' u ↦
          refinements b w n (k+1) g ga v coin d z a' u)

theorem refinements_eq (h : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (hd : leading b t p ≤ 64) (hk : k+fuel ≤ 224)
    {g ga : Cache C w} {v : VectorReg C 80 w} {coin : Word C 192} {d : U64 C}
    {y : VectorReg C 264 w} {a : Word C 352} {u : Word C 256}
    (hg : g.bits r = tiles mainTable finProdFinEquiv (gramLimb 2013265921 t))
    (hg' : ga.bits r = tiles auxTable finProdFinEquiv (gramLimb 1811939329 t))
    (hv : v.bits r = vectorBits 80 ((flatFin (rowX t))ᵀ *ᵥ p))
    (hc : (coin.bits r).toNat = c.val) (hr : (d.bits r).toNat = rowBound (flatFin (rowX t)))
    (hy : y.bits r = iterationBits b t p k)
    (ha : a.bits r = accumulated b t p k) (hu : (u.bits r).toNat = tailAt b t p k) :
    (refinements b w fuel k g ga v coin d y a u).bits r = BitVec.ofBool (Decision.rounds
      (Decision.interval (flatFin (rowX t)) (Decision.shift b) p) c k fuel) := by
  induction fuel generalizing k C r with
  | zero =>
    rw [refinements]
    exact roundOutput_eq h hp hd hk ha hu hc (by intros; omega)
  | succ n ih =>
    rw [refinements]
    apply roundOutput_eq h hp hd (by omega) ha hu hc
    intro n' hn
    cases Nat.succ.inj hn
    have hz : (advanceVector g ga y).bits r = iterationBits b t p (k+1) :=
      nextVector_eq h hg hg' (k := k) hy (Lifting.image_bound h hp)
    have he : ((shrink u d).bits r).toNat = tailAt b t p (k+1) :=
      shrink_eq hu hr ((rowBound_le h).trans (by decide))
    apply bind8_eq
    intro D s x x' v' c' d' z a' u' hx hx' hv' hc' hr' hz' ha' hu'
    have hs := addSum_eq h hp (hv'.trans hv) (hz'.trans hz) (ha'.trans ha)
    apply bind8_eq
    intro E f i j l o q w' m e hi hj hl ho hq hw hm ht
    exact ih (k := k+1) (by omega) (hi.trans (hx.trans hg)) (hj.trans (hx'.trans hg'))
      (hl.trans (hv'.trans hv)) (by rw [ho, hc', hc]) (by rw [hq, hr', hr])
      (hw.trans (hz'.trans hz)) (hm.trans hs) (by rw [ht, hu', he])

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
