import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Lift

/-!
# Redundant radix digits

Extra draws use the same stream as the core. Each successful draw
subtracts one public power times its signed value from the residue.
The core then sees the corrected target.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open PtxSym Transform SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric Lanes
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

variable {C : Context} {r : C.Input} {N b n i k m : ℕ} {u : Cursor} {α : Type}

def removeDigit (b i : ℕ) (v : U64 C) (z : Word C 128) : U64 C :=
  let power := Word.lit (UInt64.ofNat ((b : ZMod 2013265921)^i).val)
  let digit := signedResidue 2013265921 (z.slice 0 64)
  Rns.subMod 2013265921 v (Rns.mulMod (modNormParams 2013265921) power digit)

theorem removeDigit_eq {v : U64 C} {x : ZMod 2013265921} {z : Word C 128} {j : ℤ}
    (hv : Holds r v x) (hz : z.bits r = BitVec.ofInt 128 j)
    (hj : |j| < 2^63) (b i : ℕ) :
    Holds r (removeDigit b i v z) (x - (b:ZMod 2013265921)^i * (j:ZMod 2013265921)) := by
  apply minus mainTable hv
  apply times mainTable (constant r _)
  have h := signedResidue_eq mainTable (z.slice 0 64) r
  rw [Word.bits_slice, hz, low_signed _ (by decide), signed64 hj] at h
  exact h

theorem extra_size (hb : 2 ≤ b) {j : ℤ}
    (hj : some j ∈ (@Geometric.proposal (Profile.G b) 0 (gadgetHalf b)
      (gadget_scale hb).ne).support) : |j| < 2^63 := by
  let := (gadget_scale hb).ne
  have h := proposal_support hj
  rw [sub_zero] at h
  have hg := G_le b
  rw [gadget_eq] at hg
  have hl : |(j:ℝ)| < 2^63 := by linarith
  exact_mod_cast hl

def expanded (b n N : ℕ) : (k : ℕ) → ℕ → {C : Context} →
    U64 C → Word C (65*N) → Result C (n+1+k)
  | 0, _, _, v, a => liftNext b n N v a
  | k+1, i, _, v, a =>
    let draw := seek (gadgetHalf b) (extraShape b) N (.constant 128 0) a
    continueWith draw v fun x z w ↦
      insertDigit (n+1) k (expanded b n N k (i+1) (removeDigit b i x z) w) z

theorem total_cons (b : ℕ) (x : ℤ) (y : ZV k) :
    Digits.total b (Fin.cons x y) = x + b * Digits.total b y := by
  unfold Digits.total
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.val_zero, pow_zero, one_mul, Fin.cons_succ, Fin.val_succ,
    pow_succ', mul_assoc]

variable (pr : Radix 2013265921 b n (Profile.G b) 0)

theorem expanded_eq (k i : ℕ) {v : U64 C} {x : ZMod 2013265921} {a : Word C (65*N)}
    (hv : Holds r v x) (ha : OnTape (a.bits r) u) (f : ZV (n+1+k) → α)
    (next : ZV k → Plan α (n+1))
    (rest : ∀ y, Script (1/2^18) (columnStep b n) (next y))
    (he : ∀ (y : ZV k) (c : Cursor), c.run (rest y) =
      c.run (lifting pr (x-(b:ZMod 2013265921)^i * (Digits.total b y:ZMod 2013265921))
        (fun s ↦ f (Fin.append s y)))) :
    Stores r (expanded b n N k i v a) f
      (u.run (batchScript (Source.extra b) (gadget_scale pr.base) (Double.PTX.extra_supported pr.base)
        (le_max_left _ _) k next rest)) := by
  induction k generalizing i C u x with
  | zero =>
    change Stores r (liftNext b n N v a) f (u.run (rest 0))
    rw [he]
    have h : (fun s : ZV (n+1) ↦ f (Fin.append s (0 : ZV 0))) = f := by
      funext y
      rw [Fin.append_right_nil _ _ rfl]
      rfl
    have hzero : Digits.total b (0:ZV 0) = 0 := by simp [Digits.total]
    rw [h, hzero, Int.cast_zero, mul_zero, sub_zero]
    exact liftNext_eq pr hv ha f
  | succ k ih =>
    rw [expanded]
    let tail := fun z : ℤ ↦ batchScript (Source.extra b) (gadget_scale pr.base)
      (Double.PTX.extra_supported pr.base) (le_max_left (stepWords (gadgetHalf b))
        (stepWords (liftHalf b n))) k (fun y ↦ next (Fin.cons z y)) (fun y ↦ rest (Fin.cons z y))
    have hh := seek_eq (gadget_scale pr.base) (extra_ready pr.base) (le_max_left _ _) tail
      (t := Word.constant 128 0) (by rw [Word.bits_constant]; rfl) ha N (ha.length rfl)
    apply hh.resume
    intro D s y j w z c hy hj hw hz
    refine Stores.insert (ih (i+1) (removeDigit_eq (hv.transport hy) hj (extra_size pr.base hz) b i)
      hw (fun y ↦ f (insertAfter (n+1) k z y)) _ _ ?_) hj
    intro ys d
    rw [he]
    apply congrArg₂ (fun x f ↦ d.run (lifting pr x f))
    · rw [total_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast, pow_succ]
      ring
    · funext y
      rw [insertAfter_append]

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
