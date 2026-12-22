import ExpLUT.InitRingSetup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-! Finite setup arithmetic at degree 16 and radix 1024. This file
specializes the rotMatrix, right, down and first-row lift formulas,
without importing the separate 4.36 project or its probability layer. -/

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Compact16
open Fourier
variable {a : Tables} {l m q i t j : Nat}

/-- The rotMatrix multiplication at coefficient j. -/
def rotateSum (x y : Nat → ZMod q) (j : Nat) : ZMod q :=
  ∑ k : Fin 16, (if k.val ≤ j then x (j-k.val) else -x (16+j-k.val))*y k.val

theorem fold_sign (x y : Vec (ZMod q)) (hj : j < 16) :
    schoolbook x y j = rotateSum x y j := by
  unfold rotateSum
  rw [Fin.sum_univ_eq_sum_range (fun k => (if k ≤ j then x (j-k) else -x (16+j-k))*y k) 16]
  rw [schoolbook,memo_eq,Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h := Finset.mem_range.mp hk
  by_cases br : k ≤ j
  · rw [Finset.sum_eq_single_of_mem (j-k) (Finset.mem_range.mpr (by omega))]
    · rw [ite_eq_left (by omega),ite_eq_left br,sign,ite_eq_left (by omega),mul_one]
    intro i hi ne
    have := Finset.mem_range.mp hi
    rw [ite_eq_right (by omega)]
  · rw [Finset.sum_eq_single_of_mem (16+j-k) (Finset.mem_range.mpr (by omega))]
    · rw [ite_eq_left (by omega),ite_eq_right br,sign,ite_eq_right (by omega)];ring
    intro i hi ne
    have := Finset.mem_range.mp hi
    rw [ite_eq_right (by omega)]

def smallMod (a : Tables) (l : Nat) := ((List.range l).map a.q).prod

structure CRT (a : Tables) (l : Nat) : Prop where
  size : ∀ t < 2*l, 0 < a.q t
  nonzero : 0 < smallMod a l
  aux : 0 < a.aux l
  low : ∀ t < l, a.q t ∣ smallMod a l
  high : ∀ t < 2*l, l ≤ t → a.q t ∣ a.aux l
  unit : ∀ t < l, Nat.Coprime (smallMod a l / a.q t) (a.q t)
  other : ∀ t < l, ∀ d < l, d ≠ t → a.q t ∣ smallMod a l / a.q d

def weight (a : Tables) (l k : Nat) :=
  let m := a.q (k/3)
  let c := smallMod a l / m
  c*((c : ZMod m)⁻¹).val * 1024^(k%3) % smallMod a l

def proj {d q : Nat} (h : d ∣ q) := ZMod.castHom h (ZMod d)

theorem residue {q n : Nat} (h : n ∣ q) (x : ZMod q) (hp : 0 < q) :
    proj h x = (x.val : ZMod n) := by
  let _ : NeZero q := ⟨hp.ne'⟩
  exact (ZMod.castHom_apply x).trans (ZMod.cast_eq_val x)

theorem weight_at (h : CRT a l) (ht : t < l) (k : Nat) (hk : k < 3*l) :
    proj (h.low _ ht) (weight a l k : ZMod (smallMod a l)) =
      if k/3 = t then 2^(10*(k%3)) else 0 := by
  have hq := h.size t (by omega)
  let _ : NeZero (a.q t) := ⟨hq.ne'⟩
  unfold weight;dsimp only
  rw [ZMod.natCast_mod,map_natCast,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  split
  next he =>
    rw [he,ZMod.natCast_zmod_val,ZMod.coe_mul_inv_eq_one _ (h.unit t ht),one_mul,pow_mul]
    norm_num
  next he =>
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (h.other t ht (k/3) (by omega) he),zero_mul,zero_mul]

structure Columns (a : Tables) (l : Nat) where
  left : Nat → Nat → ZMod (smallMod a l)
  raw : Nat → Nat → ZMod (a.aux l * smallMod a l)

def column (a : Tables) (l m : Nat) (c : Columns a l) (r : Raw) (i j : Nat) : ZMod (smallMod a l) :=
  if i < m then c.left i j else
    (if j = 0 then (weight a l (i-m) : ZMod (smallMod a l)) else 0) -
      ∑ k : Fin m, rotateSum (c.left k.val) (fun v => (r.trap k.val (i-m) v : ZMod (smallMod a l))) j

def published (a : Tables) (l m : Nat) (c : Columns a l) (r : Raw) (i j : Nat) :=
  let u := c.raw i j
  let d : ZMod (smallMod a l) := ((u.val + a.aux l / 2) / a.aux l : Nat)
  u + (a.aux l : ZMod (a.aux l * smallMod a l)) * ((column a l m c r i j - d).val : Nat)

structure Source (a : Tables) (l m : Nat) (c : Columns a l) (r : Raw) : Prop where
  left : ∀ k < m, ∀ t < l, ∀ j < 16,
    (r.left k t j : ZMod (a.q t)) = ((c.left k j).val : ZMod (a.q t))
  raw : ∀ i < m+3*l, ∀ j < 16, Represents a l (r.anchor i) j (c.raw i j).val

variable {c : Columns a l} {r : Raw}

theorem right_at (h : CRT a l) (rep : Source a l m c r) (ht : t < l)
    (hi : i < m+3*l) (hj : j < 16) :
    proj (h.low _ ht) (column a l m c r i j) = trapColumn a r m i t j := by
  unfold column trapColumn
  split
  next hlt => rw [residue _ _ h.nonzero,rep.left _ hlt t ht j hj]
  next hge =>
    rw [map_sub,map_sum]
    congr 1
    · split
      next hz => rw [weight_at h ht _ (by omega)];simp [hz]
      next hz => rw [map_zero];simp [hz]
    rw [← Fin.sum_univ_eq_sum_range (fun k => inner a r t (i-m) k j) m]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold Fourier.inner
    rw [fold_sign _ _ hj,rotateSum,rotateSum,map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul,map_intCast]
    simp only [liftVec,trapPoly,memo_eq]
    have hv := v.isLt
    split
    · rw [residue _ _ h.nonzero,rep.left _ k.isLt t ht _ (by omega)]
    rw [map_neg,residue _ _ h.nonzero,rep.left _ k.isLt t ht _ (by omega)]

theorem divided (d v : Nat) :
    (nearest d v : ZMod q) = (((v+d/2)/d : Nat) : ZMod q) := by
  have h : nearest d v = (((v+d/2)/d : Nat) : Int) := by
    simp only [nearest,Int.natCast_ediv,Int.natCast_add,Nat.cast_ofNat]
  rw [h,Int.cast_natCast]

theorem published_at (h : CRT a l) (rep : Source a l m c r)
    (hi : i < m+3*l) (ht : t < 2*l) (hj : j < 16) :
    ((published a l m c r i j).val : ZMod (a.q t)) =
      formula a l m r i t j (c.raw i j).val := by
  have hp := Nat.mul_pos h.aux h.nonzero
  have hd : a.q t ∣ a.aux l * smallMod a l := by
    by_cases p : t < l
    · exact dvd_mul_of_dvd_right (h.low _ p) _
    exact dvd_mul_of_dvd_left (h.high _ ht (by omega)) _
  rw [← residue hd _ hp]
  unfold published formula
  dsimp only
  rw [map_add,map_mul,map_natCast,map_natCast,residue hd _ hp,Int.cast_natCast]
  split
  next low =>
    rw [← residue (h.low _ low) _ h.nonzero,map_sub,right_at h rep low hi hj,map_natCast,divided]
  next high =>
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (h.high _ ht (by omega)),zero_mul,add_zero]

end Compact16
open Compact16 Fourier Replay LachesisReplayLink

def FiniteSetup (g : Launch) (u : Bytes) (a : Tables) (c : Compact16.Columns a g.a.L) (r : Raw) :=
  ∀ i < g.a.rows+3*g.a.L, ∀ t < 2*g.a.L, ∀ j < 16,
    let x := (Compact16.published a g.a.L g.a.rows c r i j).val % a.q t
    x < a.q t ∧ g.At u i (g.p.pk+i*Layout.poly g.a.L+Layout.index t j) x

theorem whole_to_finite {g : Launch} {u : Bytes} {a : Tables} {r : Raw}
    {c : Compact16.Columns a g.a.L} (h : CRT a g.a.L) (rep : Source a g.a.L g.a.rows c r)
    (whole : WholeSetup g u a r) : FiniteSetup g u a c r := by
  intro i hi t ht j hj
  have w := whole i hi t ht j hj _ (rep.raw i hi j hj)
  dsimp only at w
  rw [← published_at h rep hi ht hj,ZMod.val_natCast] at w
  exact w
end ExpLUT.InitPTX.Ring
