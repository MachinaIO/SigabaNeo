import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Tiles

/-!
# Inverse transform and row products in the NAND sampler

Each pair of children is bound once. Both outputs of a butterfly use
the same twiddle product. The final level uses one public constant per
coefficient for the inverse degree and the untwist together.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Lattices.NTT
open Cslib PtxSym Transform
open SigabaNeo.Fixed.Unsigned (Word U64 Context)

variable {C : Context} {p n : ℕ} {r : C.Input} [Fact p.Prime] (t : Table p)

def unlevels (p : ℕ) : (k : ℕ) → ZMod p → {C : Context} → Wires C → Word C (32*2^k)
  | 0, _, _, v => collect32 v 1
  | k+1, ω, _, v =>
    let m := 2^k
    let lower := unlevels p k (ω^2) v
    let upper := unlevels p k (ω^2) (fun j ↦ v (m+j))
    lower.share upper fun l u ↦
      let p' := UInt64.ofNat p
      let b := collect32 (fun j ↦ Rns.mulMod (modNormParams p)
        (readDword u j) (.lit (UInt64.ofNat (ω^j).val))) m
      l.share b fun a b ↦ collect32 (fun i ↦
        if i < m then Rns.addMod p' (readDword a i) (readDword b i)
        else Rns.subMod p' (readDword a (i-m)) (readDword b (i-m))) (2^(k+1))

include t in
theorem unlevels_eq (k : ℕ) (ω : ZMod p) (v : Wires C) (z : ℕ → ZMod p)
    (h : ∀ i < 2^k, Holds r (v i) (z i)) :
    (unlevels p k ω v).bits r = packed (2^k) (dit k ω z) := by
  induction k generalizing C r ω v z with
  | zero =>
    rw [unlevels]
    apply store
    intro i hi
    rw [show i = 0 by omega, dit]
    exact h _ (by decide)
  | succ k ih =>
    rw [unlevels]
    rw [pow_succ' 2 k] at h
    apply Word.share_eq
    intro D s l u hl hu
    let y := fun j ↦ z (2^k+j)
    have ll := hl.trans (ih (ω^2) _ z (fun j hj ↦ h _ (by omega)))
    have uu := hu.trans (ih (ω^2) _ y (fun j hj ↦ h _ (by omega)))
    apply Word.share_eq
    intro D' s' a b ha hb
    have hl' := ha.trans ll
    have hu' : b.bits s' = packed (2^k) (fun j ↦ dit k (ω^2) y j * ω^j) :=
      hb.trans (store fun j hj ↦ times t (load t uu _ hj) (constant _ _))
    apply store
    intro i hi
    rw [pow_succ' 2 k] at hi
    rw [dit]
    by_cases e : i < 2^k
    · simp only [ite_eq_left e]
      exact plus t (load t hl' i e) (load t hu' i e)
    · simp only [ite_eq_right e]
      exact minus t (load t hl' _ (by omega)) (load t hu' _ (by omega))

def coefficients (f : Negacyclic (ZMod p) 1024) :=
  packed 1024 (fun j ↦ f.coeffs (Fin.ofNat 1024 j))

def inverseTile (t : Table p) (v : Tile C) : Tile C :=
  let ω := (t.base : ZMod p)⁻¹
  v.share (.constant 0 0) fun u _ ↦
    (unlevels p 10 (ω^2) (readDword u)).share (.constant 0 0) fun a _ ↦
      collect32 (fun i ↦ Rns.mulMod (modNormParams p) (readDword a i)
        (.lit (UInt64.ofNat ((t.scale : ZMod p)*ω^i).val))) 1024

theorem inverseTile_eq {v : Tile C} {f : Negacyclic (ZMod p) 1024}
    (hv : v.bits r = tile t f) :
    (inverseTile t v).bits r = coefficients f := by
  unfold inverseTile
  apply Word.share_eq
  intro C' s' u _ hu _
  apply Word.share_eq
  intro D s a _ ha _
  have hd := ha.trans (unlevels_eq t 10 _ _ _ (load t (hu.trans hv)))
  have he : coefficients f = coefficients (t.restore (t.transform f)) := by
    rw [t.restore_transform]
  rw [he, t.restore_eq]
  apply store
  intro i hi
  simp only [NTT.inverse, Negacyclic.coeffs_ofCoeffs, Fin.val_ofNat,
    Nat.mod_eq_of_lt hi, mul_assoc]
  exact times t (load t hd i hi) (constant _ _)

include t in
theorem coefficient_at {v : Tile C} {f : Negacyclic (ZMod p) 1024}
    (hv : v.bits r = coefficients f) (i : Fin 1024) :
    Holds r (readDword v i) (f.coeffs i) := by
  simpa only [Fin.ofNat_val_eq_self] using load t hv _ i.isLt

/-- For each NTT slot, sum products over the input columns. -/
def productTile (p n : ℕ) (a b : Fin n → Tile C) : Tile C :=
  collect32 (fun j ↦ dot p n (fun i ↦ readDword (a i) j) (fun i ↦ readDword (b i) j)) 1024

theorem productTile_eq {a b : Fin n → Tile C} {x y : Fin n → Negacyclic (ZMod p) 1024}
    (ha : ∀ i, (a i).bits r = tile t (x i)) (hb : ∀ i, (b i).bits r = tile t (y i)) :
    (productTile p n a b).bits r = tile t (∑ i, x i * y i) := by
  apply store
  intro j hj
  simp only [t.transform_at, map_sum, map_mul]
  exact dot_eq t (fun i ↦ load t (ha i) _ hj) (fun i ↦ load t (hb i) _ hj)

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
