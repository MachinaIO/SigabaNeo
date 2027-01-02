import SigabaNeoStd.GPU.PTX.Block.Layout

/-! Mixed-radix indices for rectangular grids and tiled arrays. -/

namespace PtxSym.Block.Coordinates

open Lachesis Lachesis.Front

variable {w n i j x y : ℕ}

theorem low (h : x < w) (i : ℕ) : (w*i+x)%w = x := by
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt h]

theorem high (h : x < w) (i : ℕ) : (w*i+x)/w = i := by
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt h),
    Nat.div_eq_of_lt h,Nat.zero_add]

theorem bound (h : x < w) (a : i < n) : w*i+x < w*n :=
  calc
    _ < w*i+w := Nat.add_lt_add_left h _
    _ = w*(i+1) := (Nat.mul_succ w i).symm
    _ ≤ _ := Nat.mul_le_mul_left _ a

theorem split_eq (hx : x < w) (hy : y < w) (eq : w*i+x = w*j+y) : i = j ∧ x = y :=
  ⟨by rw [← high hx i,eq,high hy],by rw [← low hx i,eq,low hy]⟩

theorem from_pos (d : ℕ × ℕ × ℕ) (b : ℕ) : linearIndex d (pos d b) = b := by
  rcases d with ⟨w,h,l⟩
  simp only [linearIndex,pos,← Nat.div_div_eq_div_mul,Nat.mod_add_div]

theorem reconstruct {d p : ℕ × ℕ × ℕ} (h : p.1 < d.1) (g : p.2.1 < d.2.1) :
    pos d (linearIndex d p) = p := by
  let v := d.2.1*p.2.2+p.2.1
  have e : linearIndex d p = d.1*v+p.1 := by unfold linearIndex v; ring
  rw [e]
  exact Prod.ext (low h v) (Prod.ext
    (by change (_ / d.1) % d.2.1 = _; rw [high h]; exact low g _)
    (by change _ / (d.1*d.2.1) = _; rw [← Nat.div_div_eq_div_mul,high h]; exact high g _))

theorem volume {d p : ℕ × ℕ × ℕ} (h : p.1 < d.1) (g : p.2.1 < d.2.1)
    (z : p.2.2 < d.2.2) : linearIndex d p < Lachesis.PTX.vol d := by
  convert bound h (bound g z) using 1 <;> simp only [linearIndex,Lachesis.PTX.vol] <;> ring

end PtxSym.Block.Coordinates
