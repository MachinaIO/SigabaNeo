import SigabaNeoStd.GPU.PTX.Grid.Launch
import SigabaNeoStd.GPU.PTX.Grid.Index
import SigabaNeoStd.Lattices.GPU.Run.Product.Values
import SigabaNeoStd.Lattices.GPU.Run.Words
import SigabaNeoStd.Lattices.GPU.Run.Check

namespace SigabaNeo.Lattices.GPU.Product
open PtxSym PtxSym.Grid SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


abbrev u := UInt64.ofNat

/-- The product kernel computes `limbs * 8192` at 32 bits. -/
structure Range (l : ℕ) : Prop where
  pos : 0 < l
  bound : width l < 2^32

variable {l i c t : ℕ}

theorem Range.width_pos (h : Range l) : 0 < width l :=
  Nat.mul_pos (by decide) h.pos

theorem Range.small (h : Range l) : l < 2^32 := by
  have := h.bound; unfold width at *; omega

theorem Range.grid (h : Range l) : width l ≤ (2^31-1)*256 := by
  have := h.bound; omega

theorem active (hc : c < (width l+255)/256) (ht : t < 256) : c*256+t < width l := by
  unfold width at *
  omega

theorem toNat32 (h : i < 2^32) : (u i).toNat % 2^32 = i := by
  rw [toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt h]

theorem lane_id (hi : c*256+t < 2^32) :
    low32 (u c * u 256 + u t) = u (c*256+t) := by
  rw [← UInt64.ofNat_mul, ← UInt64.ofNat_add, low32_ofNat hi]

theorem total (h : Range l) : low32 (u 8192 * u l) = u (width l) := by
  rw [← UInt64.ofNat_mul]
  exact low32_ofNat h.bound

theorem guard_false (h : Range l) (hi : i < width l) :
    (if (u (width l)).toNat % 2^32 ≤ (u i).toNat % 2^32 then (1:UInt64) else 0) = 0 := by
  rw [toNat32 h.bound, toNat32 (hi.trans h.bound), ite_eq_right (not_le.mpr hi)]

theorem guard_zero (hi : i < 2^32) :
    (if (u i).toNat % 2^32 = (u 0).toNat % 2^32 then (0:UInt64) else 1) =
      if i = 0 then (0:UInt64) else 1 := by
  rw [toNat32 hi, toNat32 (by decide : 0 < 2^32)]

theorem mask (hi : i < 2^32) : u i &&& u 4294967295 = u i := by
  rw [low_word, Nat.mod_eq_of_lt hi]

theorem rem_degree (hi : i < 2^32) :
    low32 (u i - low32 (u (i/8192) * u 8192)) = u (i%8192) := by
  rw [← UInt64.ofNat_mul, low32_ofNat (by omega), ← UInt64.ofNat_sub (by omega),
    low32_ofNat (by omega)]
  congr 1
  omega

theorem offset (hi : i < 2^32) :
    shl64 (u 8192 * u (i/8192) + u (i%8192)) (u 3) = u (8*i) := by
  rw [← UInt64.ofNat_mul, ← UInt64.ofNat_add, Nat.div_add_mod, shl64_ofNat (by omega)]

theorem offset_next (h : Range l) (hi : i < width l) {k : ℕ} (hk : k ≤ 2) :
    shl64 (u 8192 * u (i/8192+k*l) + u (i%8192)) (u 3) = u (8*(k*width l+i)) := by
  have hb := h.bound
  rw [← UInt64.ofNat_mul, ← UInt64.ofNat_add, show
      8192*(i/8192+k*l)+i%8192 = k*width l+i by
        unfold width; rw [Nat.mul_add, Nat.mul_left_comm 8192 k]; omega,
    shl64_ofNat (by have := Nat.mul_le_mul_right (width l) hk; omega)]

theorem table_offset (i : ℕ) : u (i/8192 * 393344) = u (8*slot i) := by
  unfold slot; congr 1; omega

theorem address_step (a : UInt64) (k : ℕ) :
    off (address a k) 8 = address a (k+1) := by
  exact ptr_step a k

/-- The two predicated subtractions nvcc emits for the Barrett remainder. -/
def predSub (q v : UInt64) :=
  v - (if (if v.toNat < q.toNat then (1 : UInt64) else 0) = 0 then q else 0)

theorem predSub_eq (q v : UInt64) : predSub q v = correct q v := by
  unfold predSub
  rw [ite_ne_zero_selp]; rfl

theorem mul_eval (q r a b : UInt64) :
    predSub q (predSub q (estimateRem q r a b)) = mul q r a b := by
  rw [predSub_eq, predSub_eq]; rfl

theorem mac_eval (q r a b y : UInt64) :
    predSub q (predSub q (predSub q (estimateRem q r a b)) + y) =
      Matrix.add q (mul q r a b) y := by
  rw [mul_eval, predSub_eq]; rfl

/-- The lane-zero status branch is after all output stores. -/
theorem status {Q : Prog Unit Nat Nat Loc Reg} {WL : Loc → Prop} {C : List PInstr}
    {s z : TState Reg} {pc reg dest : ℕ} {ρ : SymRegs}
    {ws : List (ℕ × UInt64)} (hc : (Q.env default).code = C)
    (r : Reach Q WL s z ws) (hz : Abs z pc ρ)
    (hguard : look ρ reg = some (if i = 0 then (0:UInt64) else 1))
    (hb : C[pc]? = some (some (reg,true), .bra dest)) (hex : C[dest]? = some (none, .exit))
    (zero : i = 0 → ∀ y, Abs y (pc+1) ρ → ∃ w, Prologue Q WL y w i ∧
      w.fault = false ∧ w.pc = dest) : Complete Q WL s i ws := by
  by_cases hi : i = 0
  · rw [ite_eq_left hi] at hguard
    obtain ⟨y,ry,hy⟩ := hz.fall (WL := WL) hc hb hguard
    obtain ⟨w,hw,hf,hpc⟩ := zero hi y hy
    exact .statusLast (r.andThen' ry) hw hf (by rw [hc,hpc]; exact hex)
  · rw [ite_eq_right hi] at hguard
    obtain ⟨y,ry,hy⟩ := hz.taken (WL := WL) hc hb hguard (by decide)
    exact .statusLast r (.skip ry hi) hy.1 (by rw [hc,hy.2.1]; exact hex)


end SigabaNeo.Lattices.GPU.Product
