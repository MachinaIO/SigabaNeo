import SigabaNeoStd.Circuit.Unsigned.Bind
import SigabaNeoStd.Circuit.Unsigned.Fill

/-!
# Masks for directed rounding in a NAND network

Propagating the top occupied bit toward bit zero gives one contiguous
mask. The number of discarded bits depends on the input, while the
circuit size is linear in the register width.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Word Context)

variable {C : Context} {m n : ℕ} {r : C.Input}

theorem and_nat (a b : Word C n) (r : C.Input) :
    ((a.bitAnd b).bits r).toNat = (a.bits r).toNat &&& (b.bits r).toNat := by
  have h : (a.bitAnd b).bits r = a.bits r &&& b.bits r :=
    SigabaNeo.Fixed.Net.bitAnd_spec _ _
  rw [h, BitVec.toNat_and]

theorem shift_nat (a : Word C n) (k : ℕ) (r : C.Input) :
    ((a.shiftLeft k).bits r).toNat = (a.bits r).toNat * 2^k % 2^n := by
  have h : (a.shiftLeft k).bits r = a.bits r <<< k := rfl
  rw [h, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem slice_nat (a : Word C m) (k n : ℕ) (r : C.Input) :
    ((a.slice k n).bits r).toNat = (a.bits r).toNat / 2^k % 2^n := by
  rw [Word.bits_slice, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem sub_nat {a b : Word C n} (h : (b.bits r).toNat ≤ (a.bits r).toNat) :
    ((a.sub b).bits r).toNat = (a.bits r).toNat - (b.bits r).toNat := by
  have hi := (a.bits r).isLt
  rw [Word.bits_sub, BitVec.toNat_sub,
    show 2^n - (b.bits r).toNat + (a.bits r).toNat =
      (a.bits r).toNat - (b.bits r).toNat + 2^n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

theorem share_nat (a : Word C n) (b : Word C m) {l : ℕ}
    (f : {D : Context} → Word D n → Word D m → Word D l)
    (r : C.Input) (v : ℕ)
    (step : ∀ {D : Context} (s : D.Input) (x : Word D n) (y : Word D m),
      (x.bits s).toNat = (a.bits r).toNat → (y.bits s).toNat = (b.bits r).toNat →
        ((f x y).bits s).toNat = v) :
    ((a.share b f).bits r).toNat = v :=
  step (D := C.extend n m) ((a.bits r,b.bits r),r) (Word.first C n m) (Word.second C n m) rfl rfl

private theorem spread_eq {a : Word C n} {k : ℕ}
    (hl : 2^k ≤ 2*(a.bits r).toNat + 1) (hh : (a.bits r).toNat < 2^k) :
    (a.fill.bits r).toNat = 2^k-1 := by
  have hk : Nat.clog 2 ((a.bits r).toNat+1) = k := by
    apply Nat.le_antisymm ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hh)
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
      rw [pow_succ] at hl
      omega
  rw [Word.fill_eq,hk]

/-- Use the same mask to bias upward rounding and clear low bits. -/
def align (up : Bool) (v : Word C n) : Word C n :=
  v.share (.constant 0 0) fun x _ ↦
    x.share ((x.slice 53 n).fill) fun m mask ↦
      let a := if up then m.add mask else m
      a.share mask fun z d ↦ z.sub (z.bitAnd d)

def aligned (up : Bool) (x k : ℕ) :=
  (if up then x + (2^k-1) else x) / 2^k * 2^k

theorem align_eq {a : Word C n} {k : ℕ} (up : Bool)
    (hl : 2^k ≤ 2*((a.bits r).toNat / 2^53) + 1)
    (hu : (a.bits r).toNat / 2^53 < 2^k) (hs : (a.bits r).toNat + (2^k-1) < 2^n) :
    ((align up a).bits r).toNat = aligned up (a.bits r).toNat k := by
  unfold align
  apply share_nat
  intro D s x _ hx _
  have e : ((x.slice 53 n).bits s).toNat = (a.bits r).toNat / 2^53 := by
    rw [slice_nat, hx, Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (a.bits r).isLt)]
  apply share_nat
  intro D' s' m mask hm hd
  rw [spread_eq (k := k) (by rw [e]; exact hl) (by rw [e]; exact hu)] at hd
  apply share_nat
  intro D'' r' z d hz hd'
  let w := if up then (a.bits r).toNat + (2^k-1) else (a.bits r).toNat
  have hw : (z.bits r').toNat = w := by
    rw [hz]
    unfold w
    split
    · rw [Word.bits_add, BitVec.toNat_add, hm, hx, hd, Nat.mod_eq_of_lt hs]
    · exact hm.trans hx
  have hh : ((z.bitAnd d).bits r').toNat = w % 2^k := by
    rw [and_nat, hw, hd', hd, Nat.and_two_pow_sub_one_eq_mod]
  rw [sub_nat (by rw [hh, hw]; exact Nat.mod_le _ _), hw, hh]
  change _ = w / 2^k * 2^k
  exact Nat.sub_eq_of_eq_add (Nat.div_add_mod' _ _).symm

end SigabaNeo.Lattices.GPU.Trapdoor.Gates
