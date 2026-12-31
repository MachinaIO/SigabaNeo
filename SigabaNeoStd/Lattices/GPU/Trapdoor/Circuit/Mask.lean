import SigabaNeoStd.Circuit.Unsigned.Bind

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

/-- The next output bit is set when either this input bit or the
previous output bit was set. Process high bits first. -/
def spread : (n : ℕ) → {C : Context} → Word C n → Word C n
  | 0, _, a => a
  | n+1, _, a =>
    (spread n (a.slice 1 n)).share (a.slice 0 1) fun h d ↦
      h.cat (Word.choose ((h.slice 0 1).eq (.constant 1 0)) d (.constant 1 1))

theorem spread_eq {a : Word C n} {k : ℕ}
    (hl : 2^k ≤ 2*(a.bits r).toNat + 1) (hh : (a.bits r).toNat < 2^k) :
    ((spread n a).bits r).toNat = 2^k-1 := by
  induction n generalizing C r k with
  | zero =>
    have := (a.bits r).isLt
    rw [spread]
    omega
  | succ n ih =>
    have hx := (a.bits r).isLt
    rw [pow_succ] at hx
    have hs : ((a.slice 1 n).bits r).toNat = (a.bits r).toNat/2 := by
      rw [slice_nat, pow_one, Nat.mod_eq_of_lt (by omega)]
    rw [spread]
    apply share_nat
    intro D s h d he hd
    rw [slice_nat, pow_zero, Nat.div_one, pow_one] at hd
    rw [Word.bits_cat, BitVec.toNat_append_eq_mul_add, Word.bits_choose, Word.test_eq,
      Word.bits_constant]
    simp only [← BitVec.toNat_inj, slice_nat, BitVec.toNat_ofNat, pow_one, pow_zero, Nat.div_one, Nat.zero_mod, decide_eq_true_eq]
    cases k with
    | zero =>
      rw [ih (k := 0) (by rw [hs]; omega) (by rw [hs]; omega)] at he
      rw [he, ite_eq_left (by decide)]
      omega
    | succ k =>
      rw [pow_succ] at hl hh
      rw [ih (k := k) (by rw [hs]; omega) (by rw [hs]; omega)] at he
      rw [he, pow_succ]
      cases k with
      | zero =>
        rw [ite_eq_left (by decide)]
        omega
      | succ k =>
        rw [pow_succ] at hl hh ⊢
        have := Nat.two_pow_pos k
        rw [ite_eq_right (by omega), Word.bits_constant, BitVec.toNat_ofNat]
        omega

/-- Use the same mask to bias upward rounding and clear low bits. -/
def align (up : Bool) (v : Word C n) : Word C n :=
  v.share (.constant 0 0) fun x _ ↦
    x.share (spread n (x.slice 53 n)) fun m mask ↦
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
