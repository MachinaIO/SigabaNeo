import SigabaNeoStd.Circuit.Unsigned.NatWire
import SigabaNeoStd.Circuit.Unsigned.Lookup

/-! Variable shifts use one conditional wiring layer per address bit.
Only the public maximum shift controls the number of layers. -/
namespace SigabaNeo.Fixed.Unsigned.NatWire

set_option autoImplicit false
variable {C : Context}

private def barrel (left : Bool) :
    ℕ → {C : Context} → NatWire C → NatWire C → NatWire C
  | 0, _, x, _ => x
  | d+1, _, x, k =>
    x.share k fun a b ↦
      let shifted := if left then a.shl (2^d) else a.shr (2^d)
      barrel left d (mux (b.lt (lit (2^d))) a shifted) (b.clip d)

private theorem barrel_eq (left : Bool) (d : ℕ) (x k : NatWire C) (r : C.Input)
    (h : k.read r < 2^d) :
    (barrel left d x k).read r =
      if left then x.read r * 2^k.read r else x.read r / 2^k.read r := by
  induction d generalizing C with
  | zero => simp [barrel,show k.read r = 0 by omega]
  | succ d ih =>
    rw [barrel]
    apply read_share
    intro E s a b ha hb
    rw [ih _ _ _ (by rw [read_clip];exact Nat.mod_lt _ (by positivity))]
    simp only [read_mux,test_lt,read_lit,apply_ite (fun y : NatWire E ↦ y.read s),
      read_shl,read_shr,read_clip,ha,hb,decide_eq_true_eq]
    by_cases e : k.read r < 2^d
    · rw [ite_eq_left e,Nat.mod_eq_of_lt e]
    · rw [pow_succ] at h
      have he : 2^d + k.read r % 2^d = k.read r := by
        rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt e),
          Nat.mod_eq_of_lt (by omega : k.read r-2^d < 2^d)]
        omega
      cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true,ite_eq_right e,
        Nat.div_div_eq_div_mul,Nat.mul_assoc,← pow_add,he]

def shlBy (a k : NatWire C) (limit : ℕ) :=
  barrel true (Word.addressBits (limit+1)) a k

def shrBy (a k : NatWire C) (limit : ℕ) :=
  barrel false (Word.addressBits (limit+1)) a k

theorem read_shlBy {a k : NatWire C} {r : C.Input} {limit : ℕ} (h : k.read r ≤ limit) :
    (shlBy a k limit).read r = a.read r * 2^k.read r :=
  barrel_eq true _ _ _ _ ((Nat.lt_succ_of_le h).trans_le (Word.addressBits_bound _))

theorem read_shrBy {a k : NatWire C} {r : C.Input} {limit : ℕ} (h : k.read r ≤ limit) :
    (shrBy a k limit).read r = a.read r / 2^k.read r :=
  barrel_eq false _ _ _ _ ((Nat.lt_succ_of_le h).trans_le (Word.addressBits_bound _))

private def priorityBits (x : NatWire C) : ℕ → NatWire C
  | 0 => lit 0
  | d+1 => mux (x.wire.pin d) (lit (d+1)) (priorityBits x d)

private theorem priorityBits_eq (x : NatWire C) (r : C.Input) (d : ℕ) (h : x.read r < 2^d) :
    (priorityBits x d).read r = if x.read r = 0 then 0 else (x.read r).log2+1 := by
  induction d with
  | zero => simp [priorityBits,show x.read r = 0 by omega]
  | succ d ih =>
    have l : x.read r / 2^d < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.mul_comm,← pow_succ]; exact h
    rw [priorityBits]
    simp only [read_mux,Word.test_pin,read_lit,decide_eq_true_eq]
    change (if x.read r / 2^d % 2 = 1 then d+1 else _) = _
    rw [Nat.mod_eq_of_lt l]
    by_cases e : x.read r < 2^d
    · rw [Nat.div_eq_of_lt e,ite_eq_right (by decide : ¬ (0 : ℕ) = 1),ih e]
    · have ne : x.read r ≠ 0 := by have := Nat.two_pow_pos d; omega
      have top := (Nat.log2_lt ne).mpr h
      have low := (Nat.le_log2 ne).mpr (Nat.le_of_not_gt e)
      have := (Nat.div_eq_zero_iff_lt (by positivity : 0 < 2^d)).not.mpr e
      rw [ite_eq_left (Nat.le_antisymm (Nat.le_of_lt_succ l) (Nat.pos_of_ne_zero this)),ite_eq_right ne]; omega

/-- Bind the source once before inspecting its pins from high to low. -/
def bitLength (x : NatWire C) (d : ℕ) :=
  x.share (lit 0) fun a _ ↦ priorityBits a d

theorem read_bitLength (x : NatWire C) (r : C.Input) (d : ℕ) (h : x.read r < 2^d) :
    (bitLength x d).read r = if x.read r = 0 then 0 else (x.read r).log2+1 := by
  apply read_share
  intro E s a _ ha _
  rw [priorityBits_eq _ _ _ (by rwa [ha]),ha]

end SigabaNeo.Fixed.Unsigned.NatWire
