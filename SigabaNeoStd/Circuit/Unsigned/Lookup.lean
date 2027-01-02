import SigabaNeoStd.Circuit.Unsigned.NatWire

/-! A runtime address selects a block in a packed array. The public array
length determines the tree size. Each internal node has one multiplexer. -/

namespace SigabaNeo.Fixed.Unsigned.Word

variable {C : Context} {m n w : ℕ}

def addressBits (n : ℕ) := if n ≤ 1 then 0 else (n-1).log2+1

theorem addressBits_bound (n : ℕ) : n ≤ 2^(addressBits n) := by
  unfold addressBits
  split
  · simpa
  · have : n-1 < 2^((n-1).log2+1) := Nat.lt_log2_self
    omega

/-- Selecting from a public array allocates fewer than two leaves per element.
The zero-length case uses a single padding leaf. -/
theorem addressBits_leaves (n : ℕ) : 2^(addressBits n) ≤ max 1 (2*n) := by
  unfold addressBits
  split
  · rw [pow_zero]; exact le_max_left ..
  · rw [pow_succ]
    have := Nat.log2_self_le (n:=n-1) (by omega)
    omega

private def muxTree (k : Word C m) : ℕ → (ℕ → Word C w) → Word C w
  | 0, f => f 0
  | d+1, f => choose (k.pin d) (muxTree k d (fun i ↦ f (2^d+i))) (muxTree k d f)

private theorem bits_tree (k : Word C m) (d : ℕ) (f : ℕ → Word C w) (x : C.Input) :
    (muxTree k d f).bits x = (f ((k.bits x).toNat % 2^d)).bits x := by
  induction d generalizing f with
  | zero => rw [muxTree,pow_zero,Nat.mod_one]
  | succ d ih =>
    rw [muxTree]
    simp only [bits_choose,test_pin,decide_eq_true_eq,ih]
    rw [pow_succ,Nat.mod_mul]
    have := Nat.mod_lt ((k.bits x).toNat / 2^d) (by decide : 0 < 2)
    split
    · rename_i h
      rw [h,Nat.mul_one,Nat.add_comm]
    · rw [show (k.bits x).toNat / 2^d % 2 = 0 by omega,Nat.mul_zero,Nat.add_zero]

private theorem tree_work (k : Word C m) (d : ℕ) (f : ℕ → Word C w)
    (hk : k.net.schedule.count = 0) (hf : ∀ i, (f i).net.schedule.count = 0) :
    (muxTree k d f).net.schedule.count + 4*w = 2^d*(4*w) := by
  induction d generalizing f with
  | zero => rw [muxTree,hf,pow_zero,Nat.one_mul,Nat.zero_add]
  | succ d ih =>
    rw [muxTree]
    change (muxTree k d (fun i ↦ f (2^d+i))).net.schedule.count +
      (muxTree k d f).net.schedule.count + (k.net.schedule.count + 0) +
      (Net.mux w).schedule.count + 4*w = _
    rw [hk,Net.mux_work,pow_succ',Nat.mul_assoc]
    have a := ih (fun i ↦ f (2^d+i)) (fun i ↦ hf _)
    have b := ih f hf
    omega

/-- The key and the complete data bus are each evaluated once.
An address outside the array returns zero, including for an empty array. -/
def readOrZero (n w : ℕ) (k : Word C m) (a : Word C (w*n)) :=
  k.share a fun i v ↦
    choose ((NatWire.ofWord i).lt (.lit n))
      (muxTree i (addressBits n) (fun j ↦ v.slice (w*j) w)) (.constant w 0)

theorem bits_readOrZero (k : Word C m) (a : Word C (w*n)) (x : C.Input) :
    (readOrZero n w k a).bits x =
      if (k.bits x).toNat < n then blockAt w (a.bits x) (k.bits x).toNat else 0 := by
  apply share_eq
  intro D s i v hi hv
  simp only [bits_choose,NatWire.test_lt,NatWire.read_ofWord,NatWire.read_lit,
    decide_eq_true_eq,bits_tree,bits_slice,hi,hv,bits_constant]
  split
  · rename_i h
    rw [Nat.mod_eq_of_lt (h.trans_le (addressBits_bound _))]; rfl
  · rfl

private theorem limit_work (k : Word C m) (n : ℕ) (hk : k.net.schedule.count = 0) :
    ((NatWire.ofWord k).lt (.lit n)).net.schedule.count = 10*(max m (n.log2+1)+1) := by
  let b := max m (n.log2+1)
  change (k.slice 0 b).net.schedule.count +
    ((constant (C:=C) (n.log2+1) n).slice 0 b).net.schedule.count +
    ((Net.sub b).schedule.count + 0) = _
  rw [slice_work,slice_work,hk,constant_work,Net.sub_work,Nat.add_zero,Nat.zero_add,
    Nat.add_zero]

/-- Exact cost including the bounds test and the zero-on-miss multiplexer.
The factor `2^addressBits n` is at most `max 1 (2*n)` by `addressBits_leaves`. -/
theorem readOrZero_work (k : Word C m) (a : Word C (w*n)) :
    (readOrZero n w k a).net.schedule.count =
      k.net.schedule.count + a.net.schedule.count + 10*(max m (n.log2+1)+1) +
        2^addressBits n*(4*w) := by
  let i := first C m (w*n)
  let v := second C m (w*n)
  let f := fun j ↦ v.slice (w*j) w
  change k.net.schedule.count + a.net.schedule.count + 0 +
    ((muxTree i (addressBits n) f).net.schedule.count + (constant (C:=C.extend m (w*n)) w 0).net.schedule.count +
      ((NatWire.ofWord i).lt (.lit n)).net.schedule.count + (Net.mux w).schedule.count) = _
  rw [constant_work,limit_work _ _ rfl,Net.mux_work]
  have h := tree_work i (addressBits n) f rfl (fun j ↦ slice_work v _ _)
  omega

end SigabaNeo.Fixed.Unsigned.Word
