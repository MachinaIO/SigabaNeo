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

/-- Keep just the fields still reachable with the remaining address bits.
Each layer is a pair of static slices and one word selector. -/
private def windowAux (w count : ℕ) :
    ℕ → {C : Context} → {m : ℕ} → NatWire C → Word C m → Word C (w*count)
  | 0, _, _, _, x => x.slice 0 (w*count)
  | d+1, _, _, k, x =>
    k.wire.share x fun t a ↦
      let len := w*(count+(2^d-1))
      let y := Word.choose (t.pin d) (a.slice (w*2^d) len) (a.slice 0 len)
      windowAux w count d (ofWord t) y

private theorem field {m w n i : ℕ} (x : Word C m) (r : C.Input) (k : ℕ) (hi : i < n) :
    blockAt w ((x.slice (w*k) (w*n)).bits r) i = blockAt w (x.bits r) (k+i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have fit : w*i+j < w*n :=
    (Nat.add_lt_add_left hj _).trans_le (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi)
  simp only [blockAt,Word.bits_slice,BitVec.getLsbD_extractLsb',decide_eq_true hj,
    decide_eq_true fit,Bool.true_and,Nat.mul_add,Nat.add_assoc]

private theorem windowAux_at {m w count i : ℕ} (d : ℕ) (k : NatWire C)
    (x : Word C m) (r : C.Input) (hi : i < count) :
    blockAt w ((windowAux w count d k x).bits r) i = blockAt w (x.bits r) (k.read r % 2^d+i) := by
  induction d generalizing C m with
  | zero =>
    rw [windowAux,pow_zero,Nat.mod_one]
    simpa only [Nat.mul_zero] using field (w:=w) x r 0 hi
  | succ d ih =>
    let D := C.extend k.width m
    let s : D.Input := ((k.wire.bits r,x.bits r),r)
    let t := ofWord (Word.first C k.width m)
    let a := Word.second C k.width m
    let len := w*(count+(2^d-1))
    let y := Word.choose (t.wire.pin d) (a.slice (w*2^d) len) (a.slice 0 len)
    have ht : t.read s = k.read r := rfl
    have ha : a.bits s = x.bits r := rfl
    change blockAt w ((windowAux w count d t y).bits s) i = _
    rw [ih,ht]
    have bound : k.read r%2^d + i < count+(2^d-1) := by
      have := Nat.mod_lt (k.read r) (show 0 < 2^d by positivity)
      omega
    unfold y len
    rw [Word.bits_choose,Word.test_pin,← read,ht,pow_succ,Nat.mod_mul]
    simp only [decide_eq_true_eq]
    by_cases top : k.read r/2^d%2 = 1
    · rw [ite_eq_left top,field a s (2^d) bound,ha,top,Nat.mul_one,
        Nat.add_comm (k.read r%2^d) (2^d),Nat.add_assoc]
    · have := Nat.mod_lt (k.read r/2^d) (show 0 < 2 by decide)
      rw [ite_eq_right top,← Nat.mul_zero w,field a s 0 bound,ha,Nat.zero_add,
        show k.read r/2^d%2 = 0 by omega,Nat.mul_zero,Nat.add_zero]

private theorem windowAux_work {m : ℕ} (w count d : ℕ) (k : NatWire C) (x : Word C m) :
    (windowAux w count d k x).net.schedule.count =
      min 1 d * k.wire.net.schedule.count + x.net.schedule.count +
        ∑ j ∈ Finset.range d, 4*(w*(count+(2^j-1))) := by
  induction d generalizing C m with
  | zero => simp [windowAux,Word.slice_work]
  | succ d ih =>
    let a := Word.second C k.width m
    let t := Word.first C k.width m
    let len := w*(count+(2^d-1))
    have cost : (Word.choose (t.pin d) (a.slice (w*2^d) len)
        (a.slice 0 len)).net.schedule.count = 4*len := by
      change (a.slice (w*2^d) len).net.schedule.count + (a.slice 0 len).net.schedule.count +
        (t.net.schedule.count + 0) + (Net.mux len).schedule.count = _
      rw [Word.slice_work,Word.slice_work,Net.mux_work]
      simp only [a,t,Word.first_work,Word.second_work,Nat.zero_add]
    rw [windowAux,Word.share_work,ih,Finset.sum_range_succ,cost]
    simp only [ofWord,Word.first_work,Nat.mul_zero,Nat.zero_add,min_eq_left (by omega : 1 ≤ d+1),
      Nat.one_mul,len]
    omega

/-- A contiguous window needs one layer per bit of its public offset
range, independent of the number of bits in a field. -/
def window {w : ℕ} (count limit : ℕ) (k : NatWire C) (f : ℕ → Word C w) :=
  windowAux w count (Word.addressBits (limit+1)) k (Word.collectBlocks f (count+limit))

theorem window_at {w count limit j : ℕ} {k : NatWire C} (f : ℕ → Word C w) (r : C.Input)
    (h : k.read r ≤ limit) (hj : j < count) :
    blockAt w ((window count limit k f).bits r) j = (f (k.read r+j)).bits r := by
  rw [window,windowAux_at _ _ _ r hj,
    Nat.mod_eq_of_lt ((Nat.lt_succ_of_le h).trans_le (Word.addressBits_bound _)),
    Word.blockAt_collect _ _ _ (by omega)]

/-- Exactly one selector per remaining field and address layer. -/
theorem window_work {w : ℕ} (count limit : ℕ) (k : NatWire C) (f : ℕ → Word C w) :
    (window count limit k f).net.schedule.count =
      min 1 (Word.addressBits (limit+1)) * k.wire.net.schedule.count +
        (∑ i ∈ Finset.range (count+limit), (f i).net.schedule.count) +
        ∑ j ∈ Finset.range (Word.addressBits (limit+1)), 4*(w*(count+(2^j-1))) := by
  rw [window,windowAux_work,Word.collectBlocks_work]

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
