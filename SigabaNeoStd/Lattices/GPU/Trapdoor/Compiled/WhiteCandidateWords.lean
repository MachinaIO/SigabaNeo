import SigabaNeoStd.GPU.PTX.Block.Prefix
import SigabaNeoStd.GPU.PTX.Block.Eval
import SigabaNeoStd.Lattices.GPU.Trapdoor.Inputs

/-!
# Word arithmetic of the compiled white candidate

`candidate` in `cuda/gaussian.cuh` is compiled for `S/2 = 2^(21+s)` and
centre zero, where `s` is the shift of the radix. The compiler finds the
bucket with a bit reversal and a leading-bit scan of the low sixteen bits,
inserts the bucket above the offset with one bit-field instruction and
selects the side with a predicate. For `s = 0` the offset is a field of the
same tape word. Otherwise it is the low `21+s` bits of a second word. This
file evaluates those instructions on arbitrary 64-bit tape words and
identifies the results with `bucket`, `candidate` and the comparison prefix
of `decode`. A word without a bucket gives the sentinel `{0,16,0}`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Candidate
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Geometric (Source)

/-! ## The fields of the tape words -/

/-- The sixteen bucket bits of a tape word, least significant first. -/
def bitsOf (w : ℕ) : Fin 16 → Bool := fun i => w.testBit i.val

/-- The offset inside a bucket of `2^(21+s)` points. The first word `w`
supplies it for `s = 0` and the second word `e` otherwise. -/
def offsetOf (s e w : ℕ) : Fin (2^(21+s)) :=
  ⟨(if s = 0 then w/2^17 else e) % 2^(21+s),Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The bucket field of the candidate. A word without a bucket gives 16. -/
def bucketOf (w : ℕ) : ℕ := (bucket (bitsOf w)).elim 16 (·.val)

/-- The signed value of the candidate. A word without a bucket gives zero. -/
def valueOf (s e w : ℕ) : ℤ :=
  (bucket (bitsOf w)).elim 0 fun b =>
    candidate 0 (2^(21+s)) b (w.testBit 16) (offsetOf s e w)

/-- The prefix field of the candidate. A word without a bucket keeps the
value `v` of the zero register. -/
def prefixOf (v w : ℕ) : ℕ := (bucket (bitsOf w)).elim v fun _ => w/2^38

theorem bucketOf_le (w : ℕ) : bucketOf w ≤ 16 := by
  unfold bucketOf
  cases bucket (bitsOf w) with
  | none => exact le_rfl
  | some b => exact b.isLt.le

theorem bucketOf_sentinel {w : ℕ} : bucketOf w = 16 ↔ bucket (bitsOf w) = none := by
  unfold bucketOf
  cases bucket (bitsOf w) with
  | none => simp
  | some b => simpa using b.isLt.ne

theorem valueOf_bound (s e w : ℕ) : (valueOf s e w).natAbs ≤ 2^(25+s) := by
  unfold valueOf
  cases bucket (bitsOf w) with
  | none => exact Nat.zero_le _
  | some b =>
    have hb := b.isLt
    have ho := (offsetOf s e w).isLt
    have top : 2^(25+s) = 16*2^(21+s) := by
      rw [show 25+s = 4+(21+s) by omega,pow_add]
      rfl
    have hm : b.val*2^(21+s) ≤ 15*2^(21+s) := Nat.mul_le_mul_right _ (by omega)
    simp only [Option.elim,candidate]
    rw [top]
    generalize (offsetOf s e w).val = o at ho ⊢
    generalize b.val*2^(21+s) = m at hm ⊢
    split <;> omega

theorem valueOf_small {s : ℕ} (hs : s ≤ 30) (e w : ℕ) : (valueOf s e w).natAbs ≤ 2^55 :=
  (valueOf_bound s e w).trans (Nat.pow_le_pow_right (by decide) (by omega))

/-! ## The tape definitions -/

section Tape

variable {h : ℕ} [NeZero h] (r extra a b d : Word64)

/-- The three candidate fields are the bucket, the centred candidate and
the 26-bit comparison prefix of the decoded proposal words. -/
theorem decoded {s : ℕ} (hh : h = 2^(21+s)) (v : ℕ) :
    let x := decode h (r,extra,a,b,d)
    bucketOf r.val = (bucket x.1).elim 16 (·.val) ∧
    valueOf s extra.val r.val =
      (bucket x.1).elim 0 (fun i => candidate 0 h i x.2.1 x.2.2.1) ∧
    prefixOf v r.val = (bucket x.1).elim v (fun _ => (highBits x.2.2.2).val) := by
  subst hh
  have off : (decode (2^(21+s)) (r,extra,a,b,d)).2.2.1 = offsetOf s extra.val r.val := by
    apply Fin.ext
    rw [decode_offset]
    change _ = (if s = 0 then r.val/2^17 else extra.val) % 2^(21+s)
    by_cases h0 : s = 0
    · subst h0
      rfl
    · have big : 2^(21+s) > 2^21 := Nat.pow_lt_pow_right (by decide) (by omega)
      rw [ite_eq_left big,ite_eq_right h0]
  have pre : (highBits (decode (2^(21+s)) (r,extra,a,b,d)).2.2.2).val = r.val/2^38 :=
    decode_prefix r extra a b d
  refine ⟨rfl,?_,?_⟩
  · change _ = (bucket (bitsOf r.val)).elim 0 _
    rw [off]
    rfl
  · change _ = (bucket (bitsOf r.val)).elim v _
    rw [pre]
    rfl

variable {s : ℝ} (f : Source s 0 h)

/-- A word without a bucket is rejected without a tie. -/
theorem read_sentinel (far : bucketOf r.val = 16) :
    Double.PTX.read f (r,extra,a,b,d) = (none,false) := by
  have e : bucket (decode h (r,extra,a,b,d)).1 = none := bucketOf_sentinel.mp far
  unfold Double.PTX.read
  simp only [e]

/-- Every accepted integer is the compiled candidate, in a bucket below 16. -/
theorem read_value {k : ℕ} (hh : h = 2^(21+k)) {z : ℤ}
    (hit : (Double.PTX.read f (r,extra,a,b,d)).1 = some z) :
    z = valueOf k extra.val r.val ∧ bucketOf r.val < 16 := by
  obtain ⟨bk,val,-⟩ := decoded r extra a b d hh 0
  rw [bk,val]
  unfold Double.PTX.read at hit
  cases e : bucket (decode h (r,extra,a,b,d)).1 with
  | none =>
    simp only [e] at hit
    exact (Option.some_ne_none _ hit.symm).elim
  | some i =>
    simp only [e,Int.floor_zero] at hit
    refine ⟨?_,i.isLt⟩
    split at hit
    · exact (Option.some.inj hit).symm
    · exact (Option.some_ne_none _ hit.symm).elim

end Tape

/-! ## Bit fields -/

theorem ofBits_succ (n : ℕ) (f : ℕ → Bool) :
    ofBits (n+1) f = ofBits n f + if f n then 2^n else 0 := by
  unfold ofBits
  rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
  split <;> rfl

theorem testBit_ofBits (n : ℕ) (f : ℕ → Bool) (i : ℕ) :
    (ofBits n f).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [ofBits]
  | succ n ih =>
    have lt := PtxSym.Block.ofBits_lt n f
    rw [ofBits_succ]
    rcases Nat.lt_trichotomy i n with lo | rfl | hi
    · have keep : (ofBits n f + if f n then 2^n else 0).testBit i = (ofBits n f).testBit i := by
        split
        · rw [Nat.add_comm,Nat.testBit_two_pow_add_gt lo]
        · rfl
      rw [keep,ih]
      simp [lo,Nat.lt_succ_of_lt lo]
    · cases e : f i with
      | false => simp [Nat.testBit_lt_two_pow lt]
      | true =>
        rw [ite_eq_left rfl,Nat.add_comm,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow lt]
        simp
    · have small : (ofBits n f + if f n then 2^n else 0) < 2^i := by
        have : 2^(n+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) hi
        have : 2^(n+1) = 2*2^n := by ring
        split <;> omega
      rw [Nat.testBit_lt_two_pow small]
      simp [show ¬ i < n+1 by omega]

theorem msb_none {n a : ℕ} (clear : ∀ j < n, a.testBit j = false) : msb? n a = none := by
  unfold msb?
  rw [List.find?_eq_none]
  intro x hx
  simp [clear x (by simpa using hx)]

theorem msb_some {n a k : ℕ} (hk : k < n) (hit : a.testBit k = true)
    (top : ∀ j, k < j → j < n → a.testBit j = false) : msb? n a = some k := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold msb?
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.find?_cons]
    by_cases e : k = n
    · subst e
      rw [hit]
    · rw [top n (by omega) (by omega)]
      exact ih (by omega) fun j a b => top j a (by omega)

/-! ## The bucket -/

/-- The low sixteen bits of the word, as a 32-bit register. -/
def low (w : ℕ) : ℕ := (AluOp.and 32).apply [(AluOp.cvt 32 64 false).apply [w],65535]

/-- The leading-bit scan of the reversed low bits. -/
def scan (w : ℕ) : ℕ :=
  (AluOp.bfind 32 false true).apply [(AluOp.brev 32).apply [low w]]

/-- The predicate of the sentinel branch. -/
def far (w : ℕ) : ℕ := (AluOp.setp .gt 32 false).apply [scan w,15]

theorem low_test (w j : ℕ) : (low w).testBit j = (decide (j < 16) && w.testBit j) := by
  change ((w % 2^64 % 2^32 &&& 65535) % 2^32).testBit j = _
  rw [show (65535 : ℕ) = 2^16-1 from rfl,Nat.testBit_mod_two_pow,Nat.testBit_and,
    Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases h : j < 16
  · simp [h,show j < 32 by omega,show j < 64 by omega]
  · simp [h]

theorem brev_test (x i : ℕ) (hi : i < 32) :
    ((AluOp.brev 32).apply [x]).testBit i = x.testBit (31-i) := by
  change (ofBits 32 fun i => x.testBit (32-1-i)).testBit i = _
  rw [testBit_ofBits]
  simp [hi]

theorem scan_eq (w : ℕ) : scan w =
    match msb? 32 ((AluOp.brev 32).apply [low w]) with
    | some i => 32-1-i
    | none => 2^32-1 := rfl

/-- A word without a bucket gives the largest 32-bit value. -/
theorem scan_none {w : ℕ} (none : bucket (bitsOf w) = none) : scan w = 2^32-1 := by
  have clear : ∀ j : Fin 16, w.testBit j.val = false := fun j => by
    by_contra hit
    have : ∃ i, bitsOf w i = true := ⟨j,by simpa [bitsOf] using hit⟩
    simp [bucket,this] at none
  rw [scan_eq,msb_none fun j hj => by
    rw [brev_test _ _ hj,low_test]
    by_cases h : 31-j < 16
    · simpa [h] using clear ⟨31-j,h⟩
    · simp [h]]

/-- Otherwise the scan returns the position of the first set bit. -/
theorem scan_some {w : ℕ} {b : Fin 16} (some : bucket (bitsOf w) = some b) :
    scan w = b.val := by
  obtain ⟨hit,below⟩ := (bucket_eq_some _ _).mp some
  have hb := b.isLt
  rw [scan_eq,msb_some (k := 31-b.val) (by omega) (by
    rw [brev_test _ _ (by omega),low_test,show 31-(31-b.val) = b.val by omega]
    simpa [hb,bitsOf] using hit) fun j lo hi => by
    rw [brev_test _ _ hi,low_test]
    have lt : 31-j < 16 := by omega
    have := below ⟨31-j,lt⟩ (by change 31-j < b.val; omega)
    simpa [lt,bitsOf] using this]
  change 32-1-(31-b.val) = _
  omega

theorem far_none {w : ℕ} (none : bucket (bitsOf w) = none) : far w = 1 := by
  unfold far
  rw [scan_none none]
  rfl

theorem far_some {w : ℕ} {b : Fin 16} (some : bucket (bitsOf w) = some b) : far w = 0 := by
  have hb := b.isLt
  unfold far
  rw [scan_some some]
  simp only [AluOp.apply,Cmp.on,Cmp.test]
  simp
  omega

/-! ## The value and the prefix -/

/-- The word that holds the offset: the first word shifted by 17 for
`s = 0` and the second word otherwise. -/
def raw (s e w : ℕ) : ℕ := if s = 0 then (AluOp.shr 64 false).apply [w,17] else e

/-- The offset `x & (h - 1)`. -/
def field (s x : ℕ) : ℕ := (AluOp.and 64).apply [x,2^(21+s)-1]

/-- Length of the bucket field in the bit-field insertion. -/
def span (s : ℕ) : ℕ := if s < 12 then 32 else 43-s

/-- The magnitude `b * h + offset`, built by one bit-field insertion. -/
def mag (s e w : ℕ) : ℕ :=
  (AluOp.bfi 64).apply [(AluOp.cvt 64 32 false).apply [scan w],field s (raw s e w),21+s,span s]

/-- The predicate of the left side. -/
def left (w : ℕ) : ℕ := (AluOp.setp .eq 64 true).apply [(AluOp.and 64).apply [w,65536],0]

/-- The selected signed value. -/
def signed (s e w : ℕ) : ℕ :=
  AluOp.selp.apply [(AluOp.neg 64).apply [mag s e w],(AluOp.add 64).apply [mag s e w,1],left w]

/-- The comparison prefix `uint32_t(r >> 38)`. -/
def pre (w : ℕ) : ℕ := (AluOp.cvt 32 64 false).apply [(AluOp.shr 64 false).apply [w,38]]

/-- The magnitude `c.value < 0 ? -c.value : c.value` of a 64-bit register. -/
def reach (x : ℕ) : ℕ := (AluOp.max 64 true).apply [x,(AluOp.neg 64).apply [x]]

theorem field_eq {s : ℕ} (hs : s ≤ 30) (x : ℕ) : field s x = x % 2^(21+s) := by
  have lt : x % 2^(21+s) < 2^64 :=
    (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  change (x &&& (2^(21+s)-1)) % 2^64 = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt lt]

/-- A 32-bit load of the second word gives the offset for `s = 11`. -/
theorem field_narrow (e : ℕ) : field 11 e = e % 2^32 := field_eq (by decide) e

theorem raw_eq {s e w : ℕ} (hw : w < 2^64) :
    raw s e w = if s = 0 then w/2^17 else e := by
  unfold raw
  split
  · change (w % 2^64) >>> 17 = _
    rw [Nat.mod_eq_of_lt hw,Nat.shiftRight_eq_div_pow]
  · rfl

theorem offset_eq {s e w : ℕ} (hs : s ≤ 30) (hw : w < 2^64) :
    field s (raw s e w) = (offsetOf s e w).val := by
  rw [field_eq hs,raw_eq hw]
  rfl

theorem span_fit {s : ℕ} (hs : s ≤ 30) : 13 ≤ span s ∧ span s < 256 ∧ 21+s+span s ≤ 64 := by
  unfold span
  split <;> omega

theorem insert_unspec (x y : ℕ) {p n : ℕ} (hp : p < 256) (hn : n < 256) :
    (AluOp.bfi 64).unspec [x,y,p,n] = none := by
  have small (k : ℕ) (hk : k < 256) : ¬256 ≤ bits k 0 32 := by
    unfold bits
    rw [pow_zero,Nat.div_one,Nat.mod_eq_of_lt (by omega)]
    omega
  change (if 256 ≤ bits p 0 32 ∨ 256 ≤ bits n 0 32 then _ else none) = none
  rw [ite_eq_right (not_or.mpr ⟨small p hp,small n hn⟩)]

theorem mag_unspec {s : ℕ} (hs : s ≤ 30) (x y : ℕ) :
    (AluOp.bfi 64).unspec [x,y,21+s,span s] = none :=
  insert_unspec x y (by omega) (span_fit hs).2.1

/-- `bfi.b64 d, a, b, p, n` puts an `n`-bit value above a `p`-bit one. -/
theorem insert_eq {a b p n : ℕ} (ha : a < 2^n) (hb : b < 2^p) (fit : p+n ≤ 64) :
    (AluOp.bfi 64).apply [a,b,p,n] = a*2^p + b := by
  change ofBits 64 (fun i => if p % 256 ≤ i ∧ i < p % 256 + n % 256 then
    a.testBit (i - p % 256) else b.testBit i) = _
  rw [Nat.mod_eq_of_lt (show p < 256 by omega),Nat.mod_eq_of_lt (show n < 256 by omega)]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_ofBits,Nat.mul_comm,Nat.testBit_two_pow_mul_add _ hb]
  by_cases lo : i < p
  · rw [ite_eq_right (by omega),ite_eq_left lo,decide_eq_true (show i < 64 by omega),Bool.true_and]
  · rw [ite_eq_right lo]
    by_cases hi : i < p+n
    · rw [ite_eq_left ⟨by omega,hi⟩,decide_eq_true (show i < 64 by omega),Bool.true_and]
    · have big : a.testBit (i-p) = false :=
        Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      have small : b.testBit i = false :=
        Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [ite_eq_right (by omega),big,small,Bool.and_false]

theorem mag_eq {s e w : ℕ} {b : Fin 16} (hs : s ≤ 30) (hw : w < 2^64)
    (some : bucket (bitsOf w) = some b) :
    mag s e w = b.val*2^(21+s) + (offsetOf s e w).val := by
  have hb := b.isLt
  obtain ⟨wide,-,fit⟩ := span_fit hs
  unfold mag
  rw [scan_some some,offset_eq hs hw,show (AluOp.cvt 64 32 false).apply [b.val] = b.val from by
    change b.val % 2^32 % 2^64 = _
    omega]
  exact insert_eq (hb.trans_le ((by decide : 16 ≤ 2^13).trans
    (Nat.pow_le_pow_right (by decide) wide))) (offsetOf s e w).isLt fit

theorem left_eq (w : ℕ) : left w = if w.testBit 16 then 0 else 1 := by
  have e : (AluOp.and 64).apply [w,65536] = (w.testBit 16).toNat * 2^16 := by
    change (w &&& 2^16) % 2^64 = _
    rw [Nat.and_two_pow]
    cases w.testBit 16 <;> rfl
  unfold left
  rw [e]
  cases w.testBit 16 <;> rfl

/-- The signed register is the candidate centred at zero, in two's complement. -/
theorem signed_eq {s e w : ℕ} {b : Fin 16} (hs : s ≤ 30) (hw : w < 2^64)
    (some : bucket (bitsOf w) = some b) :
    signed s e w =
      Lachesis.ofInt 64 (candidate 0 (2^(21+s)) b (w.testBit 16) (offsetOf s e w)) := by
  have hk : b.val*2^(21+s) + (offsetOf s e w).val < 2^55 := by
    have hb := b.isLt
    have ho := (offsetOf s e w).isLt
    have top : 2^(25+s) = 16*2^(21+s) := by
      rw [show 25+s = 4+(21+s) by omega,pow_add]
      rfl
    have le : 2^(25+s) ≤ 2^55 := Nat.pow_le_pow_right (by decide) (by omega)
    have hm : b.val*2^(21+s) ≤ 15*2^(21+s) := Nat.mul_le_mul_right _ (by omega)
    omega
  unfold signed
  rw [left_eq,mag_eq hs hw some]
  unfold candidate
  generalize b.val*2^(21+s) + (offsetOf s e w).val = k at hk ⊢
  cases w.testBit 16
  · simp [AluOp.apply]
  · simp only [AluOp.apply,↓reduceIte]
    unfold Lachesis.ofInt
    omega

theorem pre_eq {w : ℕ} (hw : w < 2^64) : pre w = w/2^38 := by
  change (w % 2^64) >>> 38 % 2^64 % 2^32 = _
  rw [Nat.mod_eq_of_lt hw,Nat.shiftRight_eq_div_pow]
  omega

/-- The compiled `neg` and signed `max` give the absolute value. -/
theorem reach_eq {z : ℤ} (hz : z.natAbs < 2^63) : reach (Lachesis.ofInt 64 z) = z.natAbs := by
  have key : ∀ y : ℤ, y.natAbs < 2^63 → Lachesis.toInt 64 (Lachesis.ofInt 64 y) = y := by
    intro y hy
    unfold Lachesis.toInt Lachesis.ofInt
    split <;> omega
  have flip : Lachesis.ofInt 64 (-(Lachesis.ofInt 64 z : ℤ)) = Lachesis.ofInt 64 (-z) := by
    unfold Lachesis.ofInt
    omega
  have back := key (-z) (by omega)
  unfold reach
  simp only [AluOp.apply,Cmp.on,Cmp.test,↓reduceIte,flip,key z hz,back]
  unfold Lachesis.ofInt
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

theorem reach_value {s : ℕ} (hs : s ≤ 30) (e w : ℕ) :
    reach (Lachesis.ofInt 64 (valueOf s e w)) = (valueOf s e w).natAbs :=
  reach_eq ((valueOf_small hs e w).trans_lt (by decide))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Candidate
