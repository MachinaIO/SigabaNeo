import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRows

/-!
# The digit stores of `gadget_kernel`

`sample_g` leaves every digit of a coefficient in its gadget row of
`out->x`. Row `d` of coefficient `c` is word `rows+c+1024*d`.

* Instructions 4961 to 4973 check the digit in register 2315 and the success
  flag in register 2288. A failed or out-of-range draw leaves for
  instruction 5019 with register 27 set. Otherwise the lane arrives at
  instruction 4974 with the lane flag in register 4461, and exactly the lane
  leader has stored the digit to the row named by register 2258.
* Instructions 5017 and 5018 store the last value, register 2248, to row 0
  and clear register 27 on the way to instruction 5019.

The register list `ρ` before a step is arbitrary. Each result lists the
written registers in front of `ρ`, so every other register keeps the value
listed before. The stores hold in any final memory `N` that carries the
stored word, which lets successive stores share one memory.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitStore
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Entry (Params Id machine launch coeff lane rows Active)
open Row (count word span word_fits)

variable {p : Params} {t : Id p} {s : Thread} {ρ : SymRegs} {R : WriteSet} {M N : Mem}
  {n i k v pc r : ℕ} {j : ℤ} {x y f : UInt64}

/-! ## Single instructions on an arbitrary register list -/

theorem imm (hk : k < 2^64) : sources ρ [.imm k] = some [u k] := by
  have e : Nat.blt k 18446744073709551616 = true := Nat.ble_eq_true_of_le hk
  change ((cond (Nat.blt k 18446744073709551616) (some (UInt64.ofNat k)) none).bind
    fun a => some [a]) = _
  rw [e]
  rfl

theorem regImm (h : look ρ r = some x) (hk : k < 2^64) :
    sources ρ [.reg r,.imm k] = some [x,u k] := by
  change (look ρ r).bind (fun a => (sources ρ [.imm k]).map (a :: ·)) = _
  rw [h,imm hk]
  rfl

theorem regReg {q : ℕ} (h : look ρ r = some x) (g : look ρ q = some y) :
    sources ρ [.reg r,.reg q] = some [x,y] := by
  have e : sources ρ [.reg q] = some [y] := by
    change (look ρ q).bind (fun b => (sources ρ []).map (b :: ·)) = _
    rw [g]
    rfl
  change (look ρ r).bind (fun a => (sources ρ [.reg q]).map (a :: ·)) = _
  rw [h,e]
  rfl

theorem immImmReg {a b : ℕ} (ha : a < 2^64) (hb : b < 2^64) (h : look ρ r = some x) :
    sources ρ [.imm a,.imm b,.reg r] = some [u a,u b,x] := by
  have e : sources ρ [.reg r] = some [x] := by
    change (look ρ r).bind (fun c => (sources ρ []).map (c :: ·)) = _
    rw [h]
    rfl
  have g : sources ρ [.imm b,.reg r] = some [u b,x] := by
    have q : Nat.blt b 18446744073709551616 = true := Nat.ble_eq_true_of_le hb
    change ((cond (Nat.blt b 18446744073709551616) (some (UInt64.ofNat b)) none).bind
      fun c => (sources ρ [.reg r]).map (c :: ·)) = _
    rw [q,e]
    rfl
  have q : Nat.blt a 18446744073709551616 = true := Nat.ble_eq_true_of_le ha
  change ((cond (Nat.blt a 18446744073709551616) (some (UInt64.ofNat a)) none).bind
    fun c => (sources ρ [.imm b,.reg r]).map (c :: ·)) = _
  rw [q,g]
  rfl

/-- The physical store of a word to `out->x`. -/
theorem holds (fit : p.out.Fits p.heap n) (admit : (launch p).Admits gadget_kernel)
    (t : Id p) (hk : 8*k+8 ≤ n) (mem : p.out.initialized N 8 k v) :
    Store ((machine p).env t) N (.sp .global) 8 (addPtr p.out.addr (8*k)).toNat
      (u v).toNat (p.out.field 8 k) := by
  have lt : v < 2^64 := mem.1
  rw [toNat_ofNat_lt lt]
  refine Store.of_map (Buffer.address fit admit Entry.globals (.inr rfl) hk t) ?_
    (fun _ => Iff.rfl) ?_
  · intro a b e
    exact Nat.add_left_cancel (Loc.heap.inj e).2
  · intro b hb
    rw [Nat.mod_eq_of_lt lt]
    exact mem.2 b hb

/-- One store of a register to a word of `out->x`. -/
theorem put {a : Src ℕ} {b : ℕ} (fit : p.out.Fits p.heap n)
    (admit : (launch p).Admits gadget_kernel) (hk : 8*k+8 ≤ n)
    (hi : gadget_kernel.body[pc]? = some (none,.st .weak (.sp .global) 8 a [.reg b]))
    (ptr : src ρ a = some (addPtr p.out.addr (8*k))) (value : look ρ b = some (u v))
    (mem : p.out.initialized N 8 k v) (hs : Abs s pc ρ) :
    ∃ z, Lane (machine p) t R M N s z (p.out.field 8 k) ∧ Abs z (pc+1) ρ := by
  have hc : ((machine p).env t).code[s.pc]? =
      some (none,.st .weak (.sp .global) 8 a [.reg b]) := by
    rw [Entry.code t,hs.2.1]
    exact hi
  have hb : src ρ (.reg b) = some (u v) := value
  exact ⟨_,Lane.store hs.1 hc (src_ok hs (Entry.window t) ptr) (src_ok hs (Entry.window t) hb)
    (holds fit admit t hk mem),hs.1,congrArg (·+1) hs.2.1,hs.2.2⟩

/-! ## Words of the range check and of the row address -/

theorem digit_lt (j : ℤ) : ofInt 64 j < 2^64 := by
  unfold ofInt
  omega

/-- A digit of magnitude at most 1024 passes the unsigned range check. -/
theorem inRange (lo : -1024 ≤ j) (hi : j ≤ 1024) :
    (u (ofInt 64 j)+u 1024).toNat < (u 2049).toNat := by
  rw [UInt64.toNat_add,toNat_ofNat_lt (digit_lt j),toNat_ofNat_lt (by decide),
    toNat_ofNat_lt (by decide)]
  unfold ofInt
  omega

/-- A 64-bit digit of larger magnitude fails the range check. -/
theorem outOfRange (lo : -2^63 ≤ j) (hi : j < 2^63) (far : j < -1024 ∨ 1024 < j) :
    ¬(u (ofInt 64 j)+u 1024).toNat < (u 2049).toNat := by
  rw [UInt64.toNat_add,toNat_ofNat_lt (digit_lt j),toNat_ofNat_lt (by decide),
    toNat_ofNat_lt (by decide)]
  unfold ofInt
  omega

theorem leaderWord (t : Id p) :
    (if (u (lane t)).toNat % 2^32 = (u 0).toNat % 2^32 then (0 : UInt64) else 1) =
      if lane t = 0 then 0 else 1 := by
  have := Entry.lane_lt t
  rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rfl

theorem shiftWord (h : k < 2^22) : shl32 (u k) (u 10) = u (k*1024) := by
  rw [shl32,toNat_ofNat_lt (show k < 2^64 by omega)]
  change u (k <<< 10 % 2^32) = _
  rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]

theorem rowAddress (t : Id p) (d : ℕ) :
    addPtr p.out.addr (8*(rows+coeff t))+u (8*(d*1024)) = addPtr p.out.addr (8*word t d) := by
  unfold addPtr
  rw [UInt64.add_assoc,← UInt64.ofNat_add]
  congr 2
  unfold word
  omega

theorem lastAddress (t : Id p) :
    addPtr p.out.addr (8*coeff t)+u 1114112 = addPtr p.out.addr (8*word t 0) := by
  unfold addPtr
  rw [UInt64.add_assoc,← UInt64.ofNat_add]
  congr 2
  unfold word rows
  omega

/-! ## Instructions 4961 to 4967: the check -/

/-- Flag of the unsigned range check on the digit word `x`: one exactly when
`x+1024` lies below 2049. -/
def within (x : UInt64) : UInt64 := if (x+u 1024).toNat < (u 2049).toNat then 1 else 0

/-- The success flag `f` joined with the range check on the digit word `x`. -/
def joined (f x : UInt64) : UInt64 := low32 (f &&& within x)

/-- The exit flag: one exactly when the low word of the joined flag is zero. -/
def leave (a : UInt64) : UInt64 := if a.toNat % 2^32 = (u 0).toNat % 2^32 then 1 else 0

/-- Registers after the check, with the joined flag `a` and the exit flag `g`. -/
def tested (x a g : UInt64) (ρ : SymRegs) : SymRegs :=
  (4460,g)::(4459,a)::(4458,within x)::(4457,within x)::(4456,x+u 1024)::(27,1)::ρ

theorem within_pass (h : (x+u 1024).toNat < (u 2049).toNat) : within x = 1 := ite_eq_left h

theorem within_fail (h : ¬(x+u 1024).toNat < (u 2049).toNat) : within x = 0 := ite_eq_right h

theorem select (x : UInt64) : (if within x = 0 then u 0 else u 1) = within x := by
  by_cases h : (x+u 1024).toNat < (u 2049).toNat
  · rw [within_pass h]
    rfl
  · rw [within_fail h]
    rfl

/-- A failed draw clears the joined flag, whatever the digit register holds. -/
theorem joined_failed (x : UInt64) : joined 0 x = 0 := by
  unfold joined
  rw [UInt64.zero_and]
  rfl

/-- A digit word outside the range clears the joined flag. -/
theorem joined_far (h : within x = 0) : joined f x = 0 := by
  unfold joined
  rw [h,UInt64.and_zero]
  rfl

theorem joined_pass (h : within x = 1) : joined 1 x = 1 := by
  unfold joined
  rw [h]
  rfl

theorem look_tested {a g : UInt64} (h : r ≠ 27) (lo : r < 4456 ∨ 4460 < r) :
    look (tested x a g ρ) r = look ρ r := by
  have e : ∀ a, a ≠ r → Nat.beq a r = false := by
    intro a ha
    cases hb : Nat.beq a r
    · rfl
    · exact (ha (Nat.eq_of_beq_eq_true hb)).elim
  simp only [tested,look]
  rw [e 4460 (by omega),e 4459 (by omega),e 4458 (by omega),e 4457 (by omega),
    e 4456 (by omega),e 27 (fun a => h a.symm)]
  rfl

/-- Instructions 4961 to 4966. -/
theorem check (value : look ρ 2315 = some x) (flag : look ρ 2288 = some f)
    (hs : Abs s 4961 ρ) :
    ∃ a, Lane (machine p) t R M N s a blank ∧
      Abs a 4967 (tested x (joined f x) (leave (joined f x)) ρ) := by
  obtain ⟨a,p1,ha⟩ := Entry.alu (t := t) (R := R) (M := M) (N := N) (pc := 4961) (w := 1) rfl
    (imm (ρ := ρ) (k := 1) (by decide)) rfl hs
  obtain ⟨b,p2,hb⟩ := Entry.alu (t := t) (R := R) (M := M) (N := N) (pc := 4962) (w := x+u 1024) rfl
    (regImm (ρ := (27,1)::ρ) (r := 2315) (k := 1024) value (by decide)) rfl ha
  obtain ⟨c,p3,hc⟩ := Entry.alu (t := t) (R := R) (M := M) (N := N) (pc := 4963) (w := within x) rfl
    (regImm (ρ := (4456,x+u 1024)::(27,1)::ρ) (r := 4456) (k := 2049) rfl (by decide)) rfl hb
  obtain ⟨d,p4,hd⟩ := Entry.alu (t := t) (R := R) (M := M) (N := N) (pc := 4964) (w := within x) rfl
    (immImmReg (ρ := (4457,within x)::(4456,x+u 1024)::(27,1)::ρ) (a := 1) (b := 0) (r := 4457)
      (by decide) (by decide) rfl)
    (congrArg some (select x)) hc
  obtain ⟨g,p5,hg⟩ := Entry.alu (t := t) (R := R) (M := M) (N := N) (pc := 4965)
    (w := joined f x) rfl
    (regReg (ρ := (4458,within x)::(4457,within x)::(4456,x+u 1024)::(27,1)::ρ) (r := 2288)
      (q := 4458) flag rfl)
    rfl hd
  obtain ⟨z,p6,hz⟩ := Entry.alu (t := t) (R := R) (M := M) (N := N) (pc := 4966)
    (w := leave (joined f x)) rfl
    (regImm (ρ := (4459,joined f x)::(4458,within x)::(4457,within x)::(4456,x+u 1024)::
      (27,1)::ρ) (r := 4459) (k := 0) rfl (by decide))
    rfl hg
  exact ⟨z,p1.before (p2.before (p3.before (p4.before (p5.before p6)))),hz⟩

/-- Instructions 4961 to 4967 when the success flag joined with the range
check is zero: the lane leaves for instruction 5019 with register 27 set. It
writes no memory. -/
theorem exit (value : look ρ 2315 = some x) (flag : look ρ 2288 = some f)
    (fail : joined f x = 0) (hs : Abs s 4961 ρ) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Abs z 5019 (tested x 0 1 ρ) ∧
      look (tested x 0 1 ρ) 27 = some 1 := by
  obtain ⟨a,first,ha⟩ := check (t := t) (R := R) (M := M) (N := N) value flag hs
  rw [fail] at ha
  obtain ⟨z,jump,hz⟩ := taken (P := machine p) (t := t) (R := R) (M := M) (N := N) (v := 1)
    ha (Entry.code t) (dest := 5019) (p := 4460) rfl rfl (by decide)
  exact ⟨z,first.before jump,hz,rfl⟩

/-- A failed draw: the digit register is arbitrary. -/
theorem refuse (value : look ρ 2315 = some x) (flag : look ρ 2288 = some 0)
    (hs : Abs s 4961 ρ) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Abs z 5019 (tested x 0 1 ρ) ∧
      look (tested x 0 1 ρ) 27 = some 1 :=
  exit value flag (joined_failed x) hs

/-- The failure that instructions 4958 and 4959 report: both the success flag
and the digit register are zero. -/
theorem missing (value : look ρ 2315 = some 0) (flag : look ρ 2288 = some 0)
    (hs : Abs s 4961 ρ) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Abs z 5019 (tested 0 0 1 ρ) ∧
      look (tested 0 0 1 ρ) 27 = some 1 :=
  refuse value flag hs

/-- A draw of a 64-bit digit of magnitude above 1024, whatever the success
flag holds. -/
theorem overflow (lo : -2^63 ≤ j) (hi : j < 2^63) (far : j < -1024 ∨ 1024 < j)
    (value : look ρ 2315 = some (u (ofInt 64 j))) (flag : look ρ 2288 = some f)
    (hs : Abs s 4961 ρ) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Abs z 5019 (tested (u (ofInt 64 j)) 0 1 ρ) ∧
      look (tested (u (ofInt 64 j)) 0 1 ρ) 27 = some 1 :=
  exit value flag (joined_far (within_fail (outOfRange lo hi far))) hs

/-- Instructions 4961 to 4967 on a successful draw of a digit of magnitude at
most 1024: the lane falls through to instruction 4968. -/
theorem pass (lo : -1024 ≤ j) (hi : j ≤ 1024)
    (value : look ρ 2315 = some (u (ofInt 64 j))) (flag : look ρ 2288 = some 1)
    (hs : Abs s 4961 ρ) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Abs z 4968 (tested (u (ofInt 64 j)) 1 0 ρ) := by
  obtain ⟨a,first,ha⟩ := check (t := t) (R := R) (M := M) (N := N) value flag hs
  rw [joined_pass (within_pass (inRange lo hi))] at ha
  obtain ⟨z,next,hz⟩ := fall (P := machine p) (t := t) (R := R) (M := M) (N := N)
    ha (Entry.code t) (dest := 5019) (p := 4460) rfl rfl
  exact ⟨z,first.before next,hz⟩

/-! ## Instructions 4968 to 4973: the store of the lane leader -/

/-- Registers at instruction 4974. The lane leader also holds the row offset
and the address of its store. -/
def stored (t : Id p) (i : ℕ) (x : UInt64) (ρ : SymRegs) : SymRegs :=
  if lane t = 0 then
    (4464,addPtr p.out.addr (8*word t (i+1)))::(4463,u (8*((i+1)*1024)))::
      (4462,u ((i+1)*1024))::(4461,0)::tested x 1 0 ρ
  else (4461,1)::tested x 1 0 ρ

/-- The bytes that the lane writes: the word of row `i+1` on the lane leader
and nothing on the other lanes. -/
def target (t : Id p) (i : ℕ) : WriteSet :=
  if lane t = 0 then p.out.field 8 (word t (i+1)) else blank

theorem target_leader (h : lane t = 0) : target t i = p.out.field 8 (word t (i+1)) :=
  ite_eq_left h

theorem target_other (h : lane t ≠ 0) : target t i = blank := ite_eq_right h

/-- Register 4461 tells the lane leader from the other lanes. -/
theorem look_leader : look (stored t i x ρ) 4461 = some (if lane t = 0 then 0 else 1) := by
  unfold stored
  split
  · rfl
  · rfl

theorem look_set : look (stored t i x ρ) 27 = some 1 := by
  unfold stored tested
  split <;> rfl

/-- The registers outside 27 and 4456 to 4464 keep the value listed before. -/
theorem look_stored (h : r ≠ 27) (lo : r < 4456 ∨ 4464 < r) :
    look (stored t i x ρ) r = look ρ r := by
  have e : ∀ a, a ≠ r → Nat.beq a r = false := by
    intro a ha
    cases hb : Nat.beq a r
    · rfl
    · exact (ha (Nat.eq_of_beq_eq_true hb)).elim
  have keep := look_tested (x := x) (a := 1) (g := 0) (ρ := ρ) h (by omega)
  unfold stored
  split
  · simp only [look]
    rw [e 4464 (by omega),e 4463 (by omega),e 4462 (by omega),e 4461 (by omega)]
    exact keep
  · simp only [look]
    rw [e 4461 (by omega)]
    exact keep

/-- Instructions 4968 to 4973 after a passed check. -/
theorem keep (fit : p.out.Fits p.heap n) (admit : (launch p).Admits gadget_kernel)
    (a : Active t) (hn : span ≤ n) (hi : i < 30)
    (leader : look ρ 187 = some (u (lane t)))
    (base : look ρ 192 = some (addPtr p.out.addr (8*(rows+coeff t))))
    (digit : look ρ 2258 = some (u (i+1)))
    (value : look ρ 2315 = some (u v))
    (mem : lane t = 0 → p.out.initialized N 8 (word t (i+1)) v)
    (hs : Abs s 4968 (tested (u v) 1 0 ρ)) :
    ∃ z, Lane (machine p) t R M N s z (target t i) ∧ Abs z 4974 (stored t i (u v) ρ) := by
  obtain ⟨b,p1,hb⟩ := Entry.alu (t := t) (R := R) (M := M) (N := N) (pc := 4968)
    (w := if lane t = 0 then 0 else 1) rfl
    (regImm (ρ := tested (u v) 1 0 ρ) (r := 187) (k := 0) leader (by decide))
    (congrArg some (leaderWord t)) hs
  by_cases h : lane t = 0
  · rw [target_leader h]
    have e : stored t i (u v) ρ =
        (4464,addPtr p.out.addr (8*word t (i+1)))::(4463,u (8*((i+1)*1024)))::
          (4462,u ((i+1)*1024))::(4461,0)::tested (u v) 1 0 ρ := ite_eq_left h
    rw [e]
    rw [ite_eq_left h] at hb
    obtain ⟨c,p2,hc⟩ := fall (P := machine p) (t := t) (R := R) (M := M) (N := N)
      hb (Entry.code t) (dest := 4974) (p := 4461) rfl rfl
    obtain ⟨d,p3,hd⟩ := Entry.alu (t := t) (R := R) (M := M) (N := N) (pc := 4970)
      (w := u ((i+1)*1024)) rfl
      (regImm (ρ := (4461,0)::tested (u v) 1 0 ρ) (r := 2258) (k := 10) digit (by decide))
      (congrArg some (shiftWord (by omega))) hc
    obtain ⟨g,p4,hg⟩ := Entry.alu (t := t) (R := R) (M := M) (N := N) (pc := 4971)
      (w := u (8*((i+1)*1024))) rfl
      (regImm (ρ := (4462,u ((i+1)*1024))::(4461,0)::tested (u v) 1 0 ρ) (r := 4462) (k := 8)
        rfl (by decide))
      (congrArg some (stride (by omega) (by decide))) hd
    obtain ⟨q,p5,hq⟩ := Entry.alu (t := t) (R := R) (M := M) (N := N) (pc := 4972)
      (w := addPtr p.out.addr (8*word t (i+1))) rfl
      (regReg (ρ := (4463,u (8*((i+1)*1024)))::(4462,u ((i+1)*1024))::(4461,0)::
        tested (u v) 1 0 ρ) (r := 192) (q := 4463) base rfl)
      (congrArg some (rowAddress t (i+1))) hg
    obtain ⟨z,p6,hz⟩ := put (t := t) (R := R) (M := M) (N := N) (pc := 4973)
      (ρ := (4464,addPtr p.out.addr (8*word t (i+1)))::(4463,u (8*((i+1)*1024)))::
        (4462,u ((i+1)*1024))::(4461,0)::tested (u v) 1 0 ρ) fit admit
      (word_fits a (show i+1 < count by unfold count; omega) hn) rfl rfl value (mem h) hq
    exact ⟨z,p1.before (p2.before (p3.before (p4.before (p5.before p6)))),hz⟩
  · rw [target_other h]
    have e : stored t i (u v) ρ = (4461,1)::tested (u v) 1 0 ρ := ite_eq_right h
    rw [e]
    rw [ite_eq_right h] at hb
    obtain ⟨z,p2,hz⟩ := taken (P := machine p) (t := t) (R := R) (M := M) (N := N) (v := 1)
      hb (Entry.code t) (dest := 4974) (p := 4461) rfl rfl (by decide)
    exact ⟨z,p1.before p2,hz⟩

/-- Instructions 4961 to 4973 on a successful draw of a digit `j` of magnitude
at most 1024. The lane arrives at instruction 4974 with the lane flag in
register 4461: zero on the lane leader and one on the other lanes. The lane
leader stores the digit to word `word t (i+1)` of `out->x`, at the address
`out+8*(139264+coeff t+1024*(i+1))`, and the other lanes write nothing. -/
theorem save (fit : p.out.Fits p.heap n) (admit : (launch p).Admits gadget_kernel)
    (a : Active t) (hn : span ≤ n) (hi : i < 30) (lo : -1024 ≤ j) (up : j ≤ 1024)
    (leader : look ρ 187 = some (u (lane t)))
    (base : look ρ 192 = some (addPtr p.out.addr (8*(rows+coeff t))))
    (digit : look ρ 2258 = some (u (i+1)))
    (value : look ρ 2315 = some (u (ofInt 64 j)))
    (flag : look ρ 2288 = some 1)
    (mem : lane t = 0 → p.out.initialized N 8 (word t (i+1)) (ofInt 64 j))
    (hs : Abs s 4961 ρ) :
    ∃ z, Lane (machine p) t R M N s z (target t i) ∧
      Abs z 4974 (stored t i (u (ofInt 64 j)) ρ) ∧
      look (stored t i (u (ofInt 64 j)) ρ) 4461 = some (if lane t = 0 then 0 else 1) ∧
      look (stored t i (u (ofInt 64 j)) ρ) 2315 = some (u (ofInt 64 j)) ∧
      look (stored t i (u (ofInt 64 j)) ρ) 2258 = some (u (i+1)) := by
  obtain ⟨b,first,hb⟩ := pass (t := t) (R := R) (M := M) (N := N) lo up value flag hs
  obtain ⟨z,rest,hz⟩ := keep (R := R) (M := M) fit admit a hn hi leader base digit value mem hb
  exact ⟨z,first.before rest,hz,look_leader,
    (look_stored (by decide) (by decide)).trans value,
    (look_stored (by decide) (by decide)).trans digit⟩

/-! ## Instructions 5017 and 5018: the last store -/

/-- Instructions 5017 and 5018: the lane stores the word in register 2248 to
word `word t 0` of `out->x`, at the address `out+8*(139264+coeff t)`, clears
register 27 and arrives at instruction 5019. -/
theorem lastWord (fit : p.out.Fits p.heap n) (admit : (launch p).Admits gadget_kernel)
    (a : Active t) (hn : span ≤ n)
    (ptr : look ρ 23 = some (addPtr p.out.addr (8*coeff t)))
    (value : look ρ 2248 = some (u v))
    (mem : p.out.initialized N 8 (word t 0) v) (hs : Abs s 5017 ρ) :
    ∃ z, Lane (machine p) t R M N s z (p.out.field 8 (word t 0)) ∧
      Abs z 5019 ((27,0)::ρ) := by
  have hx : src ρ (.disp 23 64 (Int.ofNat 1114112)) =
      some (addPtr p.out.addr (8*word t 0)) := by
    change (look ρ 23).map (fun x => off x 1114112) = _
    rw [ptr,Option.map_some,off_eq,lastAddress]
  obtain ⟨b,first,hb⟩ := put (t := t) (R := R) (M := M) (N := N) (pc := 5017) fit admit
    (word_fits a (show 0 < count by decide) hn) rfl hx value mem hs
  obtain ⟨z,rest,hz⟩ := Entry.alu (t := t) (R := blank) (M := M) (N := N) (pc := 5018) (w := 0) rfl
    (imm (ρ := ρ) (k := 0) (by decide)) rfl hb
  have both := first.follow rest (fun _ h => h.elim) (fun _ _ h => h)
  simp only [blank,or_false] at both
  exact ⟨z,both,hz⟩

/-- The last store of the signed value `x`. -/
theorem last {x : ℤ} (fit : p.out.Fits p.heap n) (admit : (launch p).Admits gadget_kernel)
    (a : Active t) (hn : span ≤ n)
    (ptr : look ρ 23 = some (addPtr p.out.addr (8*coeff t)))
    (value : look ρ 2248 = some (u (ofInt 64 x)))
    (mem : p.out.initialized N 8 (word t 0) (ofInt 64 x)) (hs : Abs s 5017 ρ) :
    ∃ z, Lane (machine p) t R M N s z (p.out.field 8 (word t 0)) ∧
      Abs z 5019 ((27,0)::ρ) ∧ look ((27,0)::ρ) 27 = some 0 := by
  obtain ⟨z,lane,hz⟩ := lastWord (R := R) (M := M) fit admit a hn ptr value mem hs
  exact ⟨z,lane,hz,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitStore
