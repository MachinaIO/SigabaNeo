import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTieReadSites

/-!
# The tail branches after a ballot of `gadget_kernel`

Each of the two sampling sites of the kernel ends its ballot with the same
decision. The broadcast bit of the group says whether the draw was accepted.
A rejected draw compares the cursor of register 193 with the 896 attempts of
the tape and either starts the next ballot or leaves through the capacity
exit. A ballot without an active lane first advances the cursor by eight.

* Instructions 2486 to 2493 belong to the lift. The bit is in register 2241.
  An accepted draw ends at instruction 2494, a retry at instruction 225 and
  an exhausted tape at instruction 5019. The empty ballot enters at
  instruction 2489.
* Instructions 4950 to 4960 belong to a digit. The bit is in register 4451.
  An accepted draw ends at instruction 4961 with one in register 2288 and
  the value of register 2568 in register 2315. A retry ends at instruction
  2679 and an exhausted tape at instruction 4961, both with zero in
  registers 2288 and 2315. The empty ballot enters at instruction 4955.

## How to use

* `liftAccept`, `liftRetry` and `liftEmpty` run the lift site, `digitAccept`,
  `digitRetry` and `digitEmpty` the digit site. `liftTail` and `digitTail`
  are the shared comparison from instructions 2490 and 4956.
* The cursor `k` is the value of register 193 at the entry. After a tie the
  cursor is already advanced, so `liftRetry` and `digitRetry` allow `k = 896`.
  The empty ballot needs `k < 896` and compares `k+8`.
* `next k a b` is the instruction that follows the comparison: `a` when
  `k < 896` and `b` otherwise. `next_retry` and `next_exhausted` rewrite it.
* The final state lists the new registers in front of the old ones. The
  frame `ρ` is arbitrary. `lifted_keep`, `digited_keep`, `chosen_keep` and
  `White.Entry.look_skip` show that every other register keeps its value.

Every step has an empty write set, so memory is unchanged. The steps apply
to any machine that runs the decoded body. The ballot before a site and the
code at the exits are not part of this file.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Retry
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open White.Entry (look_skip)
open Read (attempts)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {ρ : SymRegs} {C : List PInstr} {pc k : ℕ} {x y : UInt64}

/-! ## Single instructions -/

/-- The 32-bit test whether the broadcast bit is zero. -/
theorem test {b d : Reg} {f : UInt64} (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (hi : C[pc]? = some (none,.alu (.setp .eq 32 true) d [.reg b,.imm 0]))
    (hb : look ρ b = some x) (hf : (if x.toNat % 2^32 = 0 % 2^32 then 1 else 0) = f.toNat) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((d,f)::ρ) := by
  apply aluStep h hc hi rfl [x.toNat,0] _ rfl
  · rw [alu_setp_eq_32]
    exact hf
  · simp [TState.val,h.2.2 _ _ hb]

/-- A 32-bit addition of a constant that does not wrap. -/
theorem bump {a d : Reg} {c n : ℕ} (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (hi : C[pc]? = some (none,.alu (.add 32) d [.reg a,.imm c]))
    (ha : look ρ a = some (u n)) (hn : n+c < 2^32) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((d,u (n+c))::ρ) := by
  have e : (u n).toNat = n := toNat_ofNat_lt (by omega)
  apply aluStep h hc hi rfl [n,c] _ rfl
  · rw [toNat_ofNat_lt (by omega)]
    change (n+c) % 2^32 = n+c
    exact Nat.mod_eq_of_lt hn
  · simp [TState.val,h.2.2 _ _ ha,e]

/-- The unsigned 32-bit comparison of a small word with a constant. -/
theorem below {a d : Reg} {c n : ℕ} {f : UInt64} (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (hi : C[pc]? = some (none,.alu (.setp .lt 32 false) d [.reg a,.imm c]))
    (ha : look ρ a = some (u n)) (hn : n < 2^32) (hb : c < 2^32)
    (hf : (if n < c then 1 else 0) = f.toNat) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((d,f)::ρ) := by
  have e : (u n).toNat = n := toNat_ofNat_lt (by omega)
  apply aluStep h hc hi rfl [n,c] _ rfl
  · rw [← hf]
    change (if Cmp.on .lt 32 false n c then 1 else 0) = _
    simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,decide_eq_true_eq,
      Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hb]
    split_ifs <;> first | rfl | omega
  · simp [TState.val,h.2.2 _ _ ha,e]

/-- A move of a constant. -/
theorem constant {d : Reg} {c : ℕ} (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (hi : C[pc]? = some (none,.alu .mov d [.imm c])) (hn : c < 2^64) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((d,u c)::ρ) := by
  apply aluStep h hc hi rfl [c] _ rfl
  · exact (toNat_ofNat_lt hn).symm
  · simp [TState.val]

/-- A move of a register. -/
theorem copy {a d : Reg} (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (hi : C[pc]? = some (none,.alu .mov d [.reg a])) (ha : look ρ a = some x) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((d,x)::ρ) := by
  apply aluStep h hc hi rfl [x.toNat] _ rfl
  · rfl
  · simp [TState.val,h.2.2 _ _ ha]

/-- An unconditional branch. -/
theorem goto {dest : ℕ} (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (hi : C[pc]? = some (none,.bra dest)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z dest ρ :=
  branch h hc hi rfl

/-! ## The comparison with the capacity -/

/-- The predicate of the comparison: one while a further ballot may start. -/
def flag (k : ℕ) : UInt64 := if k < attempts then 1 else 0

/-- The instruction after the comparison of the cursor `k`. -/
def next (k a b : ℕ) : ℕ := if k < attempts then a else b

theorem next_retry {a b : ℕ} (hk : k < attempts) : next k a b = a := ite_eq_left hk

theorem next_exhausted {a b : ℕ} (hk : attempts ≤ k) : next k a b = b :=
  ite_eq_right (Nat.not_lt.mpr hk)

theorem flag_retry (hk : k < attempts) : flag k = 1 := ite_eq_left hk

theorem flag_exhausted (hk : attempts ≤ k) : flag k = 0 := ite_eq_right (Nat.not_lt.mpr hk)

private theorem flagWord : (if k+1 < 897 then 1 else 0) = (flag k).toNat := by
  unfold flag attempts
  split_ifs <;> first | rfl | omega

/-! ## Instructions 2486 to 2493 -/

/-- Registers 2244 and 2245 after the comparison of the cursor `k`. -/
def lifted (k : ℕ) : SymRegs := [(2245,flag k),(2244,u (k+1))]

theorem lifted_keep {r : ℕ} (hr : r < 2244 ∨ 2245 < r) :
    look (lifted k ++ ρ) r = look ρ r := by
  simp only [lifted,List.cons_append,List.nil_append]
  rw [look_skip (by omega),look_skip (by omega)]

/-- Instructions 2490 to 2493 with the cursor `k` in register 193. -/
theorem liftTail (hc : (P.env t).code = gadget_kernel.body) (h : Abs s 2490 ρ)
    (cur : look ρ 193 = some (u k)) (hk : k+1 < 2^32) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (next k 225 5019) (lifted k ++ ρ) := by
  obtain ⟨a,la,ha⟩ := bump (R := R) (M := M) (N := N) (d := 2244) (c := 1) h hc rfl cur hk
  obtain ⟨b,lb,hb⟩ := below (R := R) (M := M) (N := N) (d := 2245) (c := 897) (n := k+1)
    (f := flag k) ha hc rfl rfl hk (by decide) flagWord
  by_cases lt : k < attempts
  · obtain ⟨z,lz,hz⟩ := taken (R := R) (M := M) (N := N) (dest := 225) (p := 2245)
      (v := flag k) hb hc rfl rfl (by rw [flag_retry lt]; decide)
    rw [next_retry lt]
    exact ⟨z,la.before (lb.before lz),hz⟩
  · have ge : attempts ≤ k := Nat.not_lt.mp lt
    have zero : look ((2245,flag k)::(2244,u (k+1))::ρ) 2245 = some 0 := by
      rw [flag_exhausted ge]
      rfl
    obtain ⟨c,lc,hc'⟩ := fall (R := R) (M := M) (N := N) (dest := 225) (p := 2245)
      hb hc rfl zero
    obtain ⟨z,lz,hz⟩ := goto (R := R) (M := M) (N := N) (dest := 5019) hc' hc rfl
    rw [next_exhausted ge]
    exact ⟨z,la.before (lb.before (lc.before lz)),hz⟩

/-- Instructions 2486 to 2488 of an accepted lift: the lane continues at
instruction 2494 and only the predicate register 2243 is new. -/
theorem liftAccept (hc : (P.env t).code = gadget_kernel.body) (h : Abs s 2486 ρ)
    (bit : look ρ 2241 = some 1) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 2494 ((2243,0)::ρ) := by
  obtain ⟨a,la,ha⟩ := test (R := R) (M := M) (N := N) (d := 2243) (f := 0) h hc rfl bit rfl
  obtain ⟨b,lb,hb⟩ := fall (R := R) (M := M) (N := N) (dest := 2490) (p := 2243) ha hc rfl rfl
  obtain ⟨z,lz,hz⟩ := goto (R := R) (M := M) (N := N) (dest := 2494) hb hc rfl
  exact ⟨z,la.before (lb.before lz),hz⟩

/-- Instructions 2486 to 2493 of a rejected lift whose cursor `k` is already
past the tie words: the lane starts the next ballot at instruction 225 when
`k < 896` and leaves through instruction 5019 when `k = 896`. -/
theorem liftRetry (hc : (P.env t).code = gadget_kernel.body) (h : Abs s 2486 ρ)
    (bit : look ρ 2241 = some 0) (cur : look ρ 193 = some (u k)) (hk : k ≤ attempts) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (next k 225 5019) (lifted k ++ (2243,1)::ρ) := by
  unfold attempts at hk
  obtain ⟨a,la,ha⟩ := test (R := R) (M := M) (N := N) (d := 2243) (f := 1) h hc rfl bit rfl
  obtain ⟨b,lb,hb⟩ := taken (R := R) (M := M) (N := N) (dest := 2490) (p := 2243) (v := 1)
    ha hc rfl rfl (by decide)
  obtain ⟨z,lz,hz⟩ := liftTail (R := R) (M := M) (N := N) (k := k) hc hb
    (by rw [look_skip (by decide)]; exact cur) (by omega)
  exact ⟨z,la.before (lb.before lz),hz⟩

/-- Instructions 2489 to 2493 of a ballot without an active lane: the cursor
advances from `k` to `k+8`. The lane starts the next ballot at instruction
225 when `k+8 < 896` and leaves through instruction 5019 otherwise. -/
theorem liftEmpty (hc : (P.env t).code = gadget_kernel.body) (h : Abs s 2489 ρ)
    (cur : look ρ 193 = some (u k)) (hk : k < attempts) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (next (k+8) 225 5019) (lifted (k+8) ++ (193,u (k+8))::ρ) := by
  unfold attempts at hk
  obtain ⟨a,la,ha⟩ := bump (R := R) (M := M) (N := N) (d := 193) (c := 8) h hc rfl cur
    (by omega)
  obtain ⟨z,lz,hz⟩ := liftTail (R := R) (M := M) (N := N) (k := k+8) hc ha rfl (by omega)
  exact ⟨z,la.before lz,hz⟩

/-! ## Instructions 4950 to 4960 -/

/-- Registers 4453, 2288 and 2315 after the first three instructions of the
site: the predicate `f` of a zero bit, the status of an accepted draw and
the value `x` of register 2568. -/
def chosen (f x : UInt64) : SymRegs := [(2315,x),(2288,1),(4453,f)]

/-- Registers 4454, 4455, 2288 and 2315 after the comparison of the cursor
`k`. Registers 2288 and 2315 hold zero. -/
def digited (k : ℕ) : SymRegs :=
  [(2315,0),(2288,0),(4455,flag k),(4454,u (k+1))]

theorem chosen_keep {f : UInt64} {r : ℕ} (hr : r ≠ 2288 ∧ r ≠ 2315 ∧ r ≠ 4453) :
    look (chosen f x ++ ρ) r = look ρ r := by
  simp only [chosen,List.cons_append,List.nil_append]
  rw [look_skip (by omega),look_skip (by omega),look_skip (by omega)]

theorem digited_keep {r : ℕ} (hr : r ≠ 2288 ∧ r ≠ 2315 ∧ r ≠ 4454 ∧ r ≠ 4455) :
    look (digited k ++ ρ) r = look ρ r := by
  simp only [digited,List.cons_append,List.nil_append]
  rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega)]

/-- An accepted digit has status one and the value of register 2568. -/
theorem chosen_words {f : UInt64} :
    look (chosen f x ++ ρ) 2288 = some 1 ∧ look (chosen f x ++ ρ) 2315 = some x :=
  ⟨rfl,rfl⟩

/-- A rejected digit has status zero and the value zero. -/
theorem digited_words :
    look (digited k ++ ρ) 2288 = some 0 ∧ look (digited k ++ ρ) 2315 = some 0 :=
  ⟨rfl,rfl⟩

/-- Instructions 4950 to 4952 with the bit `b` in register 4451. -/
private theorem digitHead {b f : UInt64} (hc : (P.env t).code = gadget_kernel.body)
    (h : Abs s 4950 ρ) (bit : look ρ 4451 = some b) (val : look ρ 2568 = some x)
    (hf : (if b.toNat % 2^32 = 0 % 2^32 then 1 else 0) = f.toNat) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 4953 (chosen f x ++ ρ) := by
  obtain ⟨a,la,ha⟩ := test (R := R) (M := M) (N := N) (d := 4453) (f := f) h hc rfl bit hf
  obtain ⟨c,lc,hc'⟩ := constant (R := R) (M := M) (N := N) (d := 2288) (c := 1) ha hc rfl
    (by decide)
  obtain ⟨z,lz,hz⟩ := copy (R := R) (M := M) (N := N) (d := 2315) (a := 2568) (x := x)
    hc' hc rfl (by rw [look_skip (by decide),look_skip (by decide)]; exact val)
  exact ⟨z,la.before (lc.before lz),hz⟩

/-- Instructions 4956 to 4960 with the cursor `k` in register 193. -/
theorem digitTail (hc : (P.env t).code = gadget_kernel.body) (h : Abs s 4956 ρ)
    (cur : look ρ 193 = some (u k)) (hk : k+1 < 2^32) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (next k 2679 4961) (digited k ++ ρ) := by
  obtain ⟨a,la,ha⟩ := bump (R := R) (M := M) (N := N) (d := 4454) (c := 1) (n := k) h hc rfl
    cur hk
  obtain ⟨b,lb,hb⟩ := below (R := R) (M := M) (N := N) (d := 4455) (c := 897) (n := k+1)
    (f := flag k) ha hc rfl rfl hk (by decide) flagWord
  obtain ⟨c,lc,hc'⟩ := constant (R := R) (M := M) (N := N) (d := 2288) (c := 0) hb hc rfl
    (by decide)
  obtain ⟨d,ld,hd⟩ := constant (R := R) (M := M) (N := N) (d := 2315) (c := 0) hc' hc rfl
    (by decide)
  have hd' : Abs d 4960 ((2315,0)::(2288,0)::(4455,flag k)::(4454,u (k+1))::ρ) := hd
  by_cases lt : k < attempts
  · obtain ⟨z,lz,hz⟩ := taken (R := R) (M := M) (N := N) (dest := 2679) (p := 4455)
      (v := flag k) hd' hc rfl rfl (by rw [flag_retry lt]; decide)
    rw [next_retry lt]
    exact ⟨z,la.before (lb.before (lc.before (ld.before lz))),hz⟩
  · have ge : attempts ≤ k := Nat.not_lt.mp lt
    have zero : look ((2315,0)::(2288,0)::(4455,flag k)::(4454,u (k+1))::ρ) 4455 = some 0 := by
      rw [flag_exhausted ge]
      rfl
    obtain ⟨z,lz,hz⟩ := fall (R := R) (M := M) (N := N) (dest := 2679) (p := 4455)
      hd' hc rfl zero
    rw [next_exhausted ge]
    exact ⟨z,la.before (lb.before (lc.before (ld.before lz))),hz⟩

/-- Instructions 4950 to 4954 of an accepted digit: the lane continues at
instruction 4961 with status one in register 2288 and the value `x` of
register 2568 in register 2315. -/
theorem digitAccept (hc : (P.env t).code = gadget_kernel.body) (h : Abs s 4950 ρ)
    (bit : look ρ 4451 = some 1) (val : look ρ 2568 = some x) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 4961 (chosen 0 x ++ ρ) := by
  obtain ⟨a,la,ha⟩ := digitHead (R := R) (M := M) (N := N) (f := 0) hc h bit val rfl
  obtain ⟨b,lb,hb⟩ := fall (R := R) (M := M) (N := N) (dest := 4956) (p := 4453) ha hc rfl rfl
  obtain ⟨z,lz,hz⟩ := goto (R := R) (M := M) (N := N) (dest := 4961) hb hc rfl
  exact ⟨z,la.before (lb.before lz),hz⟩

/-- Instructions 4950 to 4960 of a rejected digit whose cursor `k` is already
past the tie words: the lane starts the next ballot at instruction 2679 when
`k < 896` and continues at instruction 4961 when `k = 896`. Either way
registers 2288 and 2315 hold zero. -/
theorem digitRetry (hc : (P.env t).code = gadget_kernel.body) (h : Abs s 4950 ρ)
    (bit : look ρ 4451 = some 0) (val : look ρ 2568 = some x)
    (cur : look ρ 193 = some (u k)) (hk : k ≤ attempts) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (next k 2679 4961) (digited k ++ (chosen 1 x ++ ρ)) := by
  unfold attempts at hk
  obtain ⟨a,la,ha⟩ := digitHead (R := R) (M := M) (N := N) (f := 1) hc h bit val rfl
  obtain ⟨b,lb,hb⟩ := taken (R := R) (M := M) (N := N) (dest := 4956) (p := 4453) (v := 1)
    ha hc rfl rfl (by decide)
  obtain ⟨z,lz,hz⟩ := digitTail (R := R) (M := M) (N := N) (k := k) hc hb
    (by rw [chosen_keep (by decide)]; exact cur) (by omega)
  exact ⟨z,la.before (lb.before lz),hz⟩

/-- Instructions 4955 to 4960 of a ballot without an active lane: the cursor
advances from `k` to `k+8`. The lane starts the next ballot at instruction
2679 when `k+8 < 896` and continues at instruction 4961 otherwise. Either
way registers 2288 and 2315 hold zero. -/
theorem digitEmpty (hc : (P.env t).code = gadget_kernel.body) (h : Abs s 4955 ρ)
    (cur : look ρ 193 = some (u k)) (hk : k < attempts) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (next (k+8) 2679 4961) (digited (k+8) ++ (193,u (k+8))::ρ) := by
  unfold attempts at hk
  obtain ⟨a,la,ha⟩ := bump (R := R) (M := M) (N := N) (d := 193) (c := 8) h hc rfl cur
    (by omega)
  obtain ⟨z,lz,hz⟩ := digitTail (R := R) (M := M) (N := N) (k := k+8) hc ha rfl (by omega)
  exact ⟨z,la.before lz,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Retry
