import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetEntryInput

/-!
# The status block of `gadget_kernel` up to its atomic maximum

Every lane that ends its work arrives at instruction 5019 with `tid.x` in
register 2, the address of its output word in register 23, the range flag of
its target word in register 25 and the pending verdict in register 27.
Instructions 5019 to 5022 send every lane other than the first of its
coefficient to the final `exit` at instruction 5175. The leader leaves for
instruction 5069 at instruction 5024 when the verdict is zero. Otherwise
instructions 5025 to 5035 select the status that it reports and form the
address of the status word of the output, and the lane stands at the atomic
maximum of instruction 5036.

The registers on arrival are arbitrary. The block writes only registers from
4493 on, so every lower register keeps its value.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Status
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Entry (Params Id machine launch lane Input Bounded statusIndex)

variable {p : Params} {t : Id p} {s : Thread} {ρ σ : SymRegs} {R : WriteSet} {N : Mem}
  {tgt ap : ℕ → ℕ} {st pc : ℕ} {c : UInt64}

/-! The lookups below walk more than 5000 instructions of the decoded body. -/

section Code

set_option maxRecDepth 32768

theorem tidCode : gadget_kernel.body[5019]? = some (none,.alu .mov 4493 [.reg 2]) := rfl

theorem laneCode :
    gadget_kernel.body[5020]? = some (none,.alu (.and 32) 4494 [.reg 4493,.imm 7]) := rfl

theorem leaderCode : gadget_kernel.body[5021]? =
    some (none,.alu (.setp .ne 32 true) 4495 [.reg 4494,.imm 0]) := rfl

theorem leaderJump : gadget_kernel.body[5022]? = some (some (4495,true),.bra 5175) := rfl

theorem verdictCode : gadget_kernel.body[5023]? = some (none,.alu (.not 1) 4496 [.reg 27]) := rfl

theorem verdictJump : gadget_kernel.body[5024]? = some (some (4496,true),.bra 5069) := rfl

theorem rangeCode : gadget_kernel.body[5025]? = some (none,.alu .mov 4497 [.imm 2]) := rfl

theorem rangeJump : gadget_kernel.body[5026]? = some (some (25,true),.bra 5033) := rfl

theorem drawCode : gadget_kernel.body[5027]? =
    some (none,.ld .weak (.sp .param) 8 [4498] (.imm 262144)) := rfl

theorem drawCopy : gadget_kernel.body[5028]? = some (none,.alu .mov 4499 [.reg 4498]) := rfl

theorem proposalCode : gadget_kernel.body[5029]? =
    some (none,.alu (.add 64) 4500 [.reg 4499,.imm 1880064]) := rfl

theorem proposalLoad : gadget_kernel.body[5030]? =
    some (none,.ld .weak (.sp .global) 4 [4501] (.disp 4500 64 0)) := rfl

theorem zeroCode : gadget_kernel.body[5031]? =
    some (none,.alu (.setp .eq 32 true) 4502 [.reg 4501,.imm 0]) := rfl

theorem selectCode : gadget_kernel.body[5032]? =
    some (none,.alu .selp 4497 [.imm 1,.reg 4501,.reg 4502]) := rfl

theorem outCode : gadget_kernel.body[5033]? =
    some (none,.ld .weak (.sp .param) 8 [4503] (.imm 1310720)) := rfl

theorem outCopy : gadget_kernel.body[5034]? = some (none,.alu .mov 4504 [.reg 4503]) := rfl

theorem wordCode : gadget_kernel.body[5035]? =
    some (none,.alu (.add 64) 4505 [.reg 4504,.imm 1368064]) := rfl

theorem atomCode : gadget_kernel.body[5036]? =
    some (none,.atom (.strong (.relaxed,.relaxed) .gpu) (.sp .global) 4
      (.alu (.max 32 false)) 4506 (.disp 4505 64 0) [.reg 4497]) := rfl

end Code

/-! ## Registers that survive the block -/

/-- Every register below the scratch registers of the block has the same
entry in both files. -/
def Keeps (ρ σ : SymRegs) := ∀ r < 4493, look σ r = look ρ r

theorem Keeps.refl (ρ : SymRegs) : Keeps ρ ρ := fun _ _ => rfl

theorem Keeps.push (k : Keeps ρ σ) {d : ℕ} (hd : 4493 ≤ d) (v : UInt64) :
    Keeps ρ ((d,v)::σ) := by
  intro r hr
  have e : Nat.beq d r = false := by
    cases hb : Nat.beq d r
    · rfl
    · have := Nat.eq_of_beq_eq_true hb
      omega
  rw [look,e]
  exact k r hr

theorem Keeps.get (k : Keeps ρ σ) {r : ℕ} {v : UInt64} (hr : r < 4493)
    (h : look ρ r = some v) : look σ r = some v :=
  (k r hr).trans h

/-! ## Single instructions on an arbitrary register file -/

/-- An arithmetic instruction whose symbolic value is defined. -/
theorem alu {o : AluOp} {d : ℕ} {as : List (Src Reg)} {v : UInt64} (hs : Abs s pc ρ)
    (hc : gadget_kernel.body[pc]? = some (none,.alu o d as))
    (hv : (sources ρ as).bind (eval o) = some v) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z (pc+1) ((d,v)::ρ) := by
  obtain ⟨xs,hx,ho⟩ := Option.bind_eq_some_iff.mp hv
  exact Entry.alu hc hx ho hs

/-- A scalar load with a certificate for the supplied memory. -/
theorem load {sp : Win} {w d : ℕ} {a : Src Reg} {x v : UInt64} (hs : Abs s pc ρ)
    (hc : gadget_kernel.body[pc]? = some (none,.ld .weak sp w [d] a))
    (hx : src ρ a = some x)
    (ld : Load ((machine p).env t) R (machine p).init sp w x.toNat v.toNat) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z (pc+1) ((d,v)::ρ) := by
  have line : ((machine p).env t).code[s.pc]? = some (none,.ld .weak sp w [d] a) := by
    rw [Entry.code t,hs.2.1]
    exact hc
  exact ⟨_,Lane.load hs.1 line (src_ok hs (Entry.window t) hx) ld,hs.set d v⟩

/-- The value of a one-operand instruction on a register of the file. -/
theorem unary {o : AluOp} {r : ℕ} {x : UInt64} (h : look ρ r = some x) :
    (sources ρ [.reg r]).bind (eval o) = eval o [x] := by
  change ((look ρ r).bind fun y => some [y]).bind (eval o) = _
  rw [h]
  rfl

/-! ## The leader test -/

theorem laneWord : ∀ k : Fin 64,
    (low32 (u k.val &&& UInt64.ofNat 7)).toNat % 2^32 = k.val % 8 := by
  decide

/-- The flag of instruction 5021: zero exactly on the first lane of a coefficient. -/
def follows (t : Id p) : UInt64 := if lane t = 0 then 0 else 1

theorem followsWord (t : Id p) :
    (if (low32 (u t.2.val &&& UInt64.ofNat 7)).toNat % 2^32 = (UInt64.ofNat 0).toNat % 2^32
      then (0 : UInt64) else 1) = follows t := by
  rw [laneWord t.2,← Entry.lane_eq]
  rfl

/-- Registers after the leader test. -/
def tested (t : Id p) (ρ : SymRegs) : SymRegs :=
  (4495,follows t)::(4494,low32 (u t.2.val &&& UInt64.ofNat 7))::(4493,u t.2.val)::ρ

theorem tested_keeps (t : Id p) (ρ : SymRegs) : Keeps ρ (tested t ρ) :=
  (((Keeps.refl ρ).push (by decide) _).push (by decide) _).push (by decide) _

/-- Instructions 5019 to 5021. -/
theorem test (hs : Abs s 5019 ρ) (tid : look ρ 2 = some (u t.2.val)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 5022 (tested t ρ) := by
  obtain ⟨a,first,ha⟩ := alu (t := t) (R := R) (N := N) hs tidCode
    (v := u t.2.val) ((unary tid).trans rfl)
  obtain ⟨b,second,hb⟩ := alu (t := t) (R := R) (N := N) ha laneCode
    (v := low32 (u t.2.val &&& UInt64.ofNat 7)) rfl
  obtain ⟨z,third,hz⟩ := alu (t := t) (R := R) (N := N) hb leaderCode
    (v := follows t) (congrArg some (followsWord t))
  exact ⟨z,first.before (second.before third),hz⟩

/-- Instructions 5019 to 5022 on a lane other than the first of its
coefficient: the lane reaches the final `exit` without touching memory. -/
theorem follower (hs : Abs s 5019 ρ) (tid : look ρ 2 = some (u t.2.val)) (ne : lane t ≠ 0) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 5175 (tested t ρ) := by
  obtain ⟨a,first,ha⟩ := test (R := R) (N := N) hs tid
  obtain ⟨z,jump,hz⟩ := taken (P := machine p) (t := t) (R := R) (M := (machine p).init)
    (N := N) (v := follows t) ha (Entry.code t) (dest := 5175) (p := 4495) leaderJump rfl
    (by rw [follows,ite_eq_right ne]; decide)
  exact ⟨z,first.before jump,hz⟩

/-- Instructions 5019 to 5022 on the first lane of a coefficient. -/
theorem leader (hs : Abs s 5019 ρ) (tid : look ρ 2 = some (u t.2.val)) (lead : lane t = 0) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 5023 (tested t ρ) := by
  obtain ⟨a,first,ha⟩ := test (R := R) (N := N) hs tid
  obtain ⟨z,jump,hz⟩ := fall (P := machine p) (t := t) (R := R) (M := (machine p).init)
    (N := N) ha (Entry.code t) (dest := 5175) (p := 4495) leaderJump
    (by change some (follows t) = _; rw [follows,ite_eq_left lead])
  exact ⟨z,first.before jump,hz⟩

/-! ## The verdict -/

/-- Registers of a leader after the test of the verdict `f`. -/
def judged (t : Id p) (f : ℕ) (ρ : SymRegs) : SymRegs := (4496,u (1-f))::tested t ρ

theorem judged_keeps (t : Id p) (f : ℕ) (ρ : SymRegs) : Keeps ρ (judged t f ρ) :=
  (tested_keeps t ρ).push (by decide) _

/-- Instructions 5019 to 5023 on a leader whose verdict register holds `f`. -/
theorem judge {f : ℕ} (hf : f ≤ 1) (hs : Abs s 5019 ρ) (tid : look ρ 2 = some (u t.2.val))
    (lead : lane t = 0) (flag : look ρ 27 = some (u f)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 5024 (judged t f ρ) := by
  obtain ⟨a,first,ha⟩ := leader (R := R) (N := N) hs tid lead
  have value : eval (.not 1) [u f] = some (u (1-f)) := by
    obtain rfl|rfl : f = 0 ∨ f = 1 := by omega
    · rfl
    · rfl
  obtain ⟨z,second,hz⟩ := alu (t := t) (R := R) (N := N) ha verdictCode (v := u (1-f))
    ((unary ((tested_keeps t ρ).get (by decide) flag)).trans value)
  exact ⟨z,first.before second,hz⟩

/-- Instructions 5019 to 5024 on a leader with verdict zero: the lane leaves
for instruction 5069 without touching memory. -/
theorem success (hs : Abs s 5019 ρ) (tid : look ρ 2 = some (u t.2.val)) (lead : lane t = 0)
    (flag : look ρ 27 = some 0) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 5069 (judged t 0 ρ) := by
  obtain ⟨a,first,ha⟩ := judge (R := R) (N := N) (f := 0) (by decide) hs tid lead flag
  obtain ⟨z,jump,hz⟩ := taken (P := machine p) (t := t) (R := R) (M := (machine p).init)
    (N := N) (v := 1) ha (Entry.code t) (dest := 5069) (p := 4496) verdictJump rfl (by decide)
  exact ⟨z,first.before jump,hz⟩

/-- Instructions 5019 to 5025 on a leader with verdict one: register 4497
holds the status of a target word out of range. -/
theorem failure (hs : Abs s 5019 ρ) (tid : look ρ 2 = some (u t.2.val)) (lead : lane t = 0)
    (flag : look ρ 27 = some 1) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧
      Abs z 5026 ((4497,2)::judged t 1 ρ) := by
  obtain ⟨a,first,ha⟩ := judge (R := R) (N := N) (f := 1) (by decide) hs tid lead flag
  obtain ⟨b,jump,hb⟩ := fall (P := machine p) (t := t) (R := R) (M := (machine p).init)
    (N := N) ha (Entry.code t) (dest := 5069) (p := 4496) verdictJump rfl
  obtain ⟨z,third,hz⟩ := alu (t := t) (R := R) (N := N) hb rangeCode (v := 2) rfl
  exact ⟨z,first.before (jump.before third),hz⟩

/-! ## The reported status -/

/-- The status that a failed leader reports: 2 for a target word out of range,
otherwise the status of the proposal, with 1 in place of zero. -/
def verdict (c : UInt64) (st : ℕ) : ℕ := if c = 0 then (if st = 0 then 1 else st) else 2

theorem verdict_lt (c : UInt64) (hst : st < 2^32) : verdict c st < 2^32 := by
  unfold verdict
  split_ifs <;> omega

theorem verdict_pos (c : UInt64) (st : ℕ) : 0 < verdict c st := by
  unfold verdict
  split_ifs <;> omega

theorem selectWord (hst : st < 2^32) :
    (if (if (u st).toNat % 2^32 = (UInt64.ofNat 0).toNat % 2^32 then (1 : UInt64) else 0) = 0
      then u st else UInt64.ofNat 1) = u (if st = 0 then 1 else st) := by
  rw [toNat_ofNat_lt (show st < 2^64 by omega),Nat.mod_eq_of_lt hst]
  change (if (if st = 0 then (1 : UInt64) else 0) = 0 then u st else 1) = _
  by_cases h : st = 0
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_right (by decide)]
    rfl
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_left rfl]

/-- Instruction 5026 on a target word out of range: the status stays 2. -/
theorem outOfRange (hs : Abs s 5026 σ) (range : look σ 25 = some c) (hc : c ≠ 0) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 5033 σ :=
  taken (P := machine p) (t := t) (R := R) (M := (machine p).init) (N := N) (v := c) hs
    (Entry.code t) (dest := 5033) (p := 25) rangeJump range hc

/-- Registers after the status word `st` of the proposal is loaded and selected. -/
def selected (p : Params) (st : ℕ) (σ : SymRegs) : SymRegs :=
  (4497,u (if st = 0 then 1 else st))::
    (4502,if (u st).toNat % 2^32 = (UInt64.ofNat 0).toNat % 2^32 then 1 else 0)::(4501,u st)::
    (4500,u p.draw.addr + UInt64.ofNat 1880064)::(4499,u p.draw.addr)::(4498,u p.draw.addr)::σ

theorem selected_keeps (k : Keeps ρ σ) : Keeps ρ (selected p st σ) :=
  (((((k.push (by decide) _).push (by decide) _).push (by decide) _).push (by decide) _).push
    (by decide) _).push (by decide) _

/-- Instructions 5026 to 5032 on a target word in range: the lane loads the
proposal pointer and the status word of the proposal, and register 4497 holds
that status, with 1 in place of zero. -/
theorem inRange (hst : st < 2^32) (hs : Abs s 5026 σ) (range : look σ 25 = some 0)
    (arg : Load ((machine p).env t) R (machine p).init (.sp .param) 8 262144
      (u p.draw.addr).toNat)
    (ld : Load ((machine p).env t) R (machine p).init (.sp .global) 4
      (addPtr p.draw.addr (4*statusIndex)).toNat st) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧
      Abs z 5033 (selected p st σ) := by
  have ld' : Load ((machine p).env t) R (machine p).init (.sp .global) 4
      (off (u p.draw.addr + UInt64.ofNat 1880064) 0).toNat (u st).toNat := by
    rw [toNat_ofNat_lt (by omega)]
    exact ld
  obtain ⟨a,first,ha⟩ := fall (P := machine p) (t := t) (R := R) (M := (machine p).init)
    (N := N) hs (Entry.code t) (dest := 5033) (p := 25) rangeJump range
  obtain ⟨b,second,hb⟩ := load (t := t) (R := R) (N := N) ha drawCode
    (x := UInt64.ofNat 262144) (v := u p.draw.addr) rfl arg
  obtain ⟨d,third,hd⟩ := alu (t := t) (R := R) (N := N) hb drawCopy (v := u p.draw.addr) rfl
  obtain ⟨e,fourth,he⟩ := alu (t := t) (R := R) (N := N) hd proposalCode
    (v := u p.draw.addr + UInt64.ofNat 1880064) rfl
  obtain ⟨f,fifth,hf⟩ := load (t := t) (R := R) (N := N) he proposalLoad
    (x := off (u p.draw.addr + UInt64.ofNat 1880064) 0) (v := u st) rfl ld'
  obtain ⟨g,sixth,hg⟩ := alu (t := t) (R := R) (N := N) hf zeroCode
    (v := if (u st).toNat % 2^32 = (UInt64.ofNat 0).toNat % 2^32 then 1 else 0) rfl
  obtain ⟨z,last,hz⟩ := alu (t := t) (R := R) (N := N) hg selectCode
    (v := u (if st = 0 then 1 else st)) (congrArg some (selectWord hst))
  exact ⟨z,first.before (second.before (third.before (fourth.before (fifth.before
    (sixth.before last))))),hz⟩

/-- Registers at the atomic maximum: the address of the status word of the
output in register 4505. -/
def aimed (p : Params) (σ : SymRegs) : SymRegs :=
  (4505,u p.out.addr + UInt64.ofNat 1368064)::(4504,u p.out.addr)::(4503,u p.out.addr)::σ

theorem aimed_keeps (k : Keeps ρ σ) : Keeps ρ (aimed p σ) :=
  ((k.push (by decide) _).push (by decide) _).push (by decide) _

/-- Instructions 5033 to 5035: the output pointer and the address of its
status word. -/
theorem aim (hs : Abs s 5033 σ)
    (arg : Load ((machine p).env t) R (machine p).init (.sp .param) 8 1310720
      (u p.out.addr).toNat) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 5036 (aimed p σ) := by
  obtain ⟨a,first,ha⟩ := load (t := t) (R := R) (N := N) hs outCode
    (x := UInt64.ofNat 1310720) (v := u p.out.addr) rfl arg
  obtain ⟨b,second,hb⟩ := alu (t := t) (R := R) (N := N) ha outCopy (v := u p.out.addr) rfl
  obtain ⟨z,third,hz⟩ := alu (t := t) (R := R) (N := N) hb wordCode
    (v := u p.out.addr + UInt64.ofNat 1368064) rfl
  exact ⟨z,first.before (second.before third),hz⟩

/-- The registers of a failed leader at the atomic maximum of instruction
5036: the reported status in register 4497, the address of the status word of
the output in register 4505 and every register below 4493 as on arrival. -/
structure Armed (p : Params) (ρ σ : SymRegs) (a : ℕ) : Prop where
  keeps : Keeps ρ σ
  value : look σ 4497 = some (u a)
  address : look σ 4505 = some (u p.out.addr + UInt64.ofNat 1368064)

/-- Instructions 5019 to 5035 on a leader with verdict one, for any range
flag `c`. The lane reads the status word of the proposal only when its target
word is in range. It writes nothing and stands at the atomic maximum with the
status `verdict c st`. -/
theorem arm (h : Input p tgt st ap) (ro : ∀ n i, R (.byte n none i))
    (hs : Abs s 5019 ρ) (tid : look ρ 2 = some (u t.2.val)) (lead : lane t = 0)
    (flag : look ρ 27 = some 1) (range : look ρ 25 = some c)
    (hr : c = 0 → ∀ l, p.draw.field 4 statusIndex l → R l) :
    ∃ z σ, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 5036 σ ∧
      Armed p ρ σ (verdict c st) := by
  obtain ⟨a,first,ha⟩ := failure (R := R) (N := N) hs tid lead flag
  have keeps : Keeps ρ ((4497,2)::judged t 1 ρ) := (judged_keeps t 1 ρ).push (by decide) _
  have range' := keeps.get (by decide) range
  have out := Entry.readOut h.bounded ro t
  by_cases hc : c = 0
  · subst hc
    obtain ⟨b,second,hb⟩ := inRange (R := R) (N := N) (Entry.status_lt h) ha range'
      (Entry.readDraw h.bounded ro t) (Entry.readStatus h t (hr rfl))
    obtain ⟨z,third,hz⟩ := aim (R := R) (N := N) hb out
    refine ⟨z,_,first.before (second.before third),hz,aimed_keeps (selected_keeps keeps),?_,rfl⟩
    rw [verdict,ite_eq_left rfl]
    rfl
  · obtain ⟨b,second,hb⟩ := outOfRange (t := t) (R := R) (N := N) ha range' hc
    obtain ⟨z,third,hz⟩ := aim (R := R) (N := N) hb out
    refine ⟨z,_,first.before (second.before third),hz,aimed_keeps keeps,?_,rfl⟩
    rw [verdict,ite_eq_right hc]
    rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Status
