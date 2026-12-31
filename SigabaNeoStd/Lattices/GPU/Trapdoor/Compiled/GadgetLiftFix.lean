import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Center
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFPSteps

/-!
# The floor corrections of the lift in gadget_kernel

Instructions 136 to 196 of gadget_kernel take the lift residue `v` in register 37 and the
floor hint `f` of `-v / 2013265921` in register 116. They form the two-word remainder
`-v - f * 2013265921`, add the modulus once when it is negative, subtract it once when it is
not below the modulus, and branch away when the result is still out of range. For a hint
within one of the floor the lane arrives at instruction 197 with the floor in register 148,
the remainder in registers 150 and 154 and a clear guard in register 165.

The two-word values pass through 128-bit registers, which a `UInt64` register list cannot
hold. `exec` therefore runs a straight ALU segment on natural-number registers. It is sound
for every instruction list, and it leaves every register that the segment does not write.
The block writes register 40 and registers 117 to 165 only.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftFix
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {pc : ℕ} {C : List PInstr}

/-! ## Straight ALU segments on natural-number registers -/

/-- Registers with natural-number values, the latest write first. -/
abbrev Words := List (ℕ × ℕ)

/-- The latest value of a register. -/
def word : Words → ℕ → Option ℕ
  | [], _ => none
  | (a,v)::ρ, r => cond (Nat.beq a r) (some v) (word ρ r)

/-- A register or immediate operand. -/
def operand (ρ : Words) : Src Reg → Option ℕ
  | .reg r => word ρ r
  | .imm n => some n
  | _ => none

def operands (ρ : Words) : List (Src Reg) → Option (List ℕ)
  | [] => some []
  | a::rest => (operand ρ a).bind fun x => (operands ρ rest).map (x :: ·)

/-- Run unguarded ALU instructions whose results the model fixes. -/
def exec : List PInstr → Words → Option Words
  | [], ρ => some ρ
  | (none,.alu o dst args)::is, ρ =>
    (operands ρ args).bind fun ws =>
      bif args.length == o.arity && (o.unspec ws).isNone then exec is ((dst,o.apply ws)::ρ)
      else none
  | _::_, _ => none

/-- The registers that the ALU instructions of a list write. -/
def targets : List PInstr → List ℕ
  | [] => []
  | (_,.alu _ dst _)::is => dst :: targets is
  | _::is => targets is

/-- The thread is at `pc`, has not faulted and holds the listed values. -/
structure Holds (s : Thread) (pc : ℕ) (ρ : Words) : Prop where
  fault : s.fault = false
  pc : s.pc = pc
  regs : ∀ r v, word ρ r = some v → s.regs r = some v

theorem operands_sound {ρ : Words} (h : Holds s pc ρ) :
    ∀ {as : List (Src Reg)} {ws : List ℕ}, operands ρ as = some ws →
      as.mapM (s.val (P.env t)) = some ws
  | [], _, e => by cases e; rfl
  | a::rest, ws, e => by
    rw [operands] at e
    obtain ⟨x,hx,hr⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨xs,hs,rfl⟩ := Option.map_eq_some_iff.mp hr
    have ha : s.val (P.env t) a = some x := by
      cases a with
      | reg r => exact h.regs r x hx
      | imm n => exact hx
      | shared n => cases hx
      | disp r w k => cases hx
    rw [List.mapM_cons,ha,operands_sound h hs]
    rfl

/-- `exec` follows the lane, and the lane keeps every register outside `targets`. -/
theorem exec_sound (hc : (P.env t).code = C) :
    ∀ (is : List PInstr) {s : Thread} {pc : ℕ} {ρ σ : Words}, Holds s pc ρ →
      (∀ j (hj : j < is.length), C[pc+j]? = some is[j]) → exec is ρ = some σ →
      ∃ z, Lane P t R M N s z blank ∧ Holds z (pc+is.length) σ ∧
        ∀ r, r ∉ targets is → z.regs r = s.regs r
  | [], s, pc, ρ, σ, h, _, e => by
    cases e
    exact ⟨s,Lane.nil s,h,fun _ _ => rfl⟩
  | (g,ins)::is, s, pc, ρ, σ, h, code, e => by
    have now : C[pc]? = some (g,ins) := code 0 (Nat.succ_pos _)
    cases g with
    | some _ => simp [exec] at e
    | none =>
      cases ins <;> try (simp [exec] at e; done)
      rename_i o dst args
      rw [exec] at e
      obtain ⟨ws,hs,e⟩ := Option.bind_eq_some_iff.mp e
      cases hb : (args.length == o.arity && (o.unspec ws).isNone) with
      | false => simp [hb] at e
      | true =>
        rw [hb,Bool.cond_true] at e
        simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at hb
        have vals := operands_sound (P := P) (t := t) h hs
        have hr : (P.env t).code[s.pc]? = some (none,.alu o dst args) := by
          rw [hc,h.pc]
          exact now
        have l := Lane.pure (P := P) (t := t) (R := R) (M := M) (N := N)
          (fun sc => by cases sc <;> simp [reached,hr]) (ptx_step_alu h.fault hr hb.1 vals hb.2)
        have h' : Holds (s.set dst (o.apply ws)).adv (pc+1) ((dst,o.apply ws)::ρ) :=
          ⟨h.fault,congrArg (·+1) h.pc,fun r v k => by
            rw [tstate_adv_regs]
            unfold word at k
            cases eb : Nat.beq dst r <;> rw [eb] at k
            · rw [tstate_set_regs_ne _ (fun e' => by subst e'; simp at eb)]
              exact h.regs r v k
            · obtain rfl := Nat.eq_of_beq_eq_true eb
              cases k
              exact tstate_set_regs_eq _ _ _⟩
        obtain ⟨z,more,hz,keep⟩ := exec_sound hc is h' (fun j hj => by
          rw [show pc+1+j = pc+(j+1) by omega]
          exact code (j+1) (Nat.succ_lt_succ hj)) e
        refine ⟨z,l.before more,?_,fun r hr' => ?_⟩
        · rw [List.length_cons,show pc+(is.length+1) = pc+1+is.length by omega]
          exact hz
        · have nd : r ≠ dst ∧ r ∉ targets is := by simpa [targets] using hr'
          rw [keep r nd.2,tstate_adv_regs,tstate_set_regs_ne _ nd.1]

/-- Every pair of the second list is held by the first. -/
def Covers (σ : Words) : Words → Prop
  | [] => True
  | (r,v)::ρ => word σ r = some v ∧ Covers σ ρ

theorem Covers.sub {σ : Words} : ∀ {ρ : Words}, Covers σ ρ →
    ∀ r v, word ρ r = some v → word σ r = some v
  | [], _, _, _, h => by cases h
  | (a,x)::ρ, ⟨h1,h2⟩, r, v, h => by
    unfold word at h
    cases hb : Nat.beq a r <;> rw [hb] at h
    · exact Covers.sub h2 r v h
    · obtain rfl := Nat.eq_of_beq_eq_true hb
      cases h
      exact h1

/-- The instructions take the registers `ρ` to registers that hold `σ`. -/
def Yields (is : List PInstr) (ρ σ : Words) : Prop :=
  ∃ τ, exec is ρ = some τ ∧ Covers τ σ

/-! ## The instructions -/

/-- Instructions 136 to 196 of gadget_kernel. -/
def segment : List PInstr :=
  [(none,.alu (.mulLo 64) 117 [.reg 116,.imm 18446744071696285695]),
   (none,.alu (.mulHi 64 true) 118 [.reg 116,.imm 18446744071696285695]),
   (none,.alu (.cvt 128 64 false) 120 [.reg 117]),
   (none,.alu (.cvt 128 64 false) 121 [.reg 37]),
   (none,.alu (.sub 128) 122 [.reg 120,.reg 121]),
   (none,.alu (.setp .ge 128 false) 40 [.reg 120,.reg 121]),
   (none,.alu (.cvt 64 128 false) 119 [.reg 122]),
   (none,.alu (.cvt 128 64 false) 124 [.reg 118]),
   (none,.alu (.cvt 128 64 false) 125 [.imm 0]),
   (none,.alu (.sub 128) 126 [.imm 1,.reg 40]),
   (none,.alu (.add 128) 125 [.reg 125,.reg 126]),
   (none,.alu (.sub 128) 126 [.reg 124,.reg 125]),
   (none,.alu (.setp .ge 128 false) 40 [.reg 124,.reg 125]),
   (none,.alu (.cvt 64 128 false) 123 [.reg 126]),
   (none,.alu (.shr 64 true) 127 [.reg 123,.imm 63]),
   (none,.alu (.add 64) 128 [.reg 116,.reg 127]),
   (none,.alu (.and 64) 129 [.reg 127,.imm 2013265921]),
   (none,.alu (.cvt 128 64 false) 131 [.reg 129]),
   (none,.alu (.cvt 128 64 false) 132 [.reg 119]),
   (none,.alu (.add 128) 133 [.reg 131,.reg 132]),
   (none,.alu (.setp .ge 128 false) 40 [.reg 133,.imm 18446744073709551616]),
   (none,.alu (.cvt 64 128 false) 130 [.reg 133]),
   (none,.alu (.cvt 128 64 false) 135 [.reg 123]),
   (none,.alu (.cvt 128 64 false) 136 [.imm 0]),
   (none,.alu (.add 128) 136 [.reg 136,.reg 40]),
   (none,.alu (.add 128) 137 [.reg 135,.reg 136]),
   (none,.alu (.setp .ge 128 false) 40 [.reg 137,.imm 18446744073709551616]),
   (none,.alu (.cvt 64 128 false) 134 [.reg 137]),
   (none,.alu (.setp .eq 64 true) 138 [.reg 134,.imm 0]),
   (none,.alu (.setp .gt 64 true) 139 [.reg 134,.imm 0]),
   (none,.alu .selp 140 [.imm 4294967295,.imm 0,.reg 139]),
   (none,.alu (.setp .gt 64 false) 141 [.reg 130,.imm 2013265920]),
   (none,.alu .selp 142 [.imm 4294967295,.imm 0,.reg 141]),
   (none,.alu .selp 143 [.reg 142,.reg 140,.reg 138]),
   (none,.alu (.and 32) 144 [.reg 143,.imm 1]),
   (none,.alu (.setp .eq 32 false) 145 [.reg 144,.imm 1]),
   (none,.alu (.cvt 64 32 false) 146 [.reg 143]),
   (none,.alu (.and 64) 147 [.reg 146,.imm 1]),
   (none,.alu (.add 64) 148 [.reg 128,.reg 147]),
   (none,.alu .selp 149 [.imm 2013265921,.imm 0,.reg 145]),
   (none,.alu (.cvt 128 64 false) 151 [.reg 130]),
   (none,.alu (.cvt 128 64 false) 152 [.reg 149]),
   (none,.alu (.sub 128) 153 [.reg 151,.reg 152]),
   (none,.alu (.setp .ge 128 false) 40 [.reg 151,.reg 152]),
   (none,.alu (.cvt 64 128 false) 150 [.reg 153]),
   (none,.alu (.cvt 128 64 false) 155 [.reg 134]),
   (none,.alu (.cvt 128 64 false) 156 [.imm 0]),
   (none,.alu (.sub 128) 157 [.imm 1,.reg 40]),
   (none,.alu (.add 128) 156 [.reg 156,.reg 157]),
   (none,.alu (.sub 128) 157 [.reg 155,.reg 156]),
   (none,.alu (.setp .ge 128 false) 40 [.reg 155,.reg 156]),
   (none,.alu (.cvt 64 128 false) 154 [.reg 157]),
   (none,.alu (.setp .eq 64 true) 158 [.reg 154,.imm 0]),
   (none,.alu (.setp .ne 64 true) 159 [.reg 154,.imm 0]),
   (none,.alu .selp 160 [.imm 4294967295,.imm 0,.reg 159]),
   (none,.alu (.setp .gt 64 false) 161 [.reg 150,.imm 2013265920]),
   (none,.alu .selp 162 [.imm 4294967295,.imm 0,.reg 161]),
   (none,.alu .selp 163 [.reg 162,.reg 160,.reg 158]),
   (none,.alu (.and 32) 164 [.reg 163,.imm 1]),
   (none,.alu (.setp .eq 32 false) 165 [.reg 164,.imm 1]),
   (some (165,true),.bra 5019)]

/-- The instruction list carries the floor corrections at instructions 136 to 196. -/
def Code (C : List PInstr) : Prop := (C.drop 136).take 61 = segment

/-- The compiled gadget_kernel carries its own floor corrections. -/
theorem code : Code gadget_kernel.body := rfl

/-- `n` instructions of the block from offset `a`. -/
def piece (a n : ℕ) : List PInstr := (segment.drop a).take n

/-- Read a piece of the block from the instruction list. -/
theorem Code.piece (K : Code C) (a n : ℕ) :
    ∀ j (hj : j < (piece a n).length), C[136+a+j]? = some (piece a n)[j] := by
  intro j hj
  have hl : j < n ∧ a+j < 61 := by
    have len : segment.length = 61 := rfl
    simp only [LiftFix.piece,List.length_take,List.length_drop,len] at hj
    omega
  rw [← List.getElem?_eq_getElem hj]
  unfold LiftFix.piece
  rw [List.getElem?_take,ite_eq_left hl.1,List.getElem?_drop,← K,List.getElem?_take,
    ite_eq_left hl.2,List.getElem?_drop,Nat.add_assoc]

/-- The block writes register 40 and registers 117 to 165. -/
def written (r : ℕ) : Bool := r == 40 || (decide (117 ≤ r) && decide (r ≤ 165))

/-- A lane has reached `pc` without a store, holding `ρ` and every unwritten register. -/
def Trace (P : Machine T) (t : T) (R : WriteSet) (M N : Mem) (s : Thread) (pc : ℕ)
    (ρ : Words) : Prop :=
  ∃ z, Lane P t R M N s z blank ∧ Holds z pc ρ ∧
    ∀ r, written r = false → z.regs r = s.regs r

variable {ρ σ : Words}

theorem Trace.run {n : ℕ} (r : Trace P t R M N s pc ρ) (hc : (P.env t).code = C)
    (is : List PInstr) (code : ∀ j (hj : j < is.length), C[pc+j]? = some is[j])
    (len : is.length = n) (wr : (targets is).all written = true) (y : Yields is ρ σ) :
    Trace P t R M N s (pc+n) σ := by
  obtain ⟨a,l,ha,keep⟩ := r
  obtain ⟨τ,e,cov⟩ := y
  obtain ⟨z,more,hz,fr⟩ := exec_sound (R := R) (M := M) (N := N) hc is ha code e
  refine ⟨z,l.before more,⟨hz.fault,len ▸ hz.pc,fun r v k => hz.regs r v (cov.sub r v k)⟩,
    fun r hr => ?_⟩
  rw [fr r (fun mem => by
    have := List.all_eq_true.mp wr r mem
    rw [hr] at this
    cases this),keep r hr]

theorem Trace.fall (r : Trace P t R M N s pc ρ) (hc : (P.env t).code = C) {dest p : ℕ}
    (hi : C[pc]? = some (some (p,true),.bra dest)) (hp : word ρ p = some 0) :
    Trace P t R M N s (pc+1) ρ := by
  obtain ⟨a,l,ha,keep⟩ := r
  have he : (P.env t).code[a.pc]? = some (some (p,true),.bra dest) := by rw [hc,ha.pc]; exact hi
  have step := ptx_step_bra_fall ha.fault he (by simp [Guard.eval,TState.val,ha.regs _ _ hp])
  exact ⟨_,l.before (Lane.pure (fun sc => by cases sc <;> simp [reached,he]) step),
    ⟨ha.fault,congrArg (·+1) ha.pc,ha.regs⟩,keep⟩

/-! ## Two-word arithmetic -/

/-- The low word of a two-word integer. -/
abbrev lo (x : ℤ) : ℕ := ofInt 64 x

/-- The high word of a two-word integer. -/
abbrev hi (x : ℤ) : ℕ := ofInt 64 (x / 2^64)

abbrev widen : AluOp := .cvt 128 64 false
abbrev narrow : AluOp := .cvt 64 128 false

/-- The borrow chain of instructions 138 to 149 and of instructions 176 to 187. -/
theorem sub_words {x h y : ℕ} {X : ℤ} (hx : x = lo X) (hh : h = hi X) (hy : y < 2^64) :
    narrow.apply [(AluOp.sub 128).apply [widen.apply [x],widen.apply [y]]] = lo (X - y) ∧
    narrow.apply [(AluOp.sub 128).apply [widen.apply [h],(AluOp.add 128).apply [widen.apply [0],
      (AluOp.sub 128).apply [1,(AluOp.setp .ge 128 false).apply [widen.apply [x],
        widen.apply [y]]]]]] = hi (X - y) := by
  subst hx hh
  simp only [AluOp.apply,Cmp.on,Cmp.test,ofInt,lo,hi,Bool.false_eq_true,ite_false]
  constructor
  · omega
  · split <;> rename_i c <;> simp only [decide_eq_true_eq] at c <;> omega

/-- The carry chain of instructions 153 to 163. -/
theorem add_words {a : ℕ} (X : ℤ) (ha : a < 2^64) :
    narrow.apply [(AluOp.add 128).apply [widen.apply [a],widen.apply [lo X]]] = lo (X + a) ∧
    narrow.apply [(AluOp.add 128).apply [widen.apply [hi X],(AluOp.add 128).apply
      [widen.apply [0],(AluOp.setp .ge 128 false).apply [(AluOp.add 128).apply
        [widen.apply [a],widen.apply [lo X]],18446744073709551616]]]] = hi (X + a) := by
  simp only [AluOp.apply,Cmp.on,Cmp.test,ofInt,lo,hi,Bool.false_eq_true,ite_false]
  constructor
  · omega
  · split <;> rename_i c <;> simp only [decide_eq_true_eq] at c <;> omega

/-- The unsigned test against the modulus at instructions 167 and 191. -/
theorem above {x : ℕ} (hx : x < 2^64) :
    (AluOp.setp .gt 64 false).apply [x,2013265920] = if 2013265921 ≤ x then 1 else 0 := by
  simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false]
  split <;> rename_i c <;> simp only [decide_eq_true_eq] at c <;> split <;> omega

/-- The two words of the product at instructions 136 and 137. -/
theorem product {f : ℤ} (hf : -2 ≤ f ∧ f ≤ 1) :
    (AluOp.mulLo 64).apply [lo f,18446744071696285695] = lo (-(f*2013265921)) ∧
    (AluOp.mulHi 64 true).apply [lo f,18446744071696285695] = hi (-(f*2013265921)) := by
  obtain ⟨a,b⟩ := hf
  interval_cases f <;> exact ⟨by decide,by decide⟩

/-- One when the remainder needs the modulus added. -/
def low (B : ℤ) : ℕ := if B < 0 then 1 else 0

/-- The sign mask, the lowered floor and the addend for either divisor. -/
theorem mask {B f : ℤ} {D : ℕ} (hD : D < 2^63) (hB : -(D:ℤ) ≤ B ∧ B < 2*D) :
    (AluOp.add 64).apply [lo f,(AluOp.shr 64 true).apply [hi B,63]] = lo (f - low B) ∧
    (AluOp.and 64).apply [(AluOp.shr 64 true).apply [hi B,63],D] =
      low B * D := by
  unfold low
  by_cases n : B < 0
  · have e : hi B = 18446744073709551615 := by unfold hi ofInt; omega
    have m : (AluOp.shr 64 true).apply [18446744073709551615,63] = 18446744073709551615 := by
      decide
    rw [e,m,ite_eq_left n]
    refine ⟨?_,?_⟩
    · change (ofInt 64 f + 18446744073709551615) % 2^64 = ofInt 64 (f - (1:ℕ))
      unfold ofInt
      omega
    change ((2^64 - 1) &&& D) % 2^64 = 1 * D
    rw [Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,one_mul,Nat.mod_eq_of_lt (by omega : D < 2^64),
      Nat.mod_eq_of_lt (by omega : D < 2^64)]
  · have e : hi B = 0 := by unfold hi ofInt; omega
    have m : (AluOp.shr 64 true).apply [0,63] = 0 := by decide
    rw [e,m,ite_eq_right n]
    refine ⟨?_,?_⟩
    · change (ofInt 64 f + 0) % 2^64 = ofInt 64 (f - (0:ℕ))
      unfold ofInt
      omega
    change (0 &&& D) % 2^64 = 0 * D
    simp

/-! ## The pieces -/

section pieces

variable {v r₁ r₂ q a d w y : ℕ} {f B X : ℤ}

theorem multiply (hf : -2 ≤ f ∧ f ≤ 1) :
    Yields (piece 0 2) [(37,v),(116,lo f)]
      [(117,lo (-(f*2013265921))),(118,hi (-(f*2013265921))),(37,v),(116,lo f)] :=
  ⟨_,rfl,congrArg some (product hf).1,congrArg some (product hf).2,rfl,rfl,trivial⟩

theorem remainder (hv : v < 2^64) :
    Yields (piece 2 12) [(117,lo X),(118,hi X),(37,v),(116,lo f)]
      [(119,lo (X - v)),(123,hi (X - v)),(116,lo f)] :=
  ⟨_,rfl,congrArg some (sub_words rfl rfl hv).1,congrArg some (sub_words rfl rfl hv).2,rfl,
    trivial⟩

theorem lower (hB : -2013265921 ≤ B ∧ B < 2*2013265921) :
    Yields (piece 14 3) [(119,lo B),(123,hi B),(116,lo f)]
      [(128,lo (f - low B)),(129,low B * 2013265921),(119,lo B),(123,hi B)] := by
  have e := mask (f := f) (D := 2013265921) (by decide) hB
  exact ⟨_,rfl,congrArg some e.1,congrArg some e.2,rfl,rfl,trivial⟩

theorem restore (ha : a < 2^64) :
    Yields (piece 17 11) [(128,q),(129,a),(119,lo B),(123,hi B)]
      [(130,lo (B + a)),(134,hi (B + a)),(128,q)] :=
  ⟨_,rfl,congrArg some (add_words B ha).1,congrArg some (add_words B ha).2,rfl,trivial⟩

theorem compare (hr : r₁ < 2^64) :
    Yields (piece 28 4) [(130,r₁),(134,0),(128,q)]
      [(138,1),(140,0),(141,if 2013265921 ≤ r₁ then 1 else 0),(130,r₁),(134,0),(128,q)] :=
  ⟨_,rfl,rfl,rfl,congrArg some (above hr),rfl,rfl,rfl,trivial⟩

theorem raise (hd : d = 0 ∨ d = 1) :
    Yields (piece 32 8) [(138,1),(140,0),(141,d),(130,r₁),(134,0),(128,q)]
      [(148,(q + d) % 2^64),(149,d * 2013265921),(130,r₁),(134,0)] := by
  rcases hd with rfl|rfl <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem reduce (hx : r₁ = lo X) (hh : 0 = hi X) (hy : y < 2^64) :
    Yields (piece 40 12) [(148,w),(149,y),(130,r₁),(134,0)]
      [(150,lo (X - y)),(154,hi (X - y)),(148,w)] :=
  ⟨_,rfl,congrArg some (sub_words hx hh hy).1,congrArg some (sub_words hx hh hy).2,rfl,trivial⟩

theorem range (hr : r₂ < 2013265921) :
    Yields (piece 52 4) [(150,r₂),(154,0),(148,w)] [(158,1),(160,0),(161,0),(150,r₂),(148,w),(154,0)] :=
  ⟨_,rfl,rfl,rfl,congrArg some ((above (by omega)).trans (ite_eq_right (by omega))),rfl,rfl,rfl,
    trivial⟩

theorem guard :
    Yields (piece 56 4) [(158,1),(160,0),(161,0),(150,r₂),(148,w),(154,0)] [(165,0),(150,r₂),(148,w),(154,0)] :=
  ⟨_,rfl,rfl,rfl,rfl,rfl,trivial⟩

end pieces

/-! ## The block -/

/-- Arithmetic shared by the lift and digit centers. The temporary remainder
after the lower correction fits one unsigned word. The second predicate
decides whether to subtract the divisor from it. -/
theorem correction {c f : ℤ} {D : ℕ} (hD : 0 < D) (hd : D < 2^63)
    (hf : |f - c / D| ≤ 1) :
    let B := c - f * D
    (-(D:ℤ) ≤ B ∧ B < 2*D) ∧
    ∃ r d : ℕ, B + (low B * D : ℕ) = (r:ℤ) ∧ r < 2^64 ∧ low B * D < 2^64 ∧
      d = (if D ≤ r then 1 else 0) ∧ (d = 0 ∨ d = 1) ∧ d * D < 2^64 ∧
      (lo (f - low B) + d) % 2^64 = lo (c / D) ∧ (r:ℤ) - (d * D : ℕ) = c % D := by
  intro B
  have pos : (0:ℤ) < D := by omega
  obtain ⟨hl,hu⟩ := abs_le.mp hf
  have hb : B = c % D + (c / D - f) * D := by
    dsimp [B]
    linear_combination -(Int.emod_add_mul_ediv c D)
  have bound : -(D:ℤ) ≤ B ∧ B < 2*D := by
    have h₁ := Int.emod_nonneg c pos.ne'
    have h₂ := Int.emod_lt_of_pos c pos
    have h₃ : -(D:ℤ) ≤ (c / D - f) * D := by nlinarith
    have h₄ : (c / D - f) * D ≤ D := by nlinarith
    omega
  refine ⟨bound,?_⟩
  obtain ⟨r,hr,br,bn⟩ : ∃ r : ℕ, B + (low B * D : ℕ) = (r:ℤ) ∧ r < 2^64 ∧
      low B * D < 2^64 := by
    unfold low
    split
    · exact ⟨(B+D).toNat,by simp only [one_mul]; omega⟩
    · exact ⟨B.toNat,by simp only [zero_mul]; omega⟩
  have he := Geometric.fix_eq hD hf
  have fix : (if D ≤ r then (f - low B + 1,(r:ℤ) - D) else (f - low B,(r:ℤ))) =
      (c / D,c % D) := by
    rw [← he,Geometric.fix]
    change _ = if (D:ℤ) ≤ (if B < 0 then (f-1,B+D) else (f,B)).2 then
        (((if B < 0 then (f-1,B+D) else (f,B)).1 + 1), (if B < 0 then (f-1,B+D) else (f,B)).2 - D)
      else (if B < 0 then (f-1,B+D) else (f,B))
    unfold low at hr ⊢
    split_ifs at hr ⊢ <;> simp only [one_mul,zero_mul] at hr <;> apply Prod.ext <;> dsimp <;> omega
  refine ⟨r,if D ≤ r then 1 else 0,hr,br,bn,rfl,?_⟩
  have step (x : ℤ) (d : ℕ) : (lo x + d) % 2^64 = lo (x + d) := by
    unfold lo ofInt
    omega
  rw [step]
  split_ifs at fix ⊢ <;> simp only [Prod.mk.injEq,one_mul,zero_mul,Nat.cast_one,Nat.cast_zero,
    add_zero,sub_zero] at fix ⊢ <;> simp [fix.1,fix.2]
  omega

/-- A hint within one of the floor is corrected to the floor and the remainder. The two
corrections are those of `Geometric.fix`. -/
theorem corrected {v : ℕ} {f : ℤ} (h : |f - -(v:ℤ) / 2013265921| ≤ 1) :
    Geometric.fix (-(v:ℤ)) 2013265921 f = (-(v:ℤ) / 2013265921,-(v:ℤ) % 2013265921) :=
  Geometric.fix_eq (by decide) h

/-- Instructions 136 to 196 with a hint within one of the floor: the lane falls through the
range branch with the floor of `-v / 2013265921` in register 148, the remainder in register
150 and 154 and a clear guard in register 165. Registers other than 40 and 117 to 165 are kept. -/
theorem run {ρ : SymRegs} {v : ℕ} {f : ℤ} (hc : (P.env t).code = C) (K : Code C)
    (hρ : ∀ a ∈ ρ, written a.1 = false)
    (h37 : look ρ 37 = some (UInt64.ofNat v))
    (h116 : look ρ 116 = some (UInt64.ofNat (ofInt 64 f)))
    (hv : v < 2013265921) (hf : |f - -(v:ℤ) / 2013265921| ≤ 1) (hs : Abs s 136 ρ) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 197 ((148,UInt64.ofNat (ofInt 64 (-(v:ℤ) / 2013265921)))::
        (150,UInt64.ofNat (-(v:ℤ) % 2013265921).toNat)::(165,0)::(154,0)::ρ) := by
  obtain ⟨fl,fu⟩ := abs_le.mp hf
  have hf' : -2 ≤ f ∧ f ≤ 1 := by omega
  have flt : ofInt 64 f < 2^64 := by unfold ofInt; omega
  have start : Trace P t R M N s 136 [(37,v),(116,lo f)] := by
    refine ⟨s,Lane.nil s,⟨hs.1,hs.2.1,fun r x k => ?_⟩,fun _ _ => rfl⟩
    unfold word at k
    cases e : Nat.beq 37 r <;> rw [e] at k
    · unfold word at k
      cases e' : Nat.beq 116 r <;> rw [e'] at k
      · cases k
      · obtain rfl := Nat.eq_of_beq_eq_true e'
        cases k
        rw [hs.2.2 _ _ h116,toNat_ofNat_lt flt]
    · obtain rfl := Nat.eq_of_beq_eq_true e
      cases k
      rw [hs.2.2 _ _ h37,toNat_ofNat_lt (by omega)]
  let B := -(v:ℤ) - f*2013265921
  have hB : B = -(f*2013265921) - v := by unfold B; omega
  obtain ⟨bB,r₁,d,hr₁,b₁,bn,hd,hd',bd,floor,hr₂⟩ := correction (by decide) (by decide) hf
  change (r₁:ℤ) - (d * 2013265921 : ℕ) = -(v:ℤ) % 2013265921 at hr₂
  change (lo (f - low B) + d) % 2^64 = ofInt 64 (-(v:ℤ) / 2013265921) at floor
  change -2013265921 ≤ B ∧ B < 2*2013265921 at bB
  change B + (low B * 2013265921 : ℕ) = (r₁:ℤ) at hr₁
  have e₁ : lo (r₁:ℤ) = r₁ ∧ hi (r₁:ℤ) = 0 := by unfold lo hi ofInt; omega
  let r₂ := (-(v:ℤ) % 2013265921).toNat
  have b₂ : r₂ < 2013265921 := by unfold r₂; omega
  have e₂ : lo (-(v:ℤ) % 2013265921) = r₂ ∧ hi (-(v:ℤ) % 2013265921) = 0 := by
    unfold lo hi r₂ ofInt
    omega
  have tr := start.run hc _ (K.piece 0 2) rfl rfl (multiply hf')
  have tr := tr.run hc _ (K.piece 2 12) rfl rfl (remainder (X := -(f*2013265921)) (by omega))
  rw [← hB] at tr
  have tr := tr.run hc _ (K.piece 14 3) rfl rfl (lower bB)
  have tr := tr.run hc _ (K.piece 17 11) rfl rfl (restore bn)
  rw [hr₁,e₁.1,e₁.2] at tr
  have tr := tr.run hc _ (K.piece 28 4) rfl rfl (compare (by omega))
  rw [← hd] at tr
  have tr := tr.run hc _ (K.piece 32 8) rfl rfl (raise hd')
  have tr := tr.run hc _ (K.piece 40 12) rfl rfl
    (reduce (X := (r₁:ℤ)) e₁.1.symm e₁.2.symm bd)
  rw [hr₂,e₂.1,e₂.2] at tr
  have tr := tr.run hc _ (K.piece 52 4) rfl rfl (range b₂)
  have tr := tr.run hc _ (K.piece 56 4) rfl rfl guard
  have tr := tr.fall hc (K.piece 60 1 0 (by decide)) rfl
  obtain ⟨z,lane,hz,keep⟩ := tr
  refine ⟨z,lane,hz.fault,hz.pc,fun r x k => ?_⟩
  unfold look at k
  cases e : Nat.beq 148 r <;> rw [e] at k
  · unfold look at k
    cases e' : Nat.beq 150 r <;> rw [e'] at k
    · unfold look at k
      cases e'' : Nat.beq 165 r <;> rw [e''] at k
      · unfold look at k
        cases e₄ : Nat.beq 154 r <;> rw [e₄] at k
        · obtain ⟨a,ha,rfl⟩ := Sum.DecisionFirst.FP.look_mem k
          rw [keep _ (hρ a ha)]
          exact hs.2.2 _ _ k
        · obtain rfl := Nat.eq_of_beq_eq_true e₄
          cases k
          exact hz.regs 154 0 rfl
      · obtain rfl := Nat.eq_of_beq_eq_true e''
        cases k
        exact hz.regs 165 0 rfl
    · obtain rfl := Nat.eq_of_beq_eq_true e'
      cases k
      rw [toNat_ofNat_lt (by omega)]
      exact hz.regs 150 r₂ rfl
  · obtain rfl := Nat.eq_of_beq_eq_true e
    cases k
    rw [toNat_ofNat_lt (by unfold ofInt; omega),← floor]
    exact hz.regs 148 _ rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftFix
