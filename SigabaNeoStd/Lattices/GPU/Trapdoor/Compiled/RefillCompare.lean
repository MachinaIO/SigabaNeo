import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillArraysFrame

/-!
# The two 192-bit coin comparisons of decision_refill_kernel

Instructions 2578 to 2592 compare the six words of the array behind register 6 with the
six words of the array behind register 7, from the top word down. A strictly smaller left
value sets register 846 to one and lands on 4066. Any other outcome reaches 2593, where
instructions 2593 to 2596 clear register 846 and leave for 4066 exactly when the round
parameter is 224, and for 2597 otherwise.

Instructions 4052 to 4065 compare the same left array with the array behind register 8.
Equal values reach 4066 with register 846 untouched. Unequal values store two for a
strictly smaller left value and zero for a larger one.

Both comparisons are unsigned and neither assumes its outcome. Every register below the
loop counter, other than 846, keeps its value.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Compare
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

variable {σ : Shape} {radix width : ℕ} {T : Type} {P : Machine T} {t : T} {R : Loc → Prop}
    {M N : Mem}
  {s a : Thread} {x y l r k : ℕ}


private theorem lowLt : (σ.kernel radix width).body[(σ.pc 2590)]? =
    some (none,.alu (.setp .lt 32 false) (σ.reg 2291) [.reg (σ.reg 2289),.reg (σ.reg 2288)]) := by
  cases σ <;> rfl
private theorem lowOne : (σ.kernel radix width).body[(σ.pc 2591)]? = some
    (none,.alu .mov (σ.reg 846) [.imm 1]) := by
  cases σ <;> rfl
private theorem lowBranch : (σ.kernel radix width).body[(σ.pc 2592)]? = some
    (some (σ.reg 2291,true),.bra (σ.pc 4066)) := by
  cases σ <;> rfl
private theorem roundLoad : (σ.kernel radix width).body[(σ.pc 2593)]? =
    some (none,.ld .weak (.sp .param) 4 [(σ.reg 2292)] (.imm 1310720)) := by
  cases σ <;> rfl
private theorem roundTest : (σ.kernel radix width).body[(σ.pc 2594)]? =
    some (none,.alu (.setp .eq 32 true) (σ.reg 2293) [.reg (σ.reg 2292),.imm 224]) := by
  cases σ <;> rfl
private theorem roundZero : (σ.kernel radix width).body[(σ.pc 2595)]? = some
    (none,.alu .mov (σ.reg 846) [.imm 0]) := by
  cases σ <;> rfl
private theorem roundBranch : (σ.kernel radix width).body[(σ.pc 2596)]? = some
    (some (σ.reg 2293,true),.bra (σ.pc 4066)) := by
  cases σ <;> rfl
private theorem highLt : (σ.kernel radix width).body[(σ.pc 4064)]? =
    some (none,.alu (.setp .lt 32 false) (σ.reg 3652) [.reg (σ.reg 3650),.reg (σ.reg 3649)]) := by
  cases σ <;> rfl
private theorem highSelect : (σ.kernel radix width).body[(σ.pc 4065)]? =
    some (none,.alu .selp (σ.reg 846) [.imm 2,.imm 0,.reg (σ.reg 3652)]) := by
  cases σ <;> rfl

/-- The result register of the first comparison. -/
def lowCode (x y : ℕ) : ℕ := if x < y then 1 else 0

/-- The landing instruction of the first comparison. -/
def lowExit (σ : Shape) (x y k : ℕ) : ℕ := if x < y ∨ k = 224 then (σ.pc 4066) else (σ.pc 2597)

/-- The value stored by the second comparison when its operands differ. -/
def highCode (x y : ℕ) : ℕ := if x < y then 2 else 0

/-- The result register of the second comparison, given its previous content. -/
def highResult (x y : ℕ) (old : Option ℕ) : Option ℕ :=
  if x = y then old else some (highCode x y)

/-- Instructions 2593 to 2596 read the round parameter, clear register 846 and branch
to 4066 exactly for round 224. -/
private theorem roundTailBinary (round : Load (P.env t) R M (.sp .param) 4 1310720 k)
    (h : Prefix P t R M N (Shape.binary.kernel radix width).body s (2593) a) :
    ∃ z, Prefix P t R M N (Shape.binary.kernel radix width).body s
        (if k = 224 then (4066) else (2597)) z ∧
      z.regs (846) = some 0 ∧ ∀ d : ℕ, d < (2282) → d ≠ (846) → z.regs d = a.regs d := by
  have hk : k < 2^32 := by
    obtain ⟨_,_,_,_,b,_⟩ := round
    exact b
  have h₁ := h.load roundLoad round (by simp [TState.val])
  have h₂ := h₁.alu roundTest [k,224] (if k = 224 then 1 else 0) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl (Lex.equal32 hk (by decide))
  have h₃ := h₂.mov roundZero 0 rfl
  have keep : ∀ d : ℕ, d < (2282) → d ≠ (846) →
      ((((a.set (2292) k).adv.set (2293) (if k = 224 then 1 else 0)).adv.set (846) 0).adv).regs d =
        a.regs d := by
    intro d hd ne
    simp [TState.set,TState.adv,ne,show d ≠ (2292) by omega,show d ≠ (2293) by omega]
  split
  · rename_i e
    exact ⟨_,h₃.jump roundBranch (by simp [Guard.eval,TState.val,TState.set,TState.adv,e]),
      by simp [TState.set,TState.adv],keep⟩
  · rename_i e
    exact ⟨_,h₃.skip roundBranch (by simp [Guard.eval,TState.val,TState.set,TState.adv,e]),
      by simp [TState.set,TState.adv],keep⟩

private theorem roundTailSplit (round : Load (P.env t) R M (.sp .param) 4 1310720 k)
    (h : Prefix P t R M N (Shape.split.kernel radix width).body s (2661) a) :
    ∃ z, Prefix P t R M N (Shape.split.kernel radix width).body s
        (if k = 224 then (4134) else (2665)) z ∧
      z.regs (916) = some 0 ∧ ∀ d : ℕ, d < (2350) → d ≠ (916) → z.regs d = a.regs d := by
  have hk : k < 2^32 := by
    obtain ⟨_,_,_,_,b,_⟩ := round
    exact b
  have h₁ := h.load roundLoad round (by simp [TState.val])
  have h₂ := h₁.alu roundTest [k,224] (if k = 224 then 1 else 0) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl (Lex.equal32 hk (by decide))
  have h₃ := h₂.mov roundZero 0 rfl
  have keep : ∀ d : ℕ, d < (2350) → d ≠ (916) →
      ((((a.set (2360) k).adv.set (2361) (if k = 224 then 1 else 0)).adv.set (916) 0).adv).regs d =
        a.regs d := by
    intro d hd ne
    simp [TState.set,TState.adv,ne,show d ≠ (2360) by omega,show d ≠ (2361) by omega]
  split
  · rename_i e
    exact ⟨_,h₃.jump roundBranch (by simp [Guard.eval,TState.val,TState.set,TState.adv,e]),
      by simp [TState.set,TState.adv],keep⟩
  · rename_i e
    exact ⟨_,h₃.skip roundBranch (by simp [Guard.eval,TState.val,TState.set,TState.adv,e]),
      by simp [TState.set,TState.adv],keep⟩

theorem roundTail (round : Load (P.env t) R M (.sp .param) 4 1310720 k)
    (h : Prefix P t R M N (σ.kernel radix width).body s (σ.pc 2593) a) :
    ∃ z, Prefix P t R M N (σ.kernel radix width).body s
        (if k = 224 then (σ.pc 4066) else (σ.pc 2597)) z ∧
      z.regs (σ.reg 846) = some 0 ∧ ∀ d : ℕ, d < (σ.reg 2282) → d ≠ (σ.reg 846) → z.regs d = a.regs
          d := by
  cases σ
  · apply roundTailBinary <;> assumption
  · apply roundTailSplit <;> assumption

/-- Instructions 2578 to 2596, from the entry of the first loop to its landing site. -/
private theorem lowRunBinary (hc : (P.env t).code = (Shape.binary.kernel radix width).body)
    (arrays : Lex.Arrays (Arrays.lowSite Shape.binary) (P.env t) R M x y l r)
    (round : Load (P.env t) R M (.sp .param) 4 1310720 k)
    (u : x < 2^192) (v : y < 2^192)
    (safe : s.fault = false) (line : s.pc = (2578))
    (left : s.regs 6 = some l) (right : s.regs 7 = some r) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = lowExit Shape.binary x y k ∧
      z.regs (846) = some (lowCode x y) ∧ ∀ d : ℕ, d < (2282) → d ≠ (846) → z.regs d = s.regs d :=
          by
  obtain ⟨a,path,ok,fr,h⟩ :=
    Lex.run (N := N) (Arrays.lowSite_code Shape.binary radix width) hc arrays safe line left right
  have fr : ∀ d : ℕ, d < (2282) → a.regs d = s.regs d := fr.frame
  cases Lex.compareWords (c := (Arrays.lowSite Shape.binary)) u v h with
  | same eq pc _ =>
    have pc : a.pc = (2593) := pc
    obtain ⟨z,p,res,keep⟩ := roundTailBinary (N := N) round (Prefix.start hc ok pc)
    refine ⟨z,path.before p.path,p.safe,?_,?_,fun d hd ne => (keep d hd ne).trans (fr d hd)⟩
    · rw [p.line,lowExit,eq]
      simp
    · rw [res,lowCode,eq,ite_eq_right (lt_irrefl _)]
  | @diff p q pc hp hq hl hr ne lt =>
    have pc : a.pc = (2590) := pc
    have hl : a.regs (2289) = some p := hl
    have hr : a.regs (2288) = some q := hr
    have h₀ := Prefix.start (R := R) (M := M) (N := N) hc ok pc
    have h₁ := h₀.alu lowLt [p,q] (if x < y then 1 else 0) rfl
      (by simp [TState.val,hl,hr]) rfl (Lex.lt32 hp hq lt)
    have h₂ := h₁.mov lowOne 1 rfl
    have keep : ∀ d : ℕ, d < (2282) → d ≠ (846) →
        (((a.set (2291) (if x < y then 1 else 0)).adv.set (846) 1).adv).regs d = s.regs d := by
      intro d hd ne
      simp [TState.set,TState.adv,ne,show d ≠ (2291) by omega,fr d hd]
    by_cases e : x < y
    · have j := h₂.jump lowBranch (by simp [Guard.eval,TState.val,TState.set,TState.adv,e])
      refine ⟨_,path.before j.path,j.safe,?_,?_,keep⟩
      · rw [j.line,lowExit,ite_eq_left (Or.inl e)]
      · simp [TState.set,TState.adv,lowCode,e]
    · have j := h₂.skip lowBranch (by simp [Guard.eval,TState.val,TState.set,TState.adv,e])
      obtain ⟨z,p,res,same⟩ := roundTailBinary (N := N) round j
      refine ⟨z,path.before p.path,p.safe,?_,?_,
        fun d hd ne => (same d hd ne).trans (keep d hd ne)⟩
      · rw [p.line,lowExit]
        simp [e]
      · rw [res,lowCode,ite_eq_right e]

private theorem lowRunSplit (hc : (P.env t).code = (Shape.split.kernel radix width).body)
    (arrays : Lex.Arrays (Arrays.lowSite Shape.split) (P.env t) R M x y l r)
    (round : Load (P.env t) R M (.sp .param) 4 1310720 k)
    (u : x < 2^192) (v : y < 2^192)
    (safe : s.fault = false) (line : s.pc = (2646))
    (left : s.regs 6 = some l) (right : s.regs 7 = some r) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = lowExit Shape.split x y k ∧
      z.regs (916) = some (lowCode x y) ∧ ∀ d : ℕ, d < (2350) → d ≠ (916) → z.regs d = s.regs d :=
          by
  obtain ⟨a,path,ok,fr,h⟩ :=
    Lex.run (N := N) (Arrays.lowSite_code Shape.split radix width) hc arrays safe line left right
  have fr : ∀ d : ℕ, d < (2350) → a.regs d = s.regs d := fr.frame
  cases Lex.compareWords (c := (Arrays.lowSite Shape.split)) u v h with
  | same eq pc _ =>
    have pc : a.pc = (2661) := pc
    obtain ⟨z,p,res,keep⟩ := roundTailSplit (N := N) round (Prefix.start hc ok pc)
    refine ⟨z,path.before p.path,p.safe,?_,?_,fun d hd ne => (keep d hd ne).trans (fr d hd)⟩
    · rw [p.line,lowExit,eq]
      simp
    · rw [res,lowCode,eq,ite_eq_right (lt_irrefl _)]
  | @diff p q pc hp hq hl hr ne lt =>
    have pc : a.pc = (2658) := pc
    have hl : a.regs (2357) = some p := hl
    have hr : a.regs (2356) = some q := hr
    have h₀ := Prefix.start (R := R) (M := M) (N := N) hc ok pc
    have h₁ := h₀.alu lowLt [p,q] (if x < y then 1 else 0) rfl
      (by simp [TState.val,hl,hr]) rfl (Lex.lt32 hp hq lt)
    have h₂ := h₁.mov lowOne 1 rfl
    have keep : ∀ d : ℕ, d < (2350) → d ≠ (916) →
        (((a.set (2359) (if x < y then 1 else 0)).adv.set (916) 1).adv).regs d = s.regs d := by
      intro d hd ne
      simp [TState.set,TState.adv,ne,show d ≠ (2359) by omega,fr d hd]
    by_cases e : x < y
    · have j := h₂.jump lowBranch (by simp [Guard.eval,TState.val,TState.set,TState.adv,e])
      refine ⟨_,path.before j.path,j.safe,?_,?_,keep⟩
      · rw [j.line,lowExit,ite_eq_left (Or.inl e)]
      · simp [TState.set,TState.adv,lowCode,e]
    · have j := h₂.skip lowBranch (by simp [Guard.eval,TState.val,TState.set,TState.adv,e])
      obtain ⟨z,p,res,same⟩ := roundTailSplit (N := N) round j
      refine ⟨z,path.before p.path,p.safe,?_,?_,
        fun d hd ne => (same d hd ne).trans (keep d hd ne)⟩
      · rw [p.line,lowExit]
        simp [e]
      · rw [res,lowCode,ite_eq_right e]

theorem lowRun (hc : (P.env t).code = (σ.kernel radix width).body)
    (arrays : Lex.Arrays (Arrays.lowSite σ) (P.env t) R M x y l r)
    (round : Load (P.env t) R M (.sp .param) 4 1310720 k)
    (u : x < 2^192) (v : y < 2^192)
    (safe : s.fault = false) (line : s.pc = (σ.pc 2578))
    (left : s.regs 6 = some l) (right : s.regs 7 = some r) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = lowExit σ x y k ∧
      z.regs (σ.reg 846) = some (lowCode x y) ∧ ∀ d : ℕ, d < (σ.reg 2282) → d ≠ (σ.reg 846) → z.regs
          d = s.regs d := by
  cases σ
  · apply lowRunBinary <;> assumption
  · apply lowRunSplit <;> assumption

/-- Instructions 4052 to 4065, from the entry of the second loop to instruction 4066. -/
private theorem highRunBinary (hc : (P.env t).code = (Shape.binary.kernel radix width).body)
    (arrays : Lex.Arrays (Arrays.highSite Shape.binary) (P.env t) R M x y l r)
    (u : x < 2^192) (v : y < 2^192)
    (safe : s.fault = false) (line : s.pc = (4052))
    (left : s.regs 6 = some l) (right : s.regs 8 = some r) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = (4066) ∧
      z.regs (846) = highResult x y (s.regs (846)) ∧
      ∀ d : ℕ, d < (3643) → d ≠ (846) → z.regs d = s.regs d := by
  obtain ⟨a,path,ok,fr,h⟩ :=
    Lex.run (N := N) (Arrays.highSite_code Shape.binary radix width) hc arrays safe line left right
  have fr : ∀ d : ℕ, d < (3643) → a.regs d = s.regs d := fr.frame
  cases Lex.compareWords (c := (Arrays.highSite Shape.binary)) u v h with
  | same eq pc _ =>
    exact ⟨a,path,ok,pc,by rw [highResult,ite_eq_left eq,fr (846) (by decide)],fun d hd _ => fr d
        hd⟩
  | @diff p q pc hp hq hl hr ne lt =>
    have pc : a.pc = (4064) := pc
    have hl : a.regs (3650) = some p := hl
    have hr : a.regs (3649) = some q := hr
    have h₀ := Prefix.start (R := R) (M := M) (N := N) hc ok pc
    have h₁ := h₀.alu highLt [p,q] (if x < y then 1 else 0) rfl
      (by simp [TState.val,hl,hr]) rfl (Lex.lt32 hp hq lt)
    have h₂ := h₁.alu highSelect [2,0,if x < y then 1 else 0] (highCode x y) rfl
      (by simp [TState.val,TState.adv,TState.set]) rfl (by
        rw [highCode]
        split <;> rfl)
    refine ⟨_,path.before h₂.path,h₂.safe,h₂.line,?_,?_⟩
    · rw [highResult,ite_eq_right ne]
      simp [TState.set,TState.adv]
    · intro d hd ne
      simp [TState.set,TState.adv,ne,show d ≠ (3652) by omega,fr d hd]

private theorem highRunSplit (hc : (P.env t).code = (Shape.split.kernel radix width).body)
    (arrays : Lex.Arrays (Arrays.highSite Shape.split) (P.env t) R M x y l r)
    (u : x < 2^192) (v : y < 2^192)
    (safe : s.fault = false) (line : s.pc = (4120))
    (left : s.regs 6 = some l) (right : s.regs 8 = some r) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = (4134) ∧
      z.regs (916) = highResult x y (s.regs (916)) ∧
      ∀ d : ℕ, d < (3711) → d ≠ (916) → z.regs d = s.regs d := by
  obtain ⟨a,path,ok,fr,h⟩ :=
    Lex.run (N := N) (Arrays.highSite_code Shape.split radix width) hc arrays safe line left right
  have fr : ∀ d : ℕ, d < (3711) → a.regs d = s.regs d := fr.frame
  cases Lex.compareWords (c := (Arrays.highSite Shape.split)) u v h with
  | same eq pc _ =>
    exact ⟨a,path,ok,pc,by rw [highResult,ite_eq_left eq,fr (916) (by decide)],fun d hd _ => fr d
        hd⟩
  | @diff p q pc hp hq hl hr ne lt =>
    have pc : a.pc = (4132) := pc
    have hl : a.regs (3718) = some p := hl
    have hr : a.regs (3717) = some q := hr
    have h₀ := Prefix.start (R := R) (M := M) (N := N) hc ok pc
    have h₁ := h₀.alu highLt [p,q] (if x < y then 1 else 0) rfl
      (by simp [TState.val,hl,hr]) rfl (Lex.lt32 hp hq lt)
    have h₂ := h₁.alu highSelect [2,0,if x < y then 1 else 0] (highCode x y) rfl
      (by simp [TState.val,TState.adv,TState.set]) rfl (by
        rw [highCode]
        split <;> rfl)
    refine ⟨_,path.before h₂.path,h₂.safe,h₂.line,?_,?_⟩
    · rw [highResult,ite_eq_right ne]
      simp [TState.set,TState.adv]
    · intro d hd ne
      simp [TState.set,TState.adv,ne,show d ≠ (3720) by omega,fr d hd]

theorem highRun (hc : (P.env t).code = (σ.kernel radix width).body)
    (arrays : Lex.Arrays (Arrays.highSite σ) (P.env t) R M x y l r)
    (u : x < 2^192) (v : y < 2^192)
    (safe : s.fault = false) (line : s.pc = (σ.pc 4052))
    (left : s.regs 6 = some l) (right : s.regs 8 = some r) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = (σ.pc 4066) ∧
      z.regs (σ.reg 846) = highResult x y (s.regs (σ.reg 846)) ∧
      ∀ d : ℕ, d < (σ.reg 3643) → d ≠ (σ.reg 846) → z.regs d = s.regs d := by
  cases σ
  · apply highRunBinary <;> assumption
  · apply highRunSplit <;> assumption

/-- A register found in a list of registers below `b` is below `b`. -/
private theorem below {ρ : SymRegs} {b j : ℕ} {w : UInt64}
    (small : ρ.all (fun p => p.1 < b)) (found : look ρ j = some w) : j < b := by
  induction ρ with
  | nil => simp [look] at found
  | cons p tail ih =>
    rcases p with ⟨c,e⟩
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at small
    by_cases e : c = j
    · exact e ▸ small.1
    · apply ih small.2
      simpa [look,e] using found

/-- A register list survives a run that preserves every register below `b` except 846,
with the new content of 846 placed in front. -/
private theorem overrideBinary {ρ : SymRegs} {b pc : ℕ} {z : Thread} {w : UInt64}
    (small : ρ.all (fun p => p.1 < b))
    (regs : ∀ d w, look ρ d = some w → s.regs d = some w.toNat)
    (safe : z.fault = false) (line : z.pc = pc) (res : z.regs (846) = some w.toNat)
    (keep : ∀ d : ℕ, d < b → d ≠ (846) → z.regs d = s.regs d) : Abs z pc ((846,w)::ρ) := by
  refine ⟨safe,line,fun d c hd => ?_⟩
  unfold look at hd
  cases hb : Nat.beq (846) d <;> rw [hb] at hd
  · have ne : d ≠ (846) := fun e => by subst e; simp at hb
    rw [keep d (below small hd) ne]
    exact regs d c hd
  · obtain rfl := Nat.eq_of_beq_eq_true hb
    cases hd
    exact res

private theorem overrideSplit {ρ : SymRegs} {b pc : ℕ} {z : Thread} {w : UInt64}
    (small : ρ.all (fun p => p.1 < b))
    (regs : ∀ d w, look ρ d = some w → s.regs d = some w.toNat)
    (safe : z.fault = false) (line : z.pc = pc) (res : z.regs (916) = some w.toNat)
    (keep : ∀ d : ℕ, d < b → d ≠ (916) → z.regs d = s.regs d) : Abs z pc ((916,w)::ρ) := by
  refine ⟨safe,line,fun d c hd => ?_⟩
  unfold look at hd
  cases hb : Nat.beq (916) d <;> rw [hb] at hd
  · have ne : d ≠ (916) := fun e => by subst e; simp at hb
    rw [keep d (below small hd) ne]
    exact regs d c hd
  · obtain rfl := Nat.eq_of_beq_eq_true hb
    cases hd
    exact res

private theorem override {ρ : SymRegs} {b pc : ℕ} {z : Thread} {w : UInt64}
    (small : ρ.all (fun p => p.1 < b))
    (regs : ∀ d w, look ρ d = some w → s.regs d = some w.toNat)
    (safe : z.fault = false) (line : z.pc = pc) (res : z.regs (σ.reg 846) = some w.toNat)
    (keep : ∀ d : ℕ, d < b → d ≠ (σ.reg 846) → z.regs d = s.regs d) : Abs z pc ((σ.reg 846,w)::ρ) :=
        by
  cases σ
  · apply overrideBinary <;> assumption
  · apply overrideSplit <;> assumption

variable {ρ : SymRegs} {p q : UInt64}

/-- The first comparison on a symbolic register list whose registers all lie below the
loop counter. Register 846 receives the strict unsigned comparison. -/
theorem lowAbs (hc : (P.env t).code = (σ.kernel radix width).body)
    (arrays : Lex.Arrays (Arrays.lowSite σ) (P.env t) R M x y p.toNat q.toNat)
    (round : Load (P.env t) R M (.sp .param) 4 1310720 k)
    (u : x < 2^192) (v : y < 2^192)
    (small : ρ.all (fun p => p.1 < (σ.reg 2282)) = true)
    (left : look ρ 6 = some p) (right : look ρ 7 = some q)
    (hs : Abs s (σ.pc 2578) ρ) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (lowExit σ x y k) ((σ.reg 846,if x < y then 1 else 0)::ρ) := by
  obtain ⟨z,path,safe,line,res,keep⟩ := lowRun (N := N) hc arrays round u v hs.1 hs.2.1
    (hs.2.2 6 p left) (hs.2.2 7 q right)
  refine ⟨z,path,override small hs.2.2 safe line ?_ keep⟩
  rw [res,lowCode]
  split <;> rfl

/-- The second comparison on a symbolic register list whose registers all lie below the
loop counter. Equal operands leave the list unchanged. -/
theorem highAbs (hc : (P.env t).code = (σ.kernel radix width).body)
    (arrays : Lex.Arrays (Arrays.highSite σ) (P.env t) R M x y p.toNat q.toNat)
    (u : x < 2^192) (v : y < 2^192)
    (small : ρ.all (fun p => p.1 < (σ.reg 3643)) = true)
    (left : look ρ 6 = some p) (right : look ρ 8 = some q)
    (hs : Abs s (σ.pc 4052) ρ) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (σ.pc 4066) (if x = y then ρ else (σ.reg 846,if x < y then 2 else 0)::ρ) := by
  obtain ⟨z,path,safe,line,res,keep⟩ := highRun (N := N) hc arrays u v hs.1 hs.2.1
    (hs.2.2 6 p left) (hs.2.2 8 q right)
  refine ⟨z,path,?_⟩
  by_cases e : x = y
  · rw [ite_eq_left e]
    rw [highResult,ite_eq_left e] at res
    refine ⟨safe,line,fun d c hd => ?_⟩
    by_cases ne : d = (σ.reg 846)
    · rw [ne,res,← ne]
      exact hs.2.2 d c hd
    · rw [keep d (below small hd) ne]
      exact hs.2.2 d c hd
  · rw [ite_eq_right e]
    refine override small hs.2.2 safe line ?_ keep
    rw [res,highResult,ite_eq_right e,highCode]
    split <;> rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Compare
