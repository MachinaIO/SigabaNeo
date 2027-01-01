import SigabaNeoStd.Lattices.GPU.Trapdoor.Center
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFPSteps

/-!
# Exact quotient correction and straight-line word execution

A quotient hint can differ from the exact floor by one. The two
integer corrections in the common draw recover the exact floor and
remainder. Words wider than 64 bits occur in the carry and borrow chains.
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

/-! ## Two-word arithmetic -/

/-- The low word of a two-word integer. -/
abbrev lo (x : ℤ) : ℕ := ofInt 64 x

/-- The high word of a two-word integer. -/
abbrev hi (x : ℤ) : ℕ := ofInt 64 (x / 2^64)

abbrev widen : AluOp := .cvt 128 64 false
abbrev narrow : AluOp := .cvt 64 128 false

/-- Subtract a single word from a pair with a borrow. -/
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

/-- Add a single word to a pair with a carry. -/
theorem add_words {a : ℕ} (X : ℤ) (ha : a < 2^64) :
    narrow.apply [(AluOp.add 128).apply [widen.apply [a],widen.apply [lo X]]] = lo (X + a) ∧
    narrow.apply [(AluOp.add 128).apply [widen.apply [hi X],(AluOp.add 128).apply
      [widen.apply [0],(AluOp.setp .ge 128 false).apply [(AluOp.add 128).apply
        [widen.apply [a],widen.apply [lo X]],18446744073709551616]]]] = hi (X + a) := by
  simp only [AluOp.apply,Cmp.on,Cmp.test,ofInt,lo,hi,Bool.false_eq_true,ite_false]
  constructor
  · omega
  · split <;> rename_i c <;> simp only [decide_eq_true_eq] at c <;> omega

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

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftFix
