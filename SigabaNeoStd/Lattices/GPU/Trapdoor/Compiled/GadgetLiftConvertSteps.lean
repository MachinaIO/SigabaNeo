import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLiftConvertWords

/-!
# The lift conversion of gadget_kernel: instruction rules

A symbolic register holds a 64-bit word, while the 128-bit subtractions at instructions
41 and 48 leave a wider value in a register that the kernel reads once, to truncate it.
`wideStep` runs such a subtraction with its carry test and its truncation as one unit and
drops the wide register from the symbolic registers. The other rules run one instruction
of `segment` on natural-number words.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftConvert
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec Lachesis.Float
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (Reach)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP (Small)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Reciprocal (Keep)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {C : List PInstr} {ρ σ : SymRegs} {pc lo hi : ℕ}

/-! ## Dropping a register -/

/-- The symbolic registers without register `d`. -/
def drop (d : ℕ) : SymRegs → SymRegs
  | [] => []
  | (a,x) :: rest => cond (Nat.beq a d) (drop d rest) ((a,x) :: drop d rest)

theorem look_drop_self (d : ℕ) : ∀ ρ : SymRegs, look (drop d ρ) d = none
  | [] => rfl
  | (a,x) :: rest => by
    unfold drop
    cases e : Nat.beq a d
    · change look ((a,x) :: drop d rest) d = none
      rw [look,e]
      exact look_drop_self d rest
    · exact look_drop_self d rest

theorem look_drop_ne {d r : ℕ} (h : r ≠ d) : ∀ ρ : SymRegs, look (drop d ρ) r = look ρ r
  | [] => rfl
  | (a,x) :: rest => by
    unfold drop
    cases e : Nat.beq a d
    · change look ((a,x) :: drop d rest) r = _
      rw [look,look,look_drop_ne h rest]
    · have ne : Nat.beq a r = false := by
        cases f : Nat.beq a r
        · rfl
        · exact (h ((Nat.eq_of_beq_eq_true f).symm.trans (Nat.eq_of_beq_eq_true e))).elim
      change look (drop d rest) r = _
      rw [look,ne,look_drop_ne h rest]
      rfl

theorem look_drop {d r : ℕ} {w : UInt64} (h : look (drop d ρ) r = some w) :
    r ≠ d ∧ look ρ r = some w := by
  have ne : r ≠ d := by
    rintro rfl
    rw [look_drop_self] at h
    cases h
  exact ⟨ne,by rwa [look_drop_ne ne] at h⟩

/-- Dropping a written register keeps the outer registers. -/
theorem Keep.drop {d : ℕ} (hd : lo ≤ d ∧ d ≤ hi) (h : Keep lo hi σ ρ) :
    Keep lo hi (drop d σ) ρ := by
  intro r v hr k
  rw [look_drop_ne (by omega)]
  exact h r v hr k

/-! ## Single instructions -/

/-- One ALU instruction on the concrete state. -/
theorem rawStep {o : AluOp} {dst : Reg} {args : List (Src Reg)} (h : Abs s pc ρ)
    (hc : (P.env t).code = C) (hi : C[pc]? = some (none,.alu o dst args))
    (ha : args.length = o.arity) (vs : List ℕ)
    (hv : args.mapM (s.val (P.env t)) = some vs) (hu : o.unspec vs = none) :
    Lane P t R M N s (s.set dst (o.apply vs)).adv blank := by
  have hr : (P.env t).code[s.pc]? = some (none,.alu o dst args) := by rw [hc,h.2.1,hi]
  exact Lane.pure (fun sc => by cases sc <;> simp [reached,hr])
    (ptx_step_alu h.1 hr ha hv hu)

theorem wideWord {a b x : ℕ} (ha : a < 2^64) (hb : b < 2^64)
    (hx : (2^64 + a - b) % 2^64 = x) :
    (AluOp.cvt 64 128 false).apply [(AluOp.sub 128).apply [a,b]] = (u x).toNat := by
  rw [toNat_ofNat_lt (by omega)]
  change ofInt 128 ((a:ℤ) - b) % 2^128 % 2^64 = x
  unfold ofInt
  omega

theorem wideCarry {a b y : ℕ} (ha : a < 2^64) (hb : b < 2^64)
    (hy : (if b ≤ a then 1 else 0) = y) :
    (AluOp.setp .ge 128 false).apply [a,b] = (u y).toNat := by
  rw [toNat_ofNat_lt (by split at hy <;> omega)]
  change (if Cmp.on .ge 128 false a b then 1 else 0) = y
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,decide_eq_true_eq]
  split at hy <;> split <;> omega

/-- A 128-bit subtraction, its carry test and the truncation of the difference. The
register `d` of the wide difference leaves the symbolic registers. -/
theorem wideStep {d c e : Reg} {args : List (Src Reg)} {a b x y : ℕ} (h : Abs s pc σ)
    (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (i0 : C[pc]? = some (none,.alu (.sub 128) d args))
    (i1 : C[pc+1]? = some (none,.alu (.setp .ge 128 false) c args))
    (i2 : C[pc+2]? = some (none,.alu (.cvt 64 128 false) e [.reg d]))
    (hs : sources σ args = some [u a,u b]) (hs' : sources (drop d σ) args = some [u a,u b])
    (ha : a < 2^64) (hb : b < 2^64) (hcd : d ≠ c)
    (hx : (2^64 + a - b) % 2^64 = x) (hy : (if b ≤ a then 1 else 0) = y) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+3) ((e,u x)::(c,u y)::drop d σ) := by
  have words : [u a,u b].map UInt64.toNat = [a,b] := by
    rw [List.map_cons,List.map_cons,List.map_nil,toNat_ofNat_lt ha,toNat_ofNat_lt hb]
  obtain ⟨vals,len⟩ := sources_ok h hw hs
  rw [words] at vals
  have l1 := rawStep (R := R) (M := M) (N := N) h hc i0 len [a,b] vals rfl
  have a1 : Abs (s.set d ((AluOp.sub 128).apply [a,b])).adv (pc+1) (drop d σ) :=
    ⟨h.1,congrArg (·+1) h.2.1,fun r w k => by
      obtain ⟨ne,k'⟩ := look_drop k
      rw [tstate_adv_regs,tstate_set_regs_ne _ ne]
      exact h.2.2 r w k'⟩
  obtain ⟨vals1,-⟩ := sources_ok a1 hw hs'
  rw [words] at vals1
  have l2 := rawStep (R := R) (M := M) (N := N) a1 hc i1 len [a,b] vals1 rfl
  have a2 := a1.set c (u y)
  rw [← wideCarry ha hb hy] at a2
  have vals2 : [Src.reg d].mapM (((s.set d ((AluOp.sub 128).apply [a,b])).adv.set c
      ((AluOp.setp .ge 128 false).apply [a,b])).adv.val (P.env t)) =
      some [(AluOp.sub 128).apply [a,b]] := by
    simp [TState.val,tstate_set_regs_ne _ hcd]
  have l3 := rawStep (R := R) (M := M) (N := N) a2 hc i2 rfl _ vals2 rfl
  have a3 := a2.set e (u x)
  rw [← wideWord ha hb hx] at a3
  exact ⟨_,(l1.before l2).before l3,a3⟩

/-! ## Rules on a reached state -/

/-- The operand of instruction 37, read from the kept registers. -/
theorem first36 {x : ℕ} (h : look ρ 36 = some (u x)) :
    sources ρ [.reg 36] = some ([x].map u) := by
  change (look ρ 36).bind _ = _
  rw [h]
  rfl

/-- One ALU instruction of the segment on natural-number words. -/
theorem alu (r : Reach P t R M N s pc ρ) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (K : ConvertCode C) (dst : Reg) (ws : List ℕ) (v : ℕ)
    {o : AluOp} {args : List (Src Reg)}
    (hi : segment[pc - 37]? = some (none,.alu o dst args)) (hp : 37 ≤ pc)
    (hs : sources ρ args = some (ws.map u)) (hb : Small ws) (ha : ws.length = o.arity)
    (hu : o.unspec ws = none) (he : o.apply ws = v) (hv : v < 2^64) :
    Reach P t R M N s (pc+1) ((dst,u v)::ρ) :=
  r.next fun _ hy => Sum.DecisionFirst.FP.step hy hc hw (K.get hi hp) hs hb ha hu he hv

/-- A 128-bit subtraction of the segment with its carry test and its truncation. -/
theorem subtract (r : Reach P t R M N s pc ρ) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (K : ConvertCode C) (d c e : Reg) (a b x y : ℕ)
    {args : List (Src Reg)}
    (i0 : segment[pc - 37]? = some (none,.alu (.sub 128) d args))
    (i1 : segment[pc + 1 - 37]? = some (none,.alu (.setp .ge 128 false) c args))
    (i2 : segment[pc + 2 - 37]? = some (none,.alu (.cvt 64 128 false) e [.reg d]))
    (hp : 37 ≤ pc)
    (hs : sources ρ args = some [u a,u b]) (hs' : sources (drop d ρ) args = some [u a,u b])
    (ha : a < 2^64) (hb : b < 2^64) (hcd : d ≠ c)
    (hx : (2^64 + a - b) % 2^64 = x) (hy : (if b ≤ a then 1 else 0) = y) :
    Reach P t R M N s (pc+3) ((e,u x)::(c,u y)::drop d ρ) :=
  r.next fun _ hy' => wideStep hy' hc hw (K.get i0 hp) (K.get i1 (by omega))
    (K.get i2 (by omega)) hs hs' ha hb hcd hx hy

/-- A branch of the segment whose predicate register is zero. -/
theorem skip (r : Reach P t R M N s pc ρ) (hc : (P.env t).code = C)
    (K : ConvertCode C) {dest p : ℕ}
    (hi : segment[pc - 37]? = some (some (p,true),.bra dest)) (hp : 37 ≤ pc)
    (hr : look ρ p = some 0) : Reach P t R M N s (pc+1) ρ :=
  r.next fun _ hy => Block.fall hy hc (K.get hi hp) hr

/-- A branch of the segment whose predicate register is one. -/
theorem jump (r : Reach P t R M N s pc ρ) (hc : (P.env t).code = C)
    (K : ConvertCode C) {dest p : ℕ}
    (hi : segment[pc - 37]? = some (some (p,true),.bra dest)) (hp : 37 ≤ pc)
    (hr : look ρ p = some 1) : Reach P t R M N s dest ρ :=
  r.next fun _ hy => Block.taken hy hc (K.get hi hp) hr (by decide)

/-- Discharge the bounds of the source words of one instruction. -/
macro "lift_small" : tactic =>
  `(tactic| (repeat' (first | exact trivial | refine And.intro ?_ ?_)) <;> omega)

/-- Discharge `Keep` for a register list built by the conversion. -/
macro "lift_keep" : tactic =>
  `(tactic| repeat (first | exact Keep.nil _ _ _ | refine Keep.cons (by decide) ?_ |
    refine Keep.drop (by decide) ?_))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftConvert
