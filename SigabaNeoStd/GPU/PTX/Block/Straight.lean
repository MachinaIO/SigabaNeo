import SigabaNeoStd.GPU.PTX.Block.Symbolic

/-! Straight-line PTX integer computations. Register numbers in a block are
relative to a base register. A client may propagate concrete natural numbers
or tags for arithmetic invariants. Both use the same proof of coverage,
exact register reads and preservation of the rest of the register file. -/

namespace PtxSym.Block.Straight
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

abbrev File (α : Type) := List (Reg × α)

def find {α : Type} : File α → Reg → Option α
  | [], _ => none
  | (a,v)::ρ, r => cond (Nat.beq a r) (some v) (find ρ r)

variable {α : Type} {ρ σ : File α} {s : Thread} {base : ℕ} {val : α → ℕ}

def Tracks (val : α → ℕ) (base : ℕ) (s : Thread) (ρ : File α) :=
  ∀ r v, find ρ r = some v → s.regs (base+r) = some (val v)

def Reads (val : α → ℕ) (base : ℕ) (s : Thread) (σ : File α) :=
  ∀ r v, (r,v) ∈ σ → s.regs (base+r) = some (val v)

theorem Tracks.set (h : Tracks val base s ρ) (r : Reg) (v : α) :
    Tracks val base (s.set (base+r) (val v)).adv ((r,v)::ρ) := by
  intro a b hb
  rw [find] at hb
  by_cases e : r = a
  · subst a
    rw [Nat.beq_refl,Bool.cond_true] at hb
    cases hb
    simp [TState.set,TState.adv]
  · have ne : Nat.beq r a = false := by
      cases h : Nat.beq r a
      · rfl
      · exact (e (Nat.eq_of_beq_eq_true h)).elim
    rw [ne,Bool.cond_false] at hb
    simp [TState.set,TState.adv,Ne.symm e,h _ _ hb]

private theorem mem_of_find {a : Reg} {b : α} (e : find ρ a = some b) : (a,b) ∈ ρ := by
  induction ρ with
  | nil => cases e
  | cons u ρ ih =>
    rcases u with ⟨r,v⟩
    rw [find] at e
    cases ne : Nat.beq r a
    · rw [ne,Bool.cond_false] at e
      exact List.mem_cons_of_mem _ (ih e)
    · rw [ne,Bool.cond_true] at e
      cases e
      rw [← Nat.eq_of_beq_eq_true ne]
      exact List.mem_cons_self

theorem Reads.tracks (h : Reads val base s σ) : Tracks val base s σ :=
  fun r v e => h r v (mem_of_find e)

def shift (b : ℕ) : Src Reg → Src Reg
  | .reg r => .reg (b+r)
  | .disp r w j => .disp (b+r) w j
  | a => a

def relocate (b : ℕ) : PInstr → PInstr
  | (none,.alu o r args) => (none,.alu o (b+r) (args.map (shift b)))
  | i => i

/-- The actual instructions must match, including all operand widths
and immediates. This proposition makes no assumption about the compiler. -/
def At (b : ℕ) (body : List PInstr) (C : List PInstr) (pc k : ℕ) :=
  (C.drop pc).take k = (body.take k).map (relocate b)

theorem localAt (C : List PInstr) (pc k : ℕ) : At 0 (C.drop pc) C pc k := by
  have hs : shift 0 = id := by funext a;cases a <;> simp [shift]
  have hr : relocate 0 = id := by
    funext i
    unfold relocate
    split <;> simp [hs]
  simp [At,hr]

abbrev Eval (α : Type) := File α → AluOp → List (Src Reg) → Option α

def Sound (op : Eval α) (val : α → ℕ) (b : ℕ) : Prop :=
  ∀ {s : Thread} {ρ : File α} {o : AluOp} {args : List (Src Reg)} {v : α},
    Tracks val b s ρ → ∀ e : Env Reg Loc, op ρ o args = some v →
      ∃ vs, args.length = o.arity ∧ (args.map (shift b)).mapM (s.val e) = some vs ∧
        o.unspec vs = none ∧ o.apply vs = val v

def scan (op : Eval α) (permit : Reg → Bool) : ℕ → List PInstr → File α → Option (File α)
  | 0 => fun _ ρ => some ρ
  | n+1 => fun C ρ => match C with
    | (none,.alu o r args)::cs =>
      if permit r then (op ρ o args).bind fun v => scan op permit n cs ((r,v)::ρ) else none
    | _ => none

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet}
  {M N : Mem} {permit : Reg → Bool} {k : ℕ} {C : List PInstr} {op : Eval α}

theorem scan_sound (sound : Sound op val base) (h : Tracks val base s ρ) (safe : s.fault = false)
    (hc : At base C (P.env t).code s.pc k) (ok : scan op permit k C ρ = some σ) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = s.pc+k ∧
      Tracks val base z σ ∧
      ∀ a, (∀ i, permit i = true → a ≠ base+i) → z.regs a = s.regs a := by
  induction k generalizing s C ρ with
  | zero =>
    rw [scan,Option.some.injEq] at ok
    subst σ
    exact ⟨s,Lane.nil _,safe,rfl,h,fun _ _ => rfl⟩
  | succ k ih =>
    simp only [scan] at ok
    split at ok
    next o r args cs =>
      split at ok
      next pass =>
        obtain ⟨v,ho,next⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨vs,len,read,hu,result⟩ := sound h (P.env t) ho
        unfold At at hc
        rw [List.take_succ_cons,List.map_cons] at hc
        have line : (P.env t).code[s.pc]? =
            some (none,.alu o (base+r) (args.map (shift base))) := by
          rw [← Nat.add_zero s.pc,← List.getElem?_drop,← List.getElem?_take_of_lt
            (Nat.zero_lt_succ k),hc]
          rfl
        have u := ptx_step_alu safe line (by rwa [List.length_map]) read hu
        rw [result] at u
        let y := (s.set (base+r) (val v)).adv
        have first : Lane P t R M N s y blank :=
          Lane.pure (fun sc => by cases sc <;> simp [reached,line]) u
        have rest : At base cs (P.env t).code y.pc k := by
          have d := congrArg (List.drop 1) hc
          rw [List.drop_take,List.drop_drop] at d
          exact d
        obtain ⟨z,path,hz,pc,hz',eq⟩ := ih (h.set _ _) safe rest next
        refine ⟨z,first.before path,hz,pc.trans ?_,hz',?_⟩
        · change s.pc+1+k = _
          omega
        · intro a ha
          rw [eq _ ha]
          simp [TState.adv,TState.set,ha r pass]
      · contradiction
    · contradiction

end PtxSym.Block.Straight
