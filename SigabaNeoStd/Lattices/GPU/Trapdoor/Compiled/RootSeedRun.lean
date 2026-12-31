import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootPowerWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSteps

/-!
# Evaluating arithmetic lines of the roots kernel on concrete words

`exec` runs a list of unguarded arithmetic instructions whose operands are
registers and immediates. `run` replays its result on the machine one
instruction at a time. `verdict` is a closed Boolean test of one such run
from the registers `A`. `settle` extends an accepted run to any further
registers that the instructions do not write.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {C : List PInstr} {ρ A B W σ : SymRegs} {r : ℕ} {v : UInt64}

/-- A register or an immediate operand. -/
def arg (ρ : SymRegs) : Src ℕ → Option UInt64
  | .reg r => look ρ r
  | .imm n => symSrc [] (.imm n)
  | _ => none

def args (ρ : SymRegs) : List (Src ℕ) → Option (List UInt64)
  | [] => some []
  | a :: rest => (arg ρ a).bind fun x => (args ρ rest).map (x :: ·)

/-- One unguarded arithmetic instruction. -/
def step (ρ : SymRegs) : PInstr → Option SymRegs
  | (none,.alu o d as) => ((args ρ as).bind (eval o)).map fun v => (d,v) :: ρ
  | _ => none

def exec : List PInstr → SymRegs → Option SymRegs
  | [], ρ => some ρ
  | i :: is, ρ => (step ρ i).bind (exec is)

theorem step_some {i : PInstr} (h : step ρ i = some σ) :
    ∃ o d as xs v, i = (none,.alu o d as) ∧ args ρ as = some xs ∧ eval o xs = some v ∧
      σ = (d,v) :: ρ := by
  unfold step at h
  split at h
  · rename_i o d as
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨xs,hs,ho⟩ := Option.bind_eq_some_iff.mp hv
    exact ⟨o,d,as,xs,v,rfl,hs,ho,rfl⟩
  · cases h

theorem look_append (r : ℕ) : ∀ A B : SymRegs,
    look (A ++ B) r = (look A r).or (look B r)
  | [], B => rfl
  | (a,x) :: A, B => by
    rw [List.cons_append, look, look, look_append r A B]
    cases Nat.beq a r <;> rfl

theorem look_mem : ∀ {A : SymRegs}, look A r = some v → (r,v) ∈ A
  | (a,x) :: A, h => by
    rw [look] at h
    cases hb : Nat.beq a r <;> rw [hb] at h
    · exact List.mem_cons_of_mem _ (look_mem h)
    · obtain rfl := Nat.eq_of_beq_eq_true hb
      cases h
      exact List.mem_cons_self

private theorem arg_src {a : Src ℕ} {x : UInt64} (h : arg ρ a = some x) : src ρ a = some x := by
  cases a with
  | reg r => exact h
  | imm n => exact h
  | shared n => cases h
  | disp r w k => cases h

private theorem args_sources : ∀ {as : List (Src ℕ)} {xs : List UInt64},
    args ρ as = some xs → sources ρ as = some xs
  | [], _, h => h
  | a :: rest, xs, h => by
    rw [args] at h
    obtain ⟨x,hx,hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys,hy,rfl⟩ := Option.map_eq_some_iff.mp hs
    rw [sources, arg_src hx, args_sources hy]
    rfl

private theorem arg_append {a : Src ℕ} {x : UInt64} (h : arg A a = some x) :
    arg (A ++ B) a = some x := by
  cases a with
  | reg r =>
    change look (A ++ B) r = some x
    rw [look_append, show look A r = some x from h]
    rfl
  | imm n => exact h
  | shared n => cases h
  | disp r w k => cases h

private theorem args_append : ∀ {as : List (Src ℕ)} {xs : List UInt64},
    args A as = some xs → args (A ++ B) as = some xs
  | [], _, h => h
  | a :: rest, xs, h => by
    rw [args] at h
    obtain ⟨x,hx,hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys,hy,rfl⟩ := Option.map_eq_some_iff.mp hs
    rw [args, arg_append hx, args_append hy]
    rfl

/-- A run only prepends the registers it writes. -/
theorem exec_append : ∀ {is : List PInstr} {A σ : SymRegs}, exec is A = some σ →
    exec is (A ++ B) = some (σ ++ B)
  | [], _, _, h => by cases h; rfl
  | i :: is, A, σ, h => by
    rw [exec] at h
    obtain ⟨τ,hi,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o,d,as,xs,v,rfl,hs,ho,rfl⟩ := step_some hi
    rw [exec, step, args_append hs, Option.bind_some, ho, Option.map_some, Option.bind_some]
    exact exec_append (A := (d,v) :: A) rest

/-- The machine follows an accepted run through the listed lines. -/
theorem run (hc : (P.env t).code = C) (hw : (P.env t).window = 0) :
    ∀ {is : List PInstr} {s : Thread} {pc : ℕ} {ρ σ : SymRegs}, Abs s pc ρ →
      (∀ j (hj : j < is.length), C[pc+j]? = some is[j]) → exec is ρ = some σ →
      ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+is.length) σ
  | [], s, pc, ρ, σ, h, _, he => by cases he; exact ⟨s,.nil s,h⟩
  | i :: is, s, pc, ρ, σ, h, code, he => by
    rw [exec] at he
    obtain ⟨τ,hi,rest⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨o,d,as,xs,v,rfl,hs,ho,rfl⟩ := step_some hi
    obtain ⟨val,unspec,arity⟩ := eval_ok ho
    obtain ⟨vals,len⟩ := sources_ok h hw (args_sources hs)
    obtain ⟨a,first,ha⟩ := aluStep (R := R) (M := M) (N := N) h hc
      (code 0 (Nat.succ_pos _)) (len.trans arity) _ vals unspec v val
    obtain ⟨z,more,hz⟩ := run hc hw ha (fun j hj => by
      rw [show pc+1+j = pc+(j+1) by omega]
      exact code (j+1) (Nat.succ_lt_succ hj)) rest
    rw [List.length_cons, show pc+(is.length+1) = pc+1+is.length by omega]
    exact ⟨z,first.before more,hz⟩

/-- The run from `A` succeeds, writes only registers accepted by `ok`, none
of which `A` holds, and leaves the values `out`. -/
def verdict (is : List PInstr) (A out : SymRegs) (ok : ℕ → Bool) : Bool :=
  match exec is A with
  | some σ =>
      decide (σ.drop is.length = A) && (σ.take is.length).all (fun x => ok x.1) &&
        A.all (fun x => !ok x.1) &&
        out.all (fun x => decide (look (σ.take is.length) x.1 = some x.2))
  | none => false

theorem settle {is : List PInstr} {out : SymRegs} {ok : ℕ → Bool}
    (h : verdict is A out ok = true) (keep : ∀ x ∈ ρ, ok x.1 = false) :
    ∃ σ, exec is (A ++ ρ) = some σ ∧
      ∀ r v, look (out ++ (A ++ ρ)) r = some v → look σ r = some v := by
  unfold verdict at h
  split at h
  · rename_i σ he
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨tail,fresh⟩,old⟩,values⟩ := h
    refine ⟨σ ++ ρ,exec_append he,fun r v hv => ?_⟩
    have split : σ ++ ρ = σ.take is.length ++ (A ++ ρ) := by
      rw [← List.append_assoc, ← tail, List.take_append_drop]
    rw [split, look_append]
    rw [look_append] at hv
    cases ho : look out r with
    | some x =>
      rw [ho] at hv
      cases hv
      rw [values _ (look_mem ho)]
      rfl
    | none =>
      rw [ho] at hv
      have hv' : look (A ++ ρ) r = some v := hv
      have stale : ok r = false := by
        rcases List.mem_append.mp (look_mem hv') with m|m
        · exact old _ m
        · exact keep _ m
      cases hw : look (σ.take is.length) r with
      | some x => rw [fresh _ (look_mem hw)] at stale; cases stale
      | none => exact hv'
  · cases h

/-- Lines `pc` to `pc+n-1` of `C` on an accepted run, keeping every register
of `ρ` that the lines do not write. -/
theorem jump {pc n : ℕ} {out : SymRegs} {ok : ℕ → Bool} (h : Abs s pc (A ++ ρ))
    (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (len : ((C.drop pc).take n).length = n)
    (good : verdict ((C.drop pc).take n) A out ok = true)
    (keep : ∀ x ∈ ρ, ok x.1 = false) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+n) (out ++ (A ++ ρ)) := by
  obtain ⟨σ,he,sub⟩ := settle good keep
  obtain ⟨z,lane,hz⟩ := run (R := R) (M := M) (N := N) hc hw h (fun j hj => by
    rw [List.getElem_take, List.getElem_drop]
    exact List.getElem?_eq_getElem _) he
  rw [len] at hz
  exact ⟨z,lane,hz.sub sub⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
