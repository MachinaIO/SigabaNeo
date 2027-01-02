import SigabaNeoStd.GPU.PTX.Exec

/-! The single-thread step of the approximate `.f32` reciprocal, `rcp.approx.f32` without `.ftz`. -/

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-- An unguarded approximate reciprocal whose source reads `x` steps exactly to the states that store
a result PTX admits for `x` (`Lachesis.Float.Holds`) in the destination and advance the pc. The step
emits no events. -/
theorem rcp_step {env : Env Reg Loc} {s : TState Reg} {src : Src Reg} {d : Reg} {x : ℕ}
    (hf : s.fault = false)
    (hc : env.code[s.pc]? = some (none, .approx .rcp false d [src]))
    (hv : s.val env src = some x) {o : StepOut Loc} {z : TState Reg} :
    Valid env s o z ↔
      ∃ y, Lachesis.Float.Holds .rcp false [x] y ∧ o = recPure ∧ z = (s.set d y).adv := by
  unfold Valid; rw [hc]
  constructor
  · rintro ⟨⟨⟨xs, y⟩, hy⟩, h⟩
    simp only [step, Instr.step, hf, Guard.eval, List.mapM_cons, List.mapM_nil, hv,
      Float.stepApprox, Float.Fn.arity, Bind.bind, Option.bind, guard,
      List.length_singleton, ite_true, Pure.pure] at h
    split_ifs at h with hx
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    subst hx
    exact ⟨y, hy, h.1.symm, h.2.symm⟩
  · rintro ⟨y, hy, rfl, rfl⟩
    refine ⟨⟨([x], y), hy⟩, ?_⟩
    simp [step, Instr.step, hf, Guard.eval, hv, Float.stepApprox, Float.Fn.arity, recPure]
