import SigabaNeoStd.GPU.PTX.Block.Symbolic

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

open Lean Meta Elab Tactic in
/-- Submit a fully specified trace to the kernel, avoiding elaborator
unification over long continuations and redundant register lookups. -/
elab "ptx_trace " tr:term : tactic => withMainContext do
  let g ← getMainGoal
  let arg ← Term.elabTermAndSynthesize tr none
  let proof ← instantiateMVars arg
  let ty ← instantiateMVars (← g.getType)
  if proof.hasMVar || ty.hasMVar then throwError "trace contains unresolved arguments"
  let result ← withOptions (Elab.async.set · false) do
    mkAuxTheorem ty proof (zetaDelta := true)
  g.assign result
  replaceMainGoal []

/-- Exact right sides of all live register constraints. These unfold
to the actual lookups only if the given trace yields those values. -/
def expectRegs : SymRegs → Prop
  | [] => True
  | (_,v)::rest => some v = some v ∧ expectRegs rest

theorem expect (ρ : SymRegs) : expectRegs ρ := by
  induction ρ with
  | nil => trivial
  | cons r rs ih => exact ⟨rfl,ih⟩

end PtxSym.Block
