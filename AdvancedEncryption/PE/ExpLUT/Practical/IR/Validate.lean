import PE.ExpLUT.Practical.IR.Import
import PE.ExpLUT.Practical.IR.Semantics

/-! Graph validation includes effect ownership and allocation uniqueness in each stage. -/
namespace ExpLUTIR
set_option autoImplicit false

/-- Nodes with an allocation in the stage's immutable coin tape. -/
def Op.owner : Op → Option Stage
  | .trap | .left | .lift | .message | .initial | .helpers | .top | .compact => some .setup
  | .extension | .samplePre => some .keyGen
  | .ternary | .errA | .errMsg | .errInit | .errH | .errTop | .errCompact => some .enc
  | _ => none

def sites (s : Stage) := (program s).ops.filter (fun o => o.owner.isSome)

def Graph.legal {Γ : List Ty} {u : Ty} (s : Stage) (g : Graph Γ u) : Bool :=
  let draws := g.ops.filter (fun o => o.owner.isSome)
  decide draws.Nodup && draws.all (fun o => decide (o.owner = some s)) &&
    (sites s).all (fun o => draws.contains o)

/-- Changing the order of independent draws preserves the check.
Cloning an effectful instruction does not. -/
def validate (s : Stage) (l : Listing) : Option (Body s) := do
  let g ← l.check [s.input] s.output
  if g.legal s then some g else none

theorem legal (s : Stage) : (program s).legal s = true := by cases s <;> decide

theorem validates (s : Stage) : validate s (program s).erase = some (program s) := by
  rw [validate,Graph.checked]
  simp [legal]

theorem no_redraw {s : Stage} {l : Listing} {g : Body s} (h : validate s l = some g) :
    let draws := g.ops.filter (fun o => o.owner.isSome)
    draws.Nodup ∧ ∀ op, op ∈ draws ↔ op ∈ sites s := by
  have ok : g.legal s = true := by
    obtain ⟨g',_,pass⟩ := Option.bind_eq_some_iff.mp h
    split at pass
    next hl =>
      cases pass
      exact hl
    next => contradiction
  simp only [Graph.legal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at ok
  have named (o : Op) (a : o.owner = some s) : o ∈ sites s := by
    cases s <;> cases o <;> first | contradiction | decide
  exact ⟨ok.1.1,fun op => ⟨fun h => named op (ok.1.2 op h),ok.2 op⟩⟩

/-- Four external listings with a fixed order of public entry points. -/
structure Bundle where
  setup : Listing
  keyGen : Listing
  enc : Listing
  dec : Listing
  deriving Repr, DecidableEq

def Bundle.stage (x : Bundle) : Stage → Listing
  | .setup => x.setup
  | .keyGen => x.keyGen
  | .enc => x.enc
  | .dec => x.dec

def exportProgram : Bundle := ⟨setup.erase,keyGen.erase,enc.erase,dec.erase⟩

theorem exported (s : Stage) : exportProgram.stage s = (program s).erase := by
  cases s <;> rfl

def Bundle.valid (x : Bundle) : Bool :=
  [Stage.setup,.keyGen,.enc,.dec].all fun s => (validate s (x.stage s)).isSome

theorem valid_export : exportProgram.valid = true := by
  simp [Bundle.valid, exported, validates]

/-- Exact target for the four graphs recognized by the specialized
compiler. The generic type checker is independent of this test. -/
def canonical (x : Bundle) : Bool := x.valid && decide (x = exportProgram)

theorem canonical_iff {x : Bundle} : canonical x ↔ x = exportProgram := by
  simp only [canonical,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨h.symm ▸ valid_export,h⟩⟩

theorem installed {x : Bundle} (h : canonical x) (s : Stage) :
    validate s (x.stage s) = some (program s) := by
  rw [canonical_iff.mp h,exported,validates]

end ExpLUTIR
