import SigabaNeoStd.GPU.PTX.Block.Bounded

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! A bounded run can use a larger scheduling rule whenever the additional
moves are blocked until the group stops. Track an invariant through each
environment move and instruction, including the final observation. -/

namespace Rule

variable {X A : Type} {D E : Rule X A} {F K : X → Prop} {x : X} {k : ℕ}

theorem Bounded.protect (h : D.Bounded F k x) (init : K x)
    (edges : E.edge = D.edge)
    (allowed : ∀ a, D.permits a → E.permits a)
    (busy : ∀ y, D.Can y → ∀ a z, E.permits a → E.edge y a z → D.permits a)
    (env : ∀ y z, E.rely y z → D.rely y z)
    (effect : ∀ y a z, D.effect y a z → E.effect y a z)
    (stable : ∀ y z, E.rely y z → K y → K z)
    (keep : ∀ y a z, D.effect y a z → K y → K z) :
    E.Bounded (fun y => F y ∧ K y) k x := by
  induction h with
  | done finish => exact .done fun y hy => ⟨finish y (env _ _ hy),stable _ _ hy init⟩
  | more enabled safe go ih =>
    refine .step fun y hy => ?_
    have can := enabled y (env _ _ hy)
    constructor
    · obtain ⟨a,z,ha,hz⟩ := can
      exact ⟨a,z,allowed _ ha,edges.symm ▸ hz⟩
    intro a z ha hz
    have ok := busy _ can _ _ ha hz
    have good := safe y (env _ _ hy) a z ok (edges ▸ hz)
    exact ⟨effect _ _ _ good,ih y (env _ _ hy) a z ok (edges ▸ hz)
      (keep _ _ _ good (stable _ _ hy init))⟩

end Rule

end PtxSym.Block
