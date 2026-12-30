import SigabaNeoStd.GPU.PTX.Exec

namespace PtxSym.Grid
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T E : Type} {P : Prog T Nat Nat Loc Reg} {n : ℕ}

/-- The order condition for data-parallel launches. A lane's instructions
are ordered, and an instruction supplying a byte to a load precedes it. No
cross-lane order on unrelated instructions or coherence is prescribed.

Lachesis's D-NTA omits ordinary register/address dependencies. In particular
those can matter when a thread reads a pointer from a descriptor before
storing through it. Keep this condition explicit and separate from Admitted. -/
def Grounded (G : Exec (ids T Nat Nat Loc) E) : Prop :=
  ∃ time : T → ℕ → ℕ, (∀ t, StrictMono (time t)) ∧
    ∀ w l r, G.rf w l r →
      ∀ t i k o u j m p, G.ev w = .own t (t, i) k o →
        G.ev r = .own u (u, j) m p → time t i < time u j

/-- The same later effects at a possible first fault as in Prog.Undefined. -/
def Issued (P : Prog T Nat Nat Loc Reg) (rs : T → Trace) : Prop :=
  ∀ t, Prog.Later (P.env t) (P.env t).start (rs t)

/-- A bound and absence of faults, including any issued effects past a
potential failing instruction. No hang is excluded by an order premise. -/
def Safe (P : Prog T Nat Nat Loc Reg) : Prop :=
  (∃ bound, ∀ rs, Issued P rs →
    ∀ (E : Type) (G : Exec (ids T Nat Nat Loc) E), P.Executes rs G → G.Admitted → Grounded G →
      (∀ t, (rs t).length ≤ bound) ∧ ¬ G.Wrong ∧ ¬ G.Faulty ∧
      ∀ pre, (∀ t, pre t <+: rs t) → ¬ P.Stuck pre) ∧ ¬ P.Hangs

/-- Execution, including a complete Lachesis witness and universal readback. -/
def Executes (P : Prog T Nat Nat Loc Reg) (sizes : Fin n → ℕ) (status : UInt32)
    (views : Fin n → ByteArray) : Prop :=
  Safe P ∧
  (∃ rs, P.Complete rs ∧ P.Runs rs ∧
    ∃ (E : Type) (G : Exec (ids T Nat Nat Loc) E), P.Executes rs G ∧ G.Admitted ∧ Grounded G) ∧
  (∀ rs, P.Complete rs → P.Runs rs →
    ∀ (E : Type) (G : Exec (ids T Nat Nat Loc) E), P.Executes rs G → G.Admitted → Grounded G →
      PreservesReadOnly n G ∧ ReadsOutput G sizes status views)

end PtxSym.Grid
