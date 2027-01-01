import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WorkLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionRequest
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFPModel

/-!
# The resumable state shared by the first and subsequent decision launches
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The status for a comparison code: 1 accepts, 0 retries and 2 refines. -/
def statusOf : ℕ → ℕ
  | 1 => 0
  | 0 => 4
  | _ => 5

theorem code_le (result : Option Bool) : FP.code result ≤ 2 := by
  rcases result with _|_|_ <;> decide

theorem status_lt (result : Option Bool) : statusOf (FP.code result) < 2^(8*4) := by
  rcases result with _|_|_ <;> decide

/-- A lane may report any final memory that agrees on its write set. -/
theorem recast {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop} {A N N' : Mem}
    {s z : Thread} (h : Lane P t R A N s z W) (same : ∀ l, W l → N l = N' l) :
    Lane P t R A N' s z W :=
  Block.Spec.change h (.refl _) ⟨fun _ _ => rfl,same⟩

namespace Save

/-- The sum and the bound as stored by both decision kernels. -/
def saved (x y : ℕ) (p q e : UInt64) : List UInt64 :=
  [p,q,u (Fixed.word x 0),u (Fixed.word x 1),u (Fixed.word x 2),u (Fixed.word x 3),
    u (Fixed.word x 4),u (Fixed.word x 5),u (Fixed.word x 6),u (Fixed.word x 7),e,
    u (Fixed.word y 0),u (Fixed.word y 1),u (Fixed.word y 2),u (Fixed.word y 3),
    u (Fixed.word y 4),u (Fixed.word y 5),u (Fixed.word y 6),u (Fixed.word y 7)]

theorem written_iff (ws : List WriteSet) (l : Loc) : written ws l ↔ ∃ w ∈ ws, w l := by
  induction ws with
  | nil => exact ⟨fun h => h.elim,fun ⟨_,h,_⟩ => absurd h (List.not_mem_nil)⟩
  | cons w ws ih =>
    change w l ∨ written ws l ↔ _
    rw [ih]
    simp only [List.mem_cons,exists_eq_or_imp]

end Save

/-- Coin, accumulator and bound at the offsets in the CUDA workspace.
The full 352-bit accumulator includes the two words below the interval. -/
structure Workspace (base w : ℕ) (work : Buffer) (m : Mem) (x y : ℕ) (a : Request) : Prop where
  coins : ∀ i < 3, work.initialized m 8 (WorkLayout.coinIndex base w+i) (a.word i)
  sum : ∀ i < 11, work.initialized m 4 (WorkLayout.sumIndex base w+i) (Fixed.word x i)
  bound : ∀ i < 8, work.initialized m 4 (WorkLayout.sumIndex base w+11+i) (Fixed.word y i)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
