import SigabaNeoStd.GPU.PTX.Block.Semantics
import SigabaNeoStd.GPU.PTX.Entry

/-!
# Native launches over resident buffers

The next call may read any byte of a live allocation. Check every such byte,
including padding, on all schedules. Never-written locations are represented
by `none` and stay uninitialised when passed to the next kernel.
-/

namespace SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front PtxSym.Block

abbrev Contents (heap : List Alloc) :=
  (i : Fin heap.length) → Fin heap[i].size → Option (Fin 256)

namespace Contents

variable {heap : List Alloc}

def value : Option (Fin 256) → Val
  | none => .leftover
  | some b => .num b.val

theorem value_injective : Function.Injective value := by
  intro x y h
  cases x <;> cases y <;> simp [value] at h ⊢
  exact Fin.ext h

def Handoff (after : Contents heap) (m : Loc → Val) : Prop :=
  ∀ i j, m (.heap i.val j.val) = value (after i j)

/-- Only the data of each allocation is replaced. Pointer values and sizes
are invariant, independently of the launch geometry. -/
def restore (after : Contents heap) : List Alloc := List.ofFn fun i : Fin heap.length =>
  {heap[i] with init := fun j => if h : j < heap[i].size then after i ⟨j,h⟩ else none}

theorem restored {after : Contents heap} {m : Loc → Val}
    (h : Handoff after m) (next : KLaunch) (d : KDecoded) (i : Fin heap.length)
    (j : Fin heap[i].size) :
    ({next with allocs := restore after} : KLaunch).init d (.heap i.val j.val) =
      m (.heap i.val j.val) := by
  rw [h i j]
  change (match ((restore after)[i.val]?).bind (·.init j.val) with
    | some n => Val.num n.val
    | none => Val.leftover) = _
  simp only [restore,List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.bind_some, j.isLt]
  cases after i j <;> rfl

theorem Handoff.unique {after other : Contents heap} {m : Loc → Val}
    (h : Handoff after m) (h' : Handoff other m) : after = other := by
  funext i j
  exact value_injective ((h i j).symm.trans (h' i j))

end Contents

/-- A native invocation inside a larger controller. Slot permissions are
the same as for a normal PTX call. Local and shared storage never survive
the end of a launch. -/
def Resident (image : Artifact) (ℓ : KLaunch) (numOut : ℕ) (after : Contents ℓ.allocs) : Prop :=
  ∃ d, decodeEntry image = some d ∧ 0 < ℓ.nctas ∧ 0 < ℓ.nthreads ∧ ℓ.Admits d ∧
    Total (ℓ.prog d) numOut (fun x => Ended (ℓ.prog d) x ∧ Contents.Handoff after x.mem)
      (initial (ℓ.prog d))

private theorem same_end {T : Type} {P : Machine T} {n k : ℕ}
    {x : State T} {F G : State T → Prop} (h : Total P n (fun y => Ended P y ∧ F y) x)
    (g : Total P k (fun y => Ended P y ∧ G y) x) :
    ∃ y, Ended P y ∧ F y ∧ G y := by
  induction h with
  | @done y post =>
    cases g with
    | done other => exact ⟨y,post.1,post.2,other.2⟩
    | more enabled _ _ =>
      obtain ⟨a,z,v⟩ := enabled
      exact (post.1.stopped a z v).elim
  | more enabled _ _ ih =>
    obtain ⟨a,z,v⟩ := enabled
    cases g with
    | done post => exact (post.1.stopped a z v).elim
    | more _ _ step => exact ih a z v (step a z v)

theorem Resident.unique {image : Artifact} {ℓ : KLaunch} {n : ℕ}
    {after other : Contents ℓ.allocs} (h : Resident image ℓ n after)
    (g : Resident image ℓ n other) : after = other := by
  obtain ⟨d,hd,_,_,_,h⟩ := h
  obtain ⟨d',hd',_,_,_,g⟩ := g
  obtain rfl := Option.some.inj (hd.symm.trans hd')
  obtain ⟨_,_,a,b⟩ := same_end h g
  exact a.unique b

end SigabaNeo.Hardware.PTX
