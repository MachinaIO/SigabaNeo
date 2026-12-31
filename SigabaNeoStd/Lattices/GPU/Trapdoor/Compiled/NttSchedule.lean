import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttParallel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttResident

/-!
# Composition of the five radix-four passes

The three consecutive local passes operate on the same 128 data words
per warp. The two tables are shared read-only across all eight warps.
Only the end of the third pass requires a block barrier.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 550000

open Transform

variable {p n i j k : ℕ} {tab : Table p} {f : Bool} {a b v : ℕ → ZMod p}
  {M N : Mem} {P : Machine (Block.Threads n)} {c : Fin n}
  {x y z u : State (Block.Threads n)} {part : WriteSet}

theorem stored.agree {c : ℕ} {v : UInt64} (h : stored M c i v) (h' : stored N c i v)
    {l : Loc} (w : slot c i l) : M l = N l := by
  obtain ⟨j,hj,rfl⟩ := w
  exact (h.2 j hj).trans (h'.2 j hj).symm

theorem Resident.unchanged {c : ℕ} (m : Resident tab f c a M) (m' : Resident tab f c b N)
    (l : Loc) (hr : footprint c part l) (hw : ¬ part l) : M l = N l := by
  obtain ⟨i,hl,hh,h⟩ := hr.resolve_right hw
  by_cases hi : i < 1536
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
    exact (m.powers j (by omega)).agree (m'.powers j (by omega)) h
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    exact (m.shoup j (by omega)).agree (m'.shoup j (by omega)) h

def Across (P : Machine (Block.Threads n)) (c : Fin n) :=
  Block.Spec P (blockOf c) 2 (footprint c (bank c)) (bank c)

theorem Across.thenStep (first : Across P c x y) (second : Across P c y z)
    (m₀ : Resident tab f c a x.mem) (m₁ : Resident tab f c b y.mem) :
    Across P c x z := Block.Spec.overwrite first second (m₀.unchanged m₁)

theorem consecutive (d : Geometry P) (hi : Ownership.Local i) (hj : Ownership.Local j)
    (hk : Ownership.Local k) (first : Step P c i x y) (end₁ : Ready P c y .warp)
    (second : Step P c j (advance y) z) (end₂ : Ready P c z .warp)
    (third : Step P c k (advance z) u) (end₃ : Ready P c u .cta)
    (m₀ : Resident tab f c a x.mem) (m₁ : Resident tab f c b y.mem)
    (m₂ : Resident tab f c v z.mem) :
    Across P c x (advance u) := by
  apply reunite d end₃
  intro w
  have left := first.localSync d hi end₁ w
  have middle := second.localSync d hj end₂ w
  have right := third.warp d hk end₃ (by decide) w
  exact left.overwrite (middle.overwrite right (m₁.unchanged m₂)) (m₀.unchanged m₁)

/-- The complete tile at a block barrier, with a separate register file
per thread. The polynomial itself is represented only by shared bytes. -/
def Staged (t : Table p) (f : Bool) (c : Fin n) (a : ℕ → ZMod p)
    (pc : ℕ) (r : Regs n) (y : State (Block.Threads n)) :=
  Resident t f c a y.mem ∧ At c y pc r

theorem Staged.resume {pc : ℕ} {r : Regs n} (h : Staged tab f c a pc r x) :
    Staged tab f c a (pc+1) r (advance x) := ⟨h.1,h.2.resume⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
