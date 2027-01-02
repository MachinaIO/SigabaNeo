import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Run

/-! # Batches shared by the key and sample schedules -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


variable {κ : Type} {u : Buffers} {B C : Bank}

def reindex (f : Shared → κ) (j : Launch Shared) : Launch κ :=
  ⟨f j.op,j.grid,j.block,j.args,j.dyn⟩

theorem Runs.reindex {js : List (Launch Shared)} {im : κ → Artifact}
    (f : Shared → κ) (id : ∀ op, im (f op) = op.artifact)
    (h : Runs u Shared.artifact js B C) :
    Runs u im (js.map (reindex f)) B C := by
  induction h with
  | nil => exact .nil _
  | @cons j js B C D first _ ih =>
    obtain ⟨a,r,eq⟩ := first
    refine Runs.cons ⟨a,?_,eq⟩ ih
    change Resident (im (f j.op)) (j.native (u.heap B)) 1 a
    rw [id]
    exact r

theorem readyShared {j : Launch Shared} (fit : j.Fits Shared.sizes) (h : u.Valid) (B : Bank) :
    Ready Shared.artifact Shared.decoded j (u.heap B) :=
  ⟨j.op.decode,Nat.mul_pos (Nat.mul_pos fit.grid.1.1 fit.grid.2.1.1) fit.grid.2.2.1,
    Nat.mul_pos (Nat.mul_pos fit.block.1.1 fit.block.2.1.1) fit.block.2.2.1.1,
    fit.admits j.op.abi j.op.ordinary (h.placed B),j.op.supported _⟩

/-- The reference uses the same order of disjoint chunks as the host.
Every chunk reads the bank left by its predecessor. -/
def splitRows (n : ℕ) (f : ℕ → ℕ → Bank → Bank) (B : Bank) :=
  (List.range ((n+65534)/65535)).foldl
    (fun b i => f (i*65535) (min 65535 (n-i*65535)) b) B

theorem runChunks {n : ℕ} {f : ℕ → ℕ → Bank → Bank} {g : ℕ → ℕ → Launch Shared}
    (fit : Launch.All Shared.sizes (Launch.chunks n g))
    (ok : ∀ i j, i+j ≤ n → 0 < j → j ≤ 65535 → (g i j).Fits Shared.sizes →
      ∀ b, Step u Shared.artifact (g i j) b (f i j b)) :
    Runs u Shared.artifact (Launch.chunks n g) B (splitRows n f B) := by
  have go (xs : List ℕ) (sub : ∀ i ∈ xs, i < (n+65534)/65535) (b : Bank) :
      Runs u Shared.artifact
        (xs.map fun i => g (i*65535) (min 65535 (n-i*65535)))
        b (xs.foldl (fun a i => f (i*65535) (min 65535 (n-i*65535)) a) b) := by
    induction xs generalizing b with
    | nil => exact .nil _
    | cons i xs ih =>
      have hi := sub i List.mem_cons_self
      have bound := Launch.chunk_bounds hi
      refine .cons (ok _ _ bound.2 bound.1 (min_le_left _ _) ?_ b)
        (ih (fun j hj => sub j (List.mem_cons_of_mem _ hj)) _)
      exact fit _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  exact go _ (fun _ hi => List.mem_range.mp hi) B

theorem splitRows_preserves {n : ℕ} {f : ℕ → ℕ → Bank → Bank} {P : Bank → Prop}
    (h : P B) (step : ∀ i j, i+j ≤ n → 0 < j → j ≤ 65535 → ∀ b, P b → P (f i j b)) :
    P (splitRows n f B) := by
  suffices ∀ (xs : List ℕ), (∀ i ∈ xs, i < (n+65534)/65535) →
      ∀ b, P b → P (xs.foldl (fun a i => f (i*65535) (min 65535 (n-i*65535)) a) b) from
    this _ (fun _ hi => List.mem_range.mp hi) B h
  intro xs
  induction xs with
  | nil => exact fun _ _ h => h
  | cons i xs ih =>
    intro sub b hb
    have bound := Launch.chunk_bounds (sub i List.mem_cons_self)
    exact ih (fun j hj => sub j (List.mem_cons_of_mem _ hj)) _
      (step _ _ bound.2 bound.1 (min_le_left _ _) b hb)

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
