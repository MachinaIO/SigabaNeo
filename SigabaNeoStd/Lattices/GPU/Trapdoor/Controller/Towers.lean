import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.PublicKey

/-! # Executing the ordered basis without a bound on the number of launches -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


/-- The induction includes the index in the original basis, even when
earlier launches have changed the bank and the loop is in a suffix. -/
theorem Runs.towers {κ : Type} {s : Shape} {u : Buffers} {im : κ → Artifact}
    {sz : κ → List ℕ} {B : Bank} {P : ℕ → Bank → Prop}
    {calls : Modulus → ℕ → List (Launch κ)} {update : Modulus → ℕ → Bank → Bank}
    (initial : P 0 B)
    (fit : Launch.All sz (s.basis.zipIdx.flatMap fun (t,i) => calls t i))
    (step : ∀ t i, Tower s t i → Launch.All sz (calls t i) →
      ∀ b, P i b → Runs u im (calls t i) b (update t i b) ∧ P (i+1) (update t i b)) :
    Runs u im (s.basis.zipIdx.flatMap fun (t,i) => calls t i) B
      (s.basis.zipIdx.foldl (fun b e => update e.1 e.2 b) B) := by
  have go (xs : List Modulus) (k : ℕ) (b : Bank)
      (sub : ∀ t ∈ xs, t ∈ s.basis) (le : k+xs.length ≤ s.count) (p : P k b)
      (ok : Launch.All sz ((xs.zipIdx k).flatMap fun (t,i) => calls t i)) :
      Runs u im ((xs.zipIdx k).flatMap fun (t,i) => calls t i) b
        ((xs.zipIdx k).foldl (fun a e => update e.1 e.2 a) b) := by
    induction xs generalizing k b with
    | nil => exact .nil _
    | cons t xs ih =>
      simp only [List.zipIdx_cons,List.flatMap_cons,Launch.all_append] at ok
      rw [List.length_cons] at le
      obtain ⟨first,next⟩ := step t k ⟨sub _ List.mem_cons_self,by omega⟩ ok.1 b p
      simp only [List.zipIdx_cons,List.flatMap_cons,List.foldl_cons]
      exact first.append (ih (k+1) _ (fun x hx => sub x (List.mem_cons_of_mem _ hx))
        (by omega) next ok.2)
  exact go s.basis 0 B (fun _ a => a) (Nat.zero_add _).le initial fit

namespace Key
open Area

variable {s : Shape} {u : Buffers} {t : Modulus} {i : ℕ} {B : Bank} {τ : WordTape}

def prepareOne (s : Shape) (u : Buffers) (τ : WordTape) (t : Modulus) (i : ℕ) (B : Bank) :=
  let A := root s u t (2+i) B
  let C := uniform s u τ t i A
  let D := (rowNTT s t i).apply u C
  let E := (tempNTT s t i).apply u D
  let F := (product s t i).execute u 0 s.width E
  subtract s u t i F

theorem prepareOne_run (h : Setup s .key u) (g : Tower s t i)
    (fit : Launch.All KeyOp.sizes (Launch.prepareTower s (u.addresses .key) t i))
    (B : Bank) (p : Prior s τ i B) :
    Runs u KeyOp.artifact (Launch.prepareTower s (u.addresses .key) t i) B
      (prepareOne s u τ t i B) ∧ Prior s τ (i+1) (prepareOne s u τ t i B) := by
  let A := root s u t (2+i) B
  let C := uniform s u τ t i A
  let D := (rowNTT s t i).apply u C
  let E := (tempNTT s t i).apply u D
  have hi : 2+i < s.count+2 := by have := g.index; omega
  have prior := p.root h hi t
  have carried := next h g prior
  refine ⟨?_,((((carried.row h g).temp h g).dot h g).sub h g)⟩
  simp only [Launch.prepareTower,Launch.all_append,Launch.all_cons,Launch.all_nil,and_true] at fit
  have first := root_run h (g.valid h.shape) hi fit.1.1.1.1 B
  have second := uniform_run h g prior fit.1.1.1.2
  have r := (row_valid h g).keyRuns C
  have z := (temp_valid h g).keyRuns D
  have mul := public_run h.shape (product_valid h g) E KeyOp.common KeyOp.artifact
    (fun _ => rfl)
  have endAt : (Subtract.descriptor s (ptr u (tail s i)) i t).Fits KeyOp.sizes := by
    rw [tailPtr]
    exact fit.2.2
  have last := subtract_run h g endAt E
  rw [rowNTT,public_calls,rowPtr] at r
  rw [tempNTT,public_calls,tempPtr] at z
  rw [rowPtr,tailPtr,tempPtr] at mul
  rw [tailPtr] at last
  exact ((((Runs.cons first (.one second)).append r).append z).append (.cons mul (.one last)))

def prepareAll (s : Shape) (u : Buffers) (τ : WordTape) (B : Bank) :=
  let C := root s u s.lower 0 B
  let D := root s u s.upper 1 C
  s.basis.zipIdx.foldl (fun b e => prepareOne s u τ e.1 e.2 b) D

def beforeGram (s : Shape) (a : Addresses) :=
  [Launch.root s a s.lower 0,Launch.root s a s.upper 1] ++
  s.basis.zipIdx.flatMap (fun (r,i) => Launch.prepareTower s a r i)

theorem prepareAll_run (h : Setup s .key u) (p : coins s τ B)
    (fit : Launch.All KeyOp.sizes (beforeGram s (u.addresses .key))) :
    Runs u KeyOp.artifact (beforeGram s (u.addresses .key)) B (prepareAll s u τ B) := by
  let C := root s u s.lower 0 B
  let D := root s u s.upper 1 C
  have one : 1 < s.count+2 := by omega
  have zero : 0 < s.count+2 := by omega
  have start : Prior s τ 0 B := ⟨p,fun ne => (ne rfl).elim⟩
  have first : Prior s τ 0 D := (start.root h zero s.lower).root h one s.upper
  rw [beforeGram,Launch.all_append,Launch.all_cons,Launch.all_cons] at fit
  have lower := root_run h h.shape.scratch.1 zero fit.1.1 B
  have upper := root_run h h.shape.scratch.2 one fit.1.2.1 C
  refine (Runs.cons lower (.one upper)).append ?_
  exact Runs.towers (P:=Prior s τ) (calls:=Launch.prepareTower s (u.addresses .key))
    (update:=prepareOne s u τ) first fit.2 (fun _ _ g => prepareOne_run h g)

end Key

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
