import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Pass
import SigabaNeoStd.GPU.PTX.Block.Reported

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open PtxSym Store

variable {u : Buffers} {C : Context} {n w : ℕ}

/-- Byte observation commutes with updates even if a driver later masks out
the location. Non-numeric heap cells have the same default as readback. -/
def observe (M : Mem) : Bank := fun k j ↦ Bank.byte (M (.heap k j))

@[simp] theorem observe_memory (b : Bank) : observe b.memory = b := by
  funext k j
  exact Bank.byte_num _

theorem save_eq (x : Ram C) (r : C.Input) (M : Mem)
    (h : Ram.read x r = observe M) :
    view u ((freeze u x).bits r) = u.save M := by
  funext k j
  rw [view_freeze,h]; rfl

namespace Ram

def put (x : Ram C) (k b w : ℕ) (v : NatWire C) : Ram C := fun i j ↦
  if i = k ∧ b ≤ j ∧ j < b+w then byte v.wire (j-b) else x i j

def paint (x : Ram C) (k b w : ℕ) (sel : ℕ → Bool) (f : Runtime.Bus C) : Ram C := fun i j ↦
  if i = k ∧ b ≤ j ∧ sel ((j-b)/w) then byte (f ((j-b)/w)).wire ((j-b)%w) else x i j

theorem put_eq {x : Ram C} {r : C.Input} {M : Mem} (h : read x r = observe M)
    (k b w : ℕ) (v : NatWire C) :
    read (put x k b w v) r = observe (Block.Word.put M k b w (v.read r)) := by
  funext i j
  by_cases p : i = k ∧ b ≤ j ∧ j < b+w
  · apply Fin.ext
    simp only [read,put,observe,Block.Word.put,ite_eq_left p,byte_eq,Bank.byte,Lachesis.bits]
    exact (Nat.mod_mod _ 256).symm
  · exact (show read (put x k b w v) r i j = read x r i j by
      simp only [read,put,ite_eq_right p]).trans
      (by rw [h]; simp only [observe,Block.Word.put,ite_eq_right p])

theorem paint_eq {x : Ram C} {r : C.Input} {M : Mem} (h : read x r = observe M)
    (k b w : ℕ) (sel : ℕ → Bool) (v : Runtime.Bus C) :
    read (paint x k b w sel v) r =
      observe (Block.Word.paint M k b w sel (fun i ↦ (v i).read r)) := by
  funext i j
  by_cases p : i = k ∧ b ≤ j ∧ sel ((j-b)/w)
  · apply Fin.ext
    simp only [read,paint,observe,Block.Word.paint,ite_eq_left p,byte_eq,Bank.byte,Lachesis.bits]
    exact (Nat.mod_mod _ 256).symm
  · exact (show read (paint x k b w sel v) r i j = read x r i j by
      simp only [read,paint,ite_eq_right p]).trans
      (by rw [h]; simp only [observe,Block.Word.paint,ite_eq_right p])

theorem memory (x : Ram C) (r : C.Input) : read x r = observe (read x r).memory :=
  (observe_memory _).symm

end Ram

structure Write (C : Context) where
  slot : ℕ
  start : ℕ
  width : ℕ
  data : NatWire C

namespace Write

def edit (r : C.Input) (e : Write C) : Block.Word.Edit :=
  ⟨e.slot,e.start,e.width,e.data.read r⟩

def fixed (e : Block.Word.Edit) : Write C := ⟨e.slot,e.start,e.width,lit e.val⟩

@[simp] theorem fixed_eq (e : Block.Word.Edit) (r : C.Input) :
    edit r (fixed e) = e := by simp only [edit,fixed,read_lit]

def patch (x : Ram C) (es : List (Write C)) : Ram C :=
  es.foldl (fun b e ↦ b.put e.slot e.start e.width e.data) x

theorem patch_eq {x : Ram C} {r : C.Input} {M : Mem} (h : Ram.read x r = observe M)
    (es : List (Write C)) :
    Ram.read (patch x es) r = observe (Block.Word.patch M (es.map (edit r))) := by
  induction es generalizing x M with
  | nil => exact h
  | cons e es ih => exact ih (Ram.put_eq h e.slot e.start e.width e.data)

def scatter (x : Ram C) (n : ℕ) (f : ℕ → List (Write C)) :=
  patch x ((List.range n).flatMap f)

theorem scatter_eq {x : Ram C} {r : C.Input} {M : Mem} (h : Ram.read x r = observe M)
    (n : ℕ) {f : ℕ → List (Write C)} {g : ℕ → List Block.Word.Edit}
    (eq : ∀ i < n, (f i).map (edit r) = g i) :
    Ram.read (scatter x n f) r = observe (Block.Word.scatter M n g) := by
  rw [scatter,patch_eq h,Block.Word.scatter,List.map_flatMap]
  congr 2
  apply List.flatMap_congr
  intro i hi
  exact eq i (List.mem_range.mp hi)

end Write

/-- One comparison and selector per item. The accumulator is bound before
it feeds both gates. -/
def larger (a b : NatWire C) : NatWire C :=
  a.share b fun x y ↦ mux (x.lt y) y x

@[simp] theorem larger_eq (a b : NatWire C) (r : C.Input) :
    (larger a b).read r = max (a.read r) (b.read r) := by
  apply read_share
  intro D s x y hx hy
  simp only [read_mux,test_lt,hx,hy,decide_eq_true_eq]
  split <;> omega

def worst (seed : NatWire C) (report : Runtime.Bus C) : ℕ → NatWire C
  | 0 => seed
  | n+1 => larger (worst seed report n) (report n)

theorem worst_eq (seed : NatWire C) (report : Runtime.Bus C) (n : ℕ) (r : C.Input) :
    (worst seed report n).read r =
      Block.Word.worst (seed.read r) n (fun i ↦ (report i).read r) := by
  unfold Block.Word.worst
  induction n with
  | zero => simp [worst]
  | succ n ih =>
    rw [worst,larger_eq,ih,Finset.range_add_one,Finset.sup_insert]
    omega

end SigabaNeo.Lattices.GPU.Trapdoor.NAND
