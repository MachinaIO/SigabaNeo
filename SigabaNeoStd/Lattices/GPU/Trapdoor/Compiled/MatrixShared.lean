import SigabaNeoStd.GPU.PTX.Block.Shared
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixBarrier
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixHeaderLaunch

/-!
# The shared partial sums of raw_matrix_mul_kernel

Each block of the matrix product owns a shared array of 2048 bytes at address 1024
with alignment 8. It holds 256 words of eight bytes: the word of term `i` and lane
`lane` is at address `cellAt i lane`. Before the barrier the thread of that term and
lane stores its partial sum there. After the barrier the lanes of term 0 load the
words of the terms 1, 2 and 3 of their lane.

This file names the bytes of one word and of the whole array, shows how they are
partitioned among the threads of a block, fills them in a memory, and derives the
`Store` and the `Load` certificates of the launch from the filled bytes.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The name of the shared array of partial sums. -/
def partialSymbol : String :=
  "_ZZN6sigaba4mp1221raw_matrix_mul_kernelENS0_10RawLimbSetES1_S1_S1_mmmmmmbbE7partial"

theorem shared_array :
    (raw_matrix_mul_kernel.vars 0).vars.filter (·.space == .shared) =
      [⟨partialSymbol,.shared,1024,2048,8,[]⟩] := by
  rfl

/-! ## The bytes of the array -/

/-- Byte `j` of the word of term `i` and lane `lane` in block `d`. -/
def partByte (d i lane j : ℕ) : Loc := sharedLoc partialSymbol d (512*i+8*lane+j)

/-- The eight bytes of the word at `cellAt i lane` in block `d`. -/
def partSlot (d i lane : ℕ) : WriteSet := fun l => ∃ j < 8, l = partByte d i lane j

/-- The 2048 bytes of the shared array of block `d`. -/
def allSlots (d : ℕ) : WriteSet := fun l => ∃ k < 2048, l = sharedLoc partialSymbol d k

variable {d d' i i' lane lane' j x : ℕ} {l : Loc} {M N N' : Mem} {R : WriteSet}

theorem partSlot.all (hi : i < 4) (hl : lane < 64) (h : partSlot d i lane l) : allSlots d l := by
  obtain ⟨j,hj,rfl⟩ := h
  exact ⟨_,by omega,rfl⟩

/-- Every byte of the array lies in the word of exactly one term and lane. -/
theorem allSlots.part (h : allSlots d l) : ∃ i < 4, ∃ lane < 64, partSlot d i lane l := by
  obtain ⟨k,hk,rfl⟩ := h
  refine ⟨k/512,by omega,k%512/8,by omega,k%8,by omega,?_⟩
  exact congrArg (sharedLoc partialSymbol d) (by omega)

theorem allSlots_iff : allSlots d l ↔ ∃ i < 4, ∃ lane < 64, partSlot d i lane l :=
  ⟨allSlots.part,fun ⟨_,hi,_,hl,h⟩ => h.all hi hl⟩

/-- Two words that share a byte are the same word of the same block. -/
theorem partSlot.unique (hl : lane < 64) (hl' : lane' < 64) (h : partSlot d i lane l)
    (h' : partSlot d' i' lane' l) : d = d' ∧ i = i' ∧ lane = lane' := by
  obtain ⟨j,hj,rfl⟩ := h
  obtain ⟨k,hk,eq⟩ := h'
  obtain ⟨_,hc,hb⟩ := Loc.byte.inj eq
  have hd : d = d' := congrArg Prod.fst (Option.some.inj hc)
  exact ⟨hd,by omega,by omega⟩

/-- The arrays of two blocks are disjoint. -/
theorem allSlots.block (h : allSlots d l) (h' : allSlots d' l) : d = d' := by
  obtain ⟨_,_,rfl⟩ := h
  obtain ⟨_,_,eq⟩ := h'
  exact congrArg Prod.fst (Option.some.inj (Loc.byte.inj eq).2.1)

/-- No shared byte is a heap byte. -/
theorem allSlots.no_heap (h : allSlots d l) {s b : ℕ} : l ≠ .heap s b := by
  obtain ⟨_,_,rfl⟩ := h
  intro a
  cases a

/-- No shared byte is a parameter byte. -/
theorem allSlots.no_param (h : allSlots d l) {n : String} {b : ℕ} : l ≠ .byte n none b := by
  obtain ⟨_,_,rfl⟩ := h
  intro a
  cases (Loc.byte.inj a).2.1

theorem partSlot.no_heap (hi : i < 4) (hl : lane < 64) (h : partSlot d i lane l) {s b : ℕ} :
    l ≠ .heap s b :=
  (h.all hi hl).no_heap

theorem partSlot.no_param (hi : i < 4) (hl : lane < 64) (h : partSlot d i lane l)
    {n : String} {b : ℕ} : l ≠ .byte n none b :=
  (h.all hi hl).no_param

/-! ## The threads of a block -/

section Threads

variable {rows cols count : ℕ}

/-- The word that a thread writes before the barrier. -/
def owned (t : Id rows cols count) : WriteSet := partSlot t.1.val (term t) (Product.lane t)

theorem owned.all {t : Id rows cols count} (h : owned t l) : allSlots t.1.val l :=
  partSlot.all (term_lt t) (Product.lane_lt t) h

/-- Every byte of the array of a block is written by a thread of that block. -/
theorem allSlots.owner {c : Fin (16*(rows*cols)*count)} (h : allSlots c.val l) :
    ∃ t : Id rows cols count, t.1 = c ∧ owned t l := by
  obtain ⟨i,hi,lane,hl,h⟩ := h.part
  refine ⟨(c,⟨64*i+lane,by omega⟩),rfl,?_⟩
  have e₁ : term (rows := rows) (cols := cols) (count := count) (c,⟨64*i+lane,by omega⟩) = i := by
    change (64*i+lane)/64 = i
    omega
  have e₂ : Product.lane (rows := rows) (cols := cols) (count := count)
      (c,⟨64*i+lane,by omega⟩) = lane := by
    change (64*i+lane)%64 = lane
    omega
  unfold owned
  rw [e₁,e₂]
  exact h

/-- A byte of a shared array has one writing thread. -/
theorem owned.unique {t t' : Id rows cols count} (h : owned t l) (h' : owned t' l) : t = t' := by
  obtain ⟨hc,hi,hl⟩ := partSlot.unique (Product.lane_lt t) (Product.lane_lt t') h h'
  have hi : t.2.val/64 = t'.2.val/64 := hi
  have hl : t.2.val%64 = t'.2.val%64 := hl
  exact Prod.ext (Fin.ext hc) (Fin.ext (by omega))

/-- The bytes of the array of block `c` are the words of its threads. -/
theorem allSlots_iff_owned {c : Fin (16*(rows*cols)*count)} :
    allSlots c.val l ↔ ∃ t : Id rows cols count, t.1 = c ∧ owned t l :=
  ⟨allSlots.owner,by rintro ⟨t,rfl,h⟩; exact h.all⟩

end Threads

/-! ## Memories that hold partial sums -/

/-- The word of term `i` and lane `lane` of block `d` holds `x`. -/
def Holds (d i lane x : ℕ) (N : Mem) : Prop :=
  ∀ j < 8, N (partByte d i lane j) = .num (bits x (8*j) 8)

/-- Memory `M` with the array of block `d` holding `value i lane` in every word. -/
def fill (d : ℕ) (value : ℕ → ℕ → ℕ) (M : Mem) : Mem
  | l@(.byte name (some (c,none)) k) =>
    if name = partialSymbol ∧ c = d ∧ k < 2048 then
      .num (bits (value (k/512) (k%512/8)) (8*(k%8)) 8)
    else M l
  | l => M l

/-- Memory `M` with the array of every block `c` holding `value c i lane`. -/
def fillAll (value : ℕ → ℕ → ℕ → ℕ) (M : Mem) : Mem
  | l@(.byte name (some (c,none)) k) =>
    if name = partialSymbol ∧ k < 2048 then
      .num (bits (value c (k/512) (k%512/8)) (8*(k%8)) 8)
    else M l
  | l => M l

variable {value : ℕ → ℕ → ℕ} {values : ℕ → ℕ → ℕ → ℕ}

theorem Holds.congr (h : Holds d i lane x N) (eq : ∀ l, partSlot d i lane l → N' l = N l) :
    Holds d i lane x N' :=
  fun j hj => (eq _ ⟨j,hj,rfl⟩).trans (h j hj)

theorem fill_holds (M : Mem) (hi : i < 4) (hl : lane < 64) :
    Holds d i lane (value i lane) (fill d value M) := by
  intro j hj
  simp [fill,partByte,sharedLoc,show 512*i+8*lane+j < 2048 by omega,
    show (512*i+8*lane+j)/512 = i by omega,show (512*i+8*lane+j)%512/8 = lane by omega,
    show (512*i+8*lane+j)%8 = j by omega]

/-- Filling the array of a block changes no other location. -/
theorem fill_other (M : Mem) (h : ¬allSlots d l) : fill d value M l = M l := by
  unfold fill
  split
  · rename_i name c k
    split
    · rename_i ok
      obtain ⟨rfl,rfl,hk⟩ := ok
      exact (h ⟨k,hk,rfl⟩).elim
    · rfl
  · rfl

theorem fill_heap (M : Mem) (s b : ℕ) : fill d value M (.heap s b) = M (.heap s b) := rfl

theorem fill_param (M : Mem) (n : String) (b : ℕ) :
    fill d value M (.byte n none b) = M (.byte n none b) := rfl

theorem fill_block (M : Mem) (ne : d' ≠ d) (h : allSlots d' l) : fill d value M l = M l :=
  fill_other M fun a => ne (h.block a)

theorem fillAll_holds (M : Mem) (hi : i < 4) (hl : lane < 64) :
    Holds d i lane (values d i lane) (fillAll values M) := by
  intro j hj
  simp [fillAll,partByte,sharedLoc,show 512*i+8*lane+j < 2048 by omega,
    show (512*i+8*lane+j)/512 = i by omega,show (512*i+8*lane+j)%512/8 = lane by omega,
    show (512*i+8*lane+j)%8 = j by omega]

/-- Filling every array changes no location outside the arrays. -/
theorem fillAll_other (M : Mem) (h : ∀ d, ¬allSlots d l) : fillAll values M l = M l := by
  unfold fillAll
  split
  · rename_i name c k
    split
    · rename_i ok
      obtain ⟨rfl,hk⟩ := ok
      exact (h c ⟨k,hk,rfl⟩).elim
    · rfl
  · rfl

theorem fillAll_heap (M : Mem) (s b : ℕ) : fillAll values M (.heap s b) = M (.heap s b) := rfl

theorem fillAll_param (M : Mem) (n : String) (b : ℕ) :
    fillAll values M (.byte n none b) = M (.byte n none b) := rfl

/-- A memory that agrees with a filled memory on a word holds the value of that word. -/
theorem Holds.of_fill (hi : i < 4) (hl : lane < 64)
    (eq : ∀ l, partSlot d i lane l → N l = fill d value M l) :
    Holds d i lane (value i lane) N :=
  (fill_holds M hi hl).congr eq

theorem Holds.of_fillAll (hi : i < 4) (hl : lane < 64)
    (eq : ∀ l, partSlot d i lane l → N l = fillAll values M l) :
    Holds d i lane (values d i lane) N :=
  (fillAll_holds M hi hl).congr eq

/-! ## The accesses of the launch -/

section Launch

variable {rows inner cols count : ℕ} {acc : Bool} {left right dst add : ℕ}
  {heap : List Alloc}

/-- The eight bytes that an access at `cellAt i lane` touches. -/
theorem cellElems (t : Id rows cols count) (hi : i < 4) (hl : lane < 64) :
    ((machine rows inner cols count acc left right dst add heap).env t).elems (.sp .shared) 8 1
        (cellAt i lane) =
      some [(List.range 8).map (partByte t.1.val i lane)] := by
  have h := shared (ℓ := launch rows inner cols count acc left right dst add heap)
    (d := raw_matrix_mul_kernel) (w := 8) (i := 512*i+8*lane) shared_array rfl t.1.val t.2.val
    (by decide) (by decide) (by decide) (by omega) (by omega)
  rw [show 1024+(512*i+8*lane) = cellAt i lane from (Nat.add_assoc _ _ _).symm] at h
  exact h

/-- The store of line 1286: a thread writes `x` to the word of term `i` and lane
`lane` in any memory that holds `x` there. The write set is that word. -/
theorem Holds.store (t : Id rows cols count) (hi : i < 4) (hl : lane < 64) (hx : x < 2^64)
    (h : Holds t.1.val i lane x N) :
    Store ((machine rows inner cols count acc left right dst add heap).env t) N (.sp .shared) 8
      (cellAt i lane) x (partSlot t.1.val i lane) := by
  refine Store.of_map (cellElems t hi hl)
    (fun _ _ eq => Nat.add_left_cancel (Loc.byte.inj eq).2.2) (fun _ => Iff.rfl) ?_
  rw [Nat.mod_eq_of_lt hx]
  exact h

/-- The store of a thread to its own word. -/
theorem Holds.publish (t : Id rows cols count) (hx : x < 2^64)
    (h : Holds t.1.val (term t) (Product.lane t) x N) :
    Store ((machine rows inner cols count acc left right dst add heap).env t) N (.sp .shared) 8
      (cellAt (term t) (Product.lane t)) x (owned t) :=
  h.store t (term_lt t) (Product.lane_lt t) hx

/-- A load of the word of term `i` and lane `lane` from any memory that holds `x`
there, by a thread that may read that word. -/
theorem Holds.load (t : Id rows cols count) (hi : i < 4) (hl : lane < 64) (hx : x < 2^64)
    (hr : ∀ l, partSlot t.1.val i lane l → R l) (h : Holds t.1.val i lane x N) :
    Load ((machine rows inner cols count acc left right dst add heap).env t) R N (.sp .shared) 8
      (cellAt i lane) x :=
  Load.of_map (cellElems t hi hl) (fun j hj => hr _ ⟨j,hj,rfl⟩) hx h

/-- The loads of lines 1294 to 1315: the word of a later term at the address the
output block computes, read through a read set that contains the whole array. -/
theorem Holds.partial (t : Id rows cols count) (hi : i < 4) (hl : lane < 64) (hx : x < 2^64)
    (hr : ∀ l, allSlots t.1.val l → R l) (h : Holds t.1.val i lane x N) :
    Load ((machine rows inner cols count acc left right dst add heap).env t) R N (.sp .shared) 8
      (1024+8*lane+512*i) x := by
  rw [show 1024+8*lane+512*i = cellAt i lane by unfold cellAt; omega]
  exact h.load t hi hl hx fun _ a => hr _ (a.all hi hl)

/-- The three loads of the output block of lane `lane t`, in the form that
`output` takes them. -/
theorem partials_load (t : Id rows cols count) {b c e : ℕ}
    (hb : b < 2^64) (hc : c < 2^64) (he : e < 2^64) (hr : ∀ l, allSlots t.1.val l → R l)
    (h₁ : Holds t.1.val 1 (Product.lane t) b N) (h₂ : Holds t.1.val 2 (Product.lane t) c N)
    (h₃ : Holds t.1.val 3 (Product.lane t) e N) :
    Load ((machine rows inner cols count acc left right dst add heap).env t) R N (.sp .shared) 8
        (1024+8*Product.lane t+512) b ∧
      Load ((machine rows inner cols count acc left right dst add heap).env t) R N (.sp .shared) 8
        (1024+8*Product.lane t+1024) c ∧
      Load ((machine rows inner cols count acc left right dst add heap).env t) R N (.sp .shared) 8
        (1024+8*Product.lane t+1536) e :=
  ⟨h₁.partial t (by decide) (Product.lane_lt t) hb hr,h₂.partial t (by decide) (Product.lane_lt t) hc hr,
    h₃.partial t (by decide) (Product.lane_lt t) he hr⟩

end Launch

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
