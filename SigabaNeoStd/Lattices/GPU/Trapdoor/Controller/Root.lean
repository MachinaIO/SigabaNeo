import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Windows
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Roots
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformValues

/-! # Roots and the state carried between public primes -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Key

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


def coins (s : Shape) (τ : WordTape) (B : Bank) :=
  ArrayAt (Bank.memory B) 4 0 8 s.keyWords (fun j => (τ j).val)

def low (s : Shape) (τ : WordTape) (B : Bank) :=
  ArrayAt (Bank.memory B) 6 (s.secret 0) 4 (s.m*s.cells)
    (fun i => Compiled.Uniform.residueOf Shape.main (Uniform.centered s τ i))

structure Prior (s : Shape) (τ : WordTape) (i : ℕ) (B : Bank) : Prop where
  tape : coins s τ B
  secret : i ≠ 0 → low s τ B

variable {s : Shape} {u : Buffers} {i j z : ℕ} {t : Modulus} {τ : WordTape} {B C : Bank}
  {a : Span} {w n : ℕ}

theorem low_size (s : Shape) : 4*(s.m*s.cells) = 4*s.n*(s.width*s.m) := by
  unfold Shape.cells; ring

theorem Prior.keep (h : Prior s τ i B)
    (tape : Keeps ⟨4,0⟩ (8*s.keyWords) B C)
    (lower : Keeps (Area.secret s .key 0) (4*s.n*(s.width*s.m)) B C) :
    Prior s τ i C := by
  refine ⟨tape.array h.tape rfl le_rfl le_rfl,fun ne => ?_⟩
  exact lower.array (h.secret ne) rfl le_rfl (by rw [low_size]; exact le_rfl)

def root (s : Shape) (u : Buffers) (t : Modulus) (i : ℕ) (B : Bank) :=
  u.save (Word.scatter (Bank.memory B) (s.n*2) (Roots.edits s i t))

theorem root_run (h : Setup s .key u) (ht : t.Valid s.n) (hi : i < s.count+2)
    (fit : (Launch.root s (u.addresses .key) t i).Fits KeyOp.sizes) (B : Bank) :
    Step u KeyOp.artifact (Launch.root s (u.addresses .key) t i) B (root s u t i B) := by
  have ready := KeyOp.ready fit (h.valid.placed B)
  have dest (dir : ℕ) (hd : dir < 2) :
      Region (u.heap B) 6 (Roots.offset s i dir) 8 (2*s.n+2)
        (u.base 6+Roots.offset s i dir) := by
    rcases (show dir=0 ∨ dir=1 by omega) with rfl|rfl
    · exact h.roots hi false
    · exact h.roots hi true
  have run := Roots.run h.shape ht (by have := h.shape.towers; omega : i < 66) (h.valid.placed B)
    ready.admitted dest
  have start : u.Initial B (Roots.prog s (u.base 6) i t (u.heap B)).init :=
    Buffers.initial (ℓ:=Roots.call s (u.base 6) i t (u.heap B)) rfl _
  exact Step.of_total ready run (start.copies.scatter (n:=s.n*2) (g:=Roots.edits s i t))

theorem root_keeps (h : Setup s .key u) (hi : i < s.count+2) (t : Modulus) (B : Bank)
    (win : Window u a w n) (free : apart (Area.roots s .key) s.row a n) :
    Keeps a n B (root s u t i B) := by
  refine Keeps.scatter win ?_
  rintro j hj l x ⟨e,he,y⟩
  have dir : j/s.n < 2 := (Nat.div_lt_iff_lt_mul h.shape.n_pos).mpr
    (hj.trans_eq (Nat.mul_comm _ _))
  obtain ⟨k,hk,v,rfl,_⟩ := Roots.writes (Nat.mod_lt j h.shape.n_pos) he
  obtain ⟨b,hb,rfl⟩ := y
  have endAt : Roots.offset s i (j/s.n)+8*(2*s.n+2) ≤ s.row := by
    have both (x : ℕ) (hx : x < 2) : x = 0 ∨ x = 1 := by omega
    rcases both _ dir with e|e <;> rw [e]
    · exact table_end hi false
    · exact table_end hi true
  have lt : Roots.offset s i (j/s.n)+8*k+b < s.row := by
    change b < 8 at hb
    omega
  exact free.exclude ⟨_,lt,by simp [Roots.edit,Area.roots,Role.keySlot]⟩ x

theorem Prior.root (p : Prior s τ i B) (h : Setup s .key u) (hj : j < s.count+2) (t : Modulus) :
    Prior s τ i (Key.root s u t j B) :=
  p.keep (root_keeps h hj t B h.keyTape (.inl (show 6 ≠ 4 by decide)))
    (root_keeps h hj t B (h.secretWindow (by decide))
      (.inr (.inl (by simpa [Area.roots,Area.secret] using secret_le s))))

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Key
