import SigabaNeoStd.Lattices.GPU.Trapdoor.Fixed
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.DrawArea
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Partials
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SignedArrays

/-! # Word views of the vector, reduction tiles and comparison buffer -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

variable {s : Shape} {u : Buffers} {B : Bank} {i j n z : ℕ} {t : Modulus}

/-- Reinterpret the high half as signed before combining the two loads. -/
def pair (B : Bank) (b : ℕ) : ℤ :=
  (Bank.word B 3 b 8 : ℤ)+2^64*Lachesis.toInt 64 (Bank.word B 3 (b+8) 8)

def vectorData (s : Shape) (B : Bank) (i : ℕ) := pair B (s.v+16*i)

def natural (B : Bank) (b n : ℕ) := pack 32 ((List.range n).map (Bank.array B 3 b 4))

theorem natural_lt (B : Bank) (b n : ℕ) : natural B b n < 2^(32*n) := by
  unfold natural
  simpa only [List.length_map,List.length_range] using
    pack_lt 32 ((List.range n).map (Bank.array B 3 b 4))

theorem read_natural {M : Mem} (h : u.Initial B M) (b n : ℕ) :
    ArrayAt M 3 b 4 n (Fixed.word (natural B b n)) := by
  intro j hj
  have lt : Bank.array B 3 b 4 j < 2^32 := Bank.word_lt ..
  simp only [Fixed.word,natural,pack_get,List.getD,List.getElem?_map,
    List.getElem?_range hj,Option.map_some,Option.getD_some,Nat.mod_eq_of_lt lt]
  exact h.word (k:=3) (by decide) _ _

theorem read_pair {M : Mem} (h : u.Initial B M) (b : ℕ) :
    Digits.signedPair M 3 b (pair B b) := by
  have lo : Bank.word B 3 b 8 < 2^64 := Bank.word_lt ..
  have hi : Bank.word B 3 (b+8) 8 < 2^64 := Bank.word_lt ..
  have fst : ofInt 64 (pair B b) = Bank.word B 3 b 8 := by unfold ofInt pair; omega
  have snd : ofInt 64 (pair B b/2^64) = Bank.word B 3 (b+8) 8 := by
    unfold ofInt pair Lachesis.toInt
    split <;> omega
  rw [Digits.signedPair,fst,snd]
  exact ⟨h.word (k:=3) (by decide) _ _,h.word (k:=3) (by decide) _ _⟩

theorem read_vector {M : Mem} (h : u.Initial B M) :
    Digits.image s M (vectorData s B) := fun _ _ => read_pair h _

theorem partials (h : Setup s .sample u) :
    Compiled.Sum.Buffer s (u.base 3+s.drawBytes) (u.heap B) := by
  refine h.region (by decide) (Nat.add_assoc ..) ?_ (by decide) ?_
  · unfold Compiled.Sum.origin
    have := draw_align s
    omega
  · change Compiled.Sum.origin s+8*(2*(Shape.planes*s.tiles)) ≤ s.drawBytes+s.workBytes
    unfold Compiled.Sum.origin Shape.workBytes Shape.comparison Shape.partialSum
    omega

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample
