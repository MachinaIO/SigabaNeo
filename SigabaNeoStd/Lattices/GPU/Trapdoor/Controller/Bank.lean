import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Span
import SigabaNeoStd.Lattices.GPU.Trapdoor.Uniform

/-! # Little-endian word access between launches -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


/-- All device words are read from byte arrays. The eight bytes of a coin
are ordered in the same way as the by-value parameters. -/
abbrev Bank := ℕ → ℕ → Fin 256

namespace Bank

def memory (B : Bank) : Mem
  | .heap k j => .num (B k j).val
  | _ => .leftover

def word (B : Bank) (k b w : ℕ) :=
  pack 8 ((List.range w).map fun i => (B k (b+i)).val)

def array (B : Bank) (k b w i : ℕ) := word B k (b+w*i) w

variable {B : Bank} {k b w v n : ℕ} {M : Mem}

theorem word_lt (B : Bank) (k b w : ℕ) : word B k b w < 2^(8*w) := by
  unfold word
  simpa only [List.length_map,List.length_range] using
    pack_lt 8 ((List.range w).map fun i => (B k (b+i)).val)

def tape (B : Bank) (start : ℕ := 0) : WordTape :=
  fun i => ⟨array B 4 start 8 i,word_lt ..⟩

theorem read (B : Bank) (k b w : ℕ) :
    Word.At (memory B) k b w (word B k b w) := by
  refine ⟨word_lt .., fun j hj => ?_⟩
  simp only [memory,bits,word,pack_get,List.getD,List.getElem?_map,
    List.getElem?_range hj,Option.map_some,Option.getD_some,
    Nat.mod_eq_of_lt (show (B k (b+j)).val < 2^8 from (B k (b+j)).isLt)]

theorem readArray (B : Bank) (k b w n : ℕ) :
    ArrayAt (memory B) k b w n (array B k b w) := fun _ _ => read ..

theorem readTape (B : Bank) (b n : ℕ) :
    ArrayAt (memory B) 4 b 8 n (fun i => (tape B b i).val) := readArray B 4 b 8 n

theorem ext_bits {x y : ℕ} (hx : x < 2^(8*w)) (hy : y < 2^(8*w))
    (h : ∀ i < w, bits x (8*i) 8 = bits y (8*i) 8) : x = y := by
  induction w generalizing x y with
  | zero => simp at hx hy; omega
  | succ w ih =>
    have lo := h 0 (by omega)
    simp only [bits,Nat.mul_zero,pow_zero,Nat.div_one] at lo
    rw [Nat.mul_succ,pow_add] at hx hy
    have hi : x / 2^8 = y / 2^8 := by
      refine ih ((Nat.div_lt_iff_lt_mul (by decide)).mpr hx)
        ((Nat.div_lt_iff_lt_mul (by decide)).mpr hy) ?_
      intro i hi
      simpa only [bits,Nat.div_div_eq_div_mul,← pow_add,Nat.mul_succ,Nat.add_comm 8] using
        h (i+1) (by omega)
    omega

theorem unique {u : ℕ} (h : Word.At M k b w v) (g : Word.At M k b w u) : v = u :=
  ext_bits h.1 g.1 fun i hi => Val.num.inj ((h.2 i hi).symm.trans (g.2 i hi))

theorem get (h : Word.At (memory B) k b w v) : word B k b w = v := unique (read ..) h

theorem getArray {f : ℕ → ℕ} (h : ArrayAt (memory B) k b w n f) (i : ℕ) (hi : i < n) :
    array B k b w i = f i := get (h i hi)

def byte : Val → Fin 256
  | .num v => ⟨v%256,Nat.mod_lt _ (by decide)⟩
  | _ => 0

theorem byte_num (x : Fin 256) : byte (.num x.val) = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

end Bank

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
