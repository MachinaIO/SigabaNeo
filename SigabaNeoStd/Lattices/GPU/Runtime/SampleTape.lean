import SigabaNeoStd.Lattices.GPU.Runtime.Transfers

namespace SigabaNeo.Lattices.GPU.Runtime.Sample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3100000

/-! The tape is a single read-only ABI buffer split into fixed-size
segments. The boundary checks are relative to the segment of a job. -/
open DoubleWord Regs
local notation "B" => (2^64 : ℕ)
variable {a : ℕ} {p : Invocation a} {P : Machine p.Id} {L : PtxHeapLayout a 1}
  {C : List PInstr} {t : p.Id} {i j k : ℕ} {R : Loc → Prop} {M : Mem}

def tape (work words : ℕ) (x : ℕ → ℕ) : Buffer := ⟨8,work*words,x⟩

def coin (x : ℕ → ℕ) (words i j : ℕ) := x (i*words+j)%B

theorem coin_lt (x : ℕ → ℕ) (words i j : ℕ) : coin x words i j < B := Nat.mod_lt _ (by decide)

theorem read (d : Device p P L C) (t : p.Id) (r : Accesses P.init M R) (w : p.tape.width = 8)
    (b : i < p.tape.count) :
    Load (P.env t) R M (.sp .global) 8 (IntOp.ptr L.coinsAddr i 3) (p.tape.get i) := by
  have u := r.get ((d.io t).tape _ w b)
  have lim := (d.io t).ok.coins_bounds.2.1
  rw [Buffer.size_encode,Buffer.size,w] at lim
  rw [Regs.ptr_eq,show (2:ℕ)^3=8 by rfl,Nat.mul_comm i,Nat.mod_eq_of_lt (by omega)]
  exact u

def atWord (param i words j : ℕ) := plus param (scaled (plus j (low i words)) 3)

theorem readCoin (d : Device p P L C) (t : p.Id) (r : Accesses P.init M R)
    {words : ℕ} {x : ℕ → ℕ} (e : p.tape = tape p.work words x)
    (hi : i < p.work) (hj : j < words) :
    Load (P.env t) R M (.sp .global) 8 (offset (atWord L.coinsAddr i words j) 0)
      (coin x words i j) := by
  have eq : offset (atWord L.coinsAddr i words j) 0 = IntOp.ptr L.coinsAddr (i*words+j) 3 := by
    rw [atWord,shifted,Coord.plus_low,Regs.ptr_eq,Regs.ptr_eq,← Nat.add_mod_mod,Nat.mod_mul_mod,Nat.add_mod_mod]
  have u := read d t r (by rw [e];rfl) (i:=i*words+j) (by rw [e];exact Coord.pack hi hj)
  rw [e] at u
  exact move u eq

end SigabaNeo.Lattices.GPU.Runtime.Sample
