import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MacRun

/-! # Complete products including the last carry word -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

set_option exponentiation.threshold 512

variable {p : Shape} {d : Data p} {s : Thread}

variable {ρ σ : File} {T : Type} {P : Machine T} {t : T} {R : WriteSet}
  {M N : Mem} {permit : Reg → Bool} {k : ℕ} {C : List PInstr}

open PtxSym.Block.Straight (find)


def result (n i : ℕ) : Tag :=
  if i < n then .out i 0 else
  if i+1 < 2*n then .out (n-1) (i-(n-1)) else .old n (n-1)

theorem result_eq (d : Data p) (hx : d.x < 2^(32*p.n)) {i : ℕ} (hi : i < 2*p.n) :
    value d (result p.n i) = Fixed.word (d.x*d.y) i := by
  have hn : 0 < p.n := by omega
  unfold result
  split
  · exact acc_zero_mod ..
  split
  · have e := acc_last_mod d.y (i-(p.n-1)) hx hn
    rw [show p.n-1+(i-(p.n-1)) = i by omega] at e
    exact e
  · change Fixed.word (z d.x d.y p.n) (p.n-1) = _
    have e := word_z_succ d.x d.y (p.n-1) (p.n-1)
    rw [Nat.sub_add_cancel hn,partial_last _ hx,show p.n-1+p.n = i by omega] at e
    exact e

def output (n : ℕ) (r : ℕ → Reg) : File :=
  (List.range (2*n)).map fun i => (r i,result n i)

theorem Reads.output {r : ℕ → Reg} (h : Reads d s (Mac.output p.n r))
    (hx : d.x < 2^(32*p.n)) (i : ℕ) (hi : i < 2*p.n) :
    s.regs (r i) = some (Fixed.word (d.x*d.y) i) := by
  rw [← result_eq d hx hi]
  exact h _ _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac
