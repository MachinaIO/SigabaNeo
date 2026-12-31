import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhite
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WorkLayout

/-!
# The instructions of the white kernel that depend on the profile

The width changes the bound of the warp guard and the address of the
status word. The radix enters through its shift `s`, where a bucket has
`2^(21+s)` points. For `s = 0` the offset is a field of the first tape
word. Otherwise a round has two rows of 32 words and the offset is read
from the second row. `listing` is the body of the kernel at radix 2 with
those instructions replaced. It describes every shift except 11.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

open WorkLayout

/-- Tape words of one round of a warp. -/
def pace (s : ℕ) : ℕ := if s = 0 then 32 else 64

/-- First word of the 24 tie triples in the row of a warp. -/
def reserve (s : ℕ) : ℕ := 24*pace s

/-- Tape words of a warp. -/
def row (s : ℕ) : ℕ := reserve s + 72

/-- Left shift that turns a round into its first tape word. -/
def turn (s : ℕ) : ℕ := if s = 0 then 5 else 6

/-- A radix has one row of 32 proposal words per round, or two. -/
theorem shape_cases (s : ℕ) :
    (s = 0 ∧ pace s = 32 ∧ reserve s = 768 ∧ row s = 840 ∧ turn s = 5) ∨
    (s ≠ 0 ∧ pace s = 64 ∧ reserve s = 1536 ∧ row s = 1608 ∧ turn s = 6) := by
  unfold row reserve pace turn
  by_cases h : s = 0
  · exact .inl ⟨h,by rw [ite_eq_left h],by rw [ite_eq_left h],by rw [ite_eq_left h],
      by rw [ite_eq_left h]⟩
  · exact .inr ⟨h,by rw [ite_eq_right h],by rw [ite_eq_right h],by rw [ite_eq_right h],
      by rw [ite_eq_right h]⟩

/-- Mask of the offset inside a bucket. -/
def mask (s : ℕ) : ℕ := 2^(21+s)-1

/-- Length of the bucket field in the bit-field insertion. -/
def span (s : ℕ) : ℕ := if s < 12 then 32 else 43-s

/-- The binary64 word of `2^-(22+s)`. -/
def scaleWord (s : ℕ) : ℕ := (1023-(22+s))*2^52

/-- Instructions 40 to 43, which form the magnitude of a candidate. -/
def offsetBlock (s : ℕ) : List PInstr :=
  if s = 0 then
    [(none,.alu (.shr 64 false) 41 [.reg 32,.imm 17]),
     (none,.alu (.and 64) 42 [.reg 41,.imm 2097151]),
     (none,.alu (.cvt 64 32 false) 43 [.reg 36]),
     (none,.alu (.bfi 64) 44 [.reg 43,.reg 42,.imm 21,.imm 32])]
  else if s < 11 then
    [(none,.ld .weak (.sp .global) 8 [41] (.disp 31 64 256)),
     (none,.alu (.and 64) 42 [.reg 41,.imm (mask s)]),
     (none,.alu (.cvt 64 32 false) 43 [.reg 36]),
     (none,.alu (.bfi 64) 44 [.reg 43,.reg 42,.imm (21+s),.imm (span s)])]
  else
    [(none,.alu (.cvt 64 32 false) 41 [.reg 36]),
     (none,.ld .weak (.sp .global) 8 [42] (.disp 31 64 256)),
     (none,.alu (.and 64) 43 [.reg 42,.imm (mask s)]),
     (none,.alu (.bfi 64) 44 [.reg 41,.reg 43,.imm (21+s),.imm (span s)])]

/-- The same four instructions as a list of known length. -/
def offsetCode (s : ℕ) : List PInstr :=
  [(offsetBlock s).getD 0 (none,.exit),(offsetBlock s).getD 1 (none,.exit),
   (offsetBlock s).getD 2 (none,.exit),(offsetBlock s).getD 3 (none,.exit)]

/-- Replace the immediate of a binary instruction. -/
def retarget (k : ℕ) : PInstr → PInstr
  | (g,.alu o d [a,_]) => (g,.alu o d [a,.imm k])
  | i => i

/-- The body of `white_kernel` with the instructions that depend on the
profile replaced: the bound of the warp guard, the length of a row, the
first tie triple, the shift of a round, the offset block, the scale of
the distance, the width passed to the exact comparison and the address
of the status. -/
def skeleton (guard len first turn : ℕ) (offset : List PInstr) (scale width status : ℕ) :
    List PInstr :=
  let C := white_kernel.body
  C.take 11 ++ (retarget guard (C.getD 11 (none,.exit)) :: (C.drop 12).take 1) ++
  (retarget len (C.getD 13 (none,.exit)) :: (C.drop 14).take 6) ++
  (retarget first (C.getD 20 (none,.exit)) :: (C.drop 21).take 4) ++
  (retarget turn (C.getD 25 (none,.exit)) :: (C.drop 26).take 14) ++
  offset ++ (C.drop 44).take 11 ++
  (retarget scale (C.getD 55 (none,.exit)) :: (C.drop 56).take 1) ++
  (retarget scale (C.getD 57 (none,.exit)) :: (C.drop 58).take 125) ++
  ((none,.unpack 8 [213,214,215,216,217,218,219,220] (.imm width)) ::
    (C.drop 184).take 2070) ++
  (retarget status (C.getD 2254 (none,.exit)) :: C.drop 2255)

def listing (s w : ℕ) : List PInstr :=
  skeleton ((136+w)*1024-1) (row s) (reserve s) (turn s) (offsetCode s)
    (scaleWord s) (2^(22+s)) (4*drawStatus w)

theorem length_eq (s w : ℕ) : (listing s w).length = 2258 := rfl

/-- The decoded kernel with the instructions of `listing`. -/
def model (s w : ℕ) : KDecoded := { white_kernel with body := listing s w }

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
