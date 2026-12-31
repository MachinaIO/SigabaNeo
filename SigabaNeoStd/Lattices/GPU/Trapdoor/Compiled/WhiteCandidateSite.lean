import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteCandidate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteDefs

/-!
# The candidate block of `white_kernel`

The certificate compares all twenty-three decoded instructions at PCs 31 to
53 with the shared program. The block starts after the load of the tape
word into register 32 and stops at the first conversion of the distance.
The kernel is compiled for base 2, where `S/2 = 2^21`, so the registers
hold the bucket, the candidate and the comparison prefix that
`Double.PTX.read (Source.white 2)` takes from the same word.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Candidate
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Geometric (Source whiteHalf)

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-- PCs 31 to 53 of `white_kernel`, ending at the conversion at 54. -/
def white : Site := ⟨31,32,23⟩

theorem white_code : Code white white_kernel.body := rfl

/-- The constant that the kernel writes to the zero register before the loop. -/
theorem white_constant : white_kernel.body[21]? = some (none,.alu .mov 23 [.imm 0]) := rfl

/-- The load that precedes the block writes the tape word to register 32. -/
theorem white_load :
    white_kernel.body[30]? = some (none,.ld .weak (.sp .global) 8 [32] (.disp 31 64 0)) := rfl

/-- The tape word, the zero register, the three fields, the distance and
the final PC. -/
theorem white_registers :
    white.word = 32 ∧ white.zero = 23 ∧ white.bucket = 38 ∧ white.value = 39 ∧
    white.lead = 40 ∧ white.abs = 50 ∧ white.stop = 54 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The block only writes registers 33 to 51. -/
theorem white_kept (r : ℕ) : white.Kept r ↔ r < 33 ∨ 51 < r := Iff.rfl

theorem white_zero : white.Kept white.zero := .inl (by decide)

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem} {s : Thread}
  {w v : ℕ}

/-- PCs 31 to 53 of `white_kernel` on an arbitrary tape word in register 32.
At PC 54 register 38 holds the bucket, register 39 the signed value,
register 40 the prefix and register 50 the distance. Register 23 holds zero
in the kernel, so a word without a bucket gives the sentinel `{0,16,0}`. -/
theorem white_run (hc : (P.env t).code = white_kernel.body)
    (safe : s.fault = false) (line : s.pc = 31)
    (word : s.regs 32 = some w) (hw : w < 2^64) (zero : s.regs 23 = some v) :
    ∃ z, Prefix P t R M N white_kernel.body s 54 z ∧
      z.regs 38 = some (bucketOf w) ∧
      z.regs 39 = some (Lachesis.ofInt 64 (valueOf w)) ∧
      z.regs 40 = some (prefixOf v w) ∧
      z.regs 50 = some (valueOf w).natAbs ∧
      ∀ r, (r < 33 ∨ 51 < r) → z.regs r = s.regs r :=
  run white_code hc safe line word hw zero white_zero

/-! ## The tape of the compiled base -/

/-- `S/2` of the compiled base. -/
theorem white_half : whiteHalf 2 = 2^21 := by
  have e : Nat.clog 2 (min 2 2013265921) = 1 := by
    rw [show min 2 2013265921 = 2 from rfl]
    exact Nat.clog_pow 2 1 (by decide)
  unfold whiteHalf Geometric.gLog
  rw [e]
  rfl

variable {k : ℕ} [NeZero (whiteHalf k)] (r extra a b d : Word64)

/-- The registers are the bucket, the candidate and the 26-bit prefix of
the proposal fields decoded from the tape words. The compiled base 2
satisfies the hypothesis by `white_half`. -/
theorem white_decoded (half : whiteHalf k = 2^21) (v : ℕ) :
    let x := decode (whiteHalf k) (r,extra,a,b,d)
    bucketOf r.val = (bucket x.1).elim 16 (·.val) ∧
    valueOf r.val = (bucket x.1).elim 0 (fun i => candidate 0 (whiteHalf k) i x.2.1 x.2.2.1) ∧
    prefixOf v r.val = (bucket x.1).elim v (fun _ => (highBits x.2.2.2).val) :=
  decoded r extra a b d half v

/-- The sentinel bucket is a rejection without a tie. -/
theorem white_sentinel (far : bucketOf r.val = 16) :
    Double.PTX.read (Source.white k) (r,extra,a,b,d) = (none,false) :=
  read_sentinel r extra a b d _ far

/-- Every integer accepted from the tape is the value in register 39. -/
theorem white_value (half : whiteHalf k = 2^21) {z : ℤ}
    (hit : (Double.PTX.read (Source.white k) (r,extra,a,b,d)).1 = some z) :
    z = valueOf r.val ∧ bucketOf r.val < 16 :=
  read_value r extra a b d _ half hit

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Candidate
