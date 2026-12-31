import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteCandidate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteListing
import SigabaNeoStd.Lattices.GPU.Trapdoor.Interval

/-!
# The candidate block of `white_kernel`

The certificate compares the decoded instructions at PCs 31 to 53 with the
shared program. The block starts after the load of the first tape word into
register 32 and stops at the first conversion of the distance. A radix with
shift `sh` has `S/2 = 2^(21+sh)`, and the registers hold the bucket, the
candidate and the comparison prefix that `Double.PTX.read (Source.white b)`
takes from the same words.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Candidate
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Geometric (Source whiteHalf)

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-- PCs 31 to 53 of `white_kernel`, ending at the conversion at 54. Register 31
holds the address of the tape word. -/
def white : Site := ⟨31,32,23,31⟩

theorem white_code : Code white 0 white_kernel.body := rfl

/-- The offset block of every shift except 11 is the shared program. -/
theorem listing_code {sh : ℕ} (w : ℕ) (plain : sh ≠ 11) : Code white sh (listing sh w) := by
  unfold Code program head middle len listing offsetCode offsetBlock
  by_cases h0 : sh = 0
  · subst h0
    rfl
  by_cases h1 : sh < 11
  · simp only [ite_eq_right h0,ite_eq_left h1,ite_eq_right plain]
    rfl
  · simp only [ite_eq_right h0,ite_eq_right h1,ite_eq_right plain]
    rfl

/-- The constant that the kernel writes to the zero register before the loop. -/
theorem white_constant : white_kernel.body[21]? = some (none,.alu .mov 23 [.imm 0]) := rfl

/-- The load that precedes the block writes the tape word to register 32. -/
theorem white_load :
    white_kernel.body[30]? = some (none,.ld .weak (.sp .global) 8 [32] (.disp 31 64 0)) := rfl

/-- For every shift except 11 the block has 23 instructions and the same
result registers. -/
theorem white_registers {sh : ℕ} (hs : sh ≠ 11) :
    white.word = 32 ∧ white.zero = 23 ∧ white.addr = 31 ∧ white.bucket = 38 ∧
    white.value = 39 ∧ white.lead = 40 ∧ white.abs sh = 50 ∧ white.stop sh = 54 := by
  have e : len sh = 4 := by rw [len,ite_eq_right hs]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by rw [Site.abs,e]; rfl,by rw [Site.stop,e]; rfl⟩

/-- The block only writes registers 33 to 51. -/
theorem white_kept {sh : ℕ} (hs : sh ≠ 11) (r : ℕ) : white.Kept sh r ↔ r < 33 ∨ 51 < r := by
  rw [Site.Kept,len,ite_eq_right hs]
  rfl

theorem white_zero (sh : ℕ) : white.Kept sh white.zero := .inl (by decide)

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem} {s : Thread}
  {w v e a sh : ℕ} {C : List PInstr}

/-- PCs 31 to 53 on arbitrary tape words, for every shift except 11. Register 32
holds the first word and register 31 its address. At PC 54 register 38 holds the
bucket, register 39 the signed value, register 40 the prefix and register 50 the
distance. Register 23 holds zero in the kernel, so a word without a bucket gives
the sentinel `{0,16,0}`. -/
theorem site_run (code : Code white sh C) (hs : sh ≤ 30) (plain : sh ≠ 11)
    (hc : (P.env t).code = C) (safe : s.fault = false) (line : s.pc = 31)
    (word : s.regs 32 = some w) (hw : w < 2^64) (zero : s.regs 23 = some v)
    (ad : sh ≠ 0 → s.regs 31 = some a)
    (ld : sh ≠ 0 → Load (P.env t) R M (.sp .global) (loadWidth sh)
      (Lachesis.ofInt 64 ((a : ℤ)+256)) (loaded sh e)) :
    ∃ z, Prefix P t R M N C s 54 z ∧
      z.regs 38 = some (bucketOf w) ∧
      z.regs 39 = some (Lachesis.ofInt 64 (valueOf sh e w)) ∧
      z.regs 40 = some (prefixOf v w) ∧
      z.regs 50 = some (valueOf sh e w).natAbs ∧
      ∀ r, (r < 33 ∨ 51 < r) → z.regs r = s.regs r := by
  obtain ⟨-,-,-,-,-,-,ab,st⟩ := white_registers plain
  obtain ⟨z,h,bk,vl,ld',ds,keep⟩ := run (R := R) (M := M) (N := N) (e := e) code hs hc safe
    line word hw zero (white_zero sh) ad (by decide) ld
  rw [st] at h
  rw [ab] at ds
  exact ⟨z,h,bk,vl,ld',ds,fun r hr => keep r ((white_kept plain r).mpr hr)⟩

/-- PCs 31 to 53 of the kernel at radix 2, where the offset is a field of the
tape word in register 32. -/
theorem white_run (hc : (P.env t).code = white_kernel.body)
    (safe : s.fault = false) (line : s.pc = 31)
    (word : s.regs 32 = some w) (hw : w < 2^64) (zero : s.regs 23 = some v) :
    ∃ z, Prefix P t R M N white_kernel.body s 54 z ∧
      z.regs 38 = some (bucketOf w) ∧
      z.regs 39 = some (Lachesis.ofInt 64 (valueOf 0 e w)) ∧
      z.regs 40 = some (prefixOf v w) ∧
      z.regs 50 = some (valueOf 0 e w).natAbs ∧
      ∀ r, (r < 33 ∨ 51 < r) → z.regs r = s.regs r :=
  site_run (a := 0) white_code (by decide) (by decide) hc safe line word hw zero
    (fun n => (n rfl).elim) (fun n => (n rfl).elim)

/-! ## The tape of the compiled base -/

/-- `S/2` at the shift of the radix. -/
theorem half_eq {b : ℕ} (hb : 2 ≤ b) : whiteHalf b = 2^(21+Decision.shift b) := by
  have pos := Nat.clog_pos (by decide : 1 < 2) (lt_min hb (by decide : 1 < 2013265921))
  unfold whiteHalf Decision.shift Geometric.gLog
  generalize Nat.clog 2 (min b 2013265921) = c at pos
  obtain ⟨n,rfl⟩ : ∃ n, c = n+1 := ⟨c-1,by omega⟩
  rw [show n+1+3 = (n+3)+1 by omega,show 21+(n+3+1-4) = (n+3)+18 by omega,pow_succ,
    Nat.mul_right_comm,Nat.mul_div_cancel _ (by decide),← pow_add]

/-- `S/2` of radix 2. -/
theorem white_half : whiteHalf 2 = 2^21 := half_eq le_rfl

variable {k sh : ℕ} [NeZero (whiteHalf k)] (r extra a b d : Word64)

/-- The registers are the bucket, the candidate and the 26-bit prefix of
the proposal fields decoded from the tape words. A radix satisfies the
hypothesis at its shift by `half_eq`. -/
theorem white_decoded (half : whiteHalf k = 2^(21+sh)) (v : ℕ) :
    let x := decode (whiteHalf k) (r,extra,a,b,d)
    bucketOf r.val = (bucket x.1).elim 16 (·.val) ∧
    valueOf sh extra.val r.val =
      (bucket x.1).elim 0 (fun i => candidate 0 (whiteHalf k) i x.2.1 x.2.2.1) ∧
    prefixOf v r.val = (bucket x.1).elim v (fun _ => (highBits x.2.2.2).val) :=
  decoded r extra a b d half v

/-- The sentinel bucket is a rejection without a tie. -/
theorem white_sentinel (far : bucketOf r.val = 16) :
    Double.PTX.read (Source.white k) (r,extra,a,b,d) = (none,false) :=
  read_sentinel r extra a b d _ far

/-- Every integer accepted from the tape is the value in register 39. -/
theorem white_value (half : whiteHalf k = 2^(21+sh)) {z : ℤ}
    (hit : (Double.PTX.read (Source.white k) (r,extra,a,b,d)).1 = some z) :
    z = valueOf sh extra.val r.val ∧ bucketOf r.val < 16 :=
  read_value r extra a b d _ half hit

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Candidate
