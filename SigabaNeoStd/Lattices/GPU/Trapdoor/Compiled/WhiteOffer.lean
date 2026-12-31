import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteCandidateSite
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteFilter
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteEntryRound

/-!
# Instructions 31 to 155 of white_kernel

The candidate block at instructions 31 to 53 and the binary64 filter at instructions 54
to 155 form one lane from the loaded tape word to the first ballot. The lane starts with
the tape word in register 32 and zero in register 23. At instruction 156 register 38
holds the bucket, register 39 the signed candidate, register 40 the 26-bit prefix and
register 50 the distance. Register 61 holds the outcome of the filter of the white
argument at that distance, register 145 the tie predicate and register 146 the lane
mask. Every listed register below 33 or above 146 keeps its value, which covers all
registers below 31, the zero register and the tape word.

The outcome is the quick test that `Double.PTX.read (Source.white k)` runs on the same
tape words, for every radix `k` with `S/2 = 2^(21+sh)`. A word without a bucket gives the
sentinel bucket 16, the prefix zero and a rejection.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Offer
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Geometric (Source whiteHalf)
open Candidate (bucketOf valueOf prefixOf)
open Sum.DecisionFirst.FP (code look_mem)
open Entry (look_skip)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-! ## The fields of the offer -/

/-- The distance of the candidate from the centre, in register 50. -/
def distance (sh e w : ℕ) : ℕ := (valueOf sh e w).natAbs

/-- The 26-bit comparison prefix in register 40. A word without a bucket gives the zero
of register 23. -/
def lead (w : ℕ) : PrefixBits := ⟨prefixOf 0 w % 2^26,Nat.mod_lt _ (by decide)⟩

theorem lead_val {w : ℕ} (hw : w < 2^64) : (lead w).val = prefixOf 0 w := by
  have lt : prefixOf 0 w < 2^26 := by
    unfold prefixOf
    cases bucket (Candidate.bitsOf w) with
    | none => exact (by decide : (0:ℕ) < 2^26)
    | some b =>
      change w/2^38 < 2^26
      omega
  exact Nat.mod_eq_of_lt lt

theorem distance_lt {sh : ℕ} (hs : sh ≤ 30) (e w : ℕ) : distance sh e w < 2^64 :=
  (Candidate.valueOf_small hs e w).trans_lt (by decide)

/-- The outcome of the filter of the white argument on the fields of the tape words. -/
noncomputable def verdict (sh e w : ℕ) : Option Bool :=
  (Filter.arg sh (distance sh e w)).data.test (bucketOf w) (lead w)

/-- The signed candidate in two's complement, in register 39. -/
def signed (sh e w : ℕ) : ℕ := Lachesis.ofInt 64 (valueOf sh e w)

theorem signed_lt (sh e w : ℕ) : signed sh e w < 2^64 := by
  unfold signed Lachesis.ofInt
  omega

/-- The registers at the first ballot: the mask in register 146, the tie predicate in
register 145, the outcome in register 61, the distance in register 50, the bucket in
register 38, the prefix in register 40 and the signed candidate in register 39, above
the registers that are kept. -/
noncomputable def offered (sh e w : ℕ) (ρ : SymRegs) : SymRegs :=
  Filter.outcome (code (verdict sh e w)) (distance sh e w) (bucketOf w) (lead w).val
    ((39,u (signed sh e w))::ρ)

/-! ## Register lists -/

theorem look_cons {a r : ℕ} {x v : UInt64} {ρ : SymRegs} (k : look ((a,x)::ρ) r = some v) :
    (a = r ∧ x = v) ∨ look ρ r = some v := by
  unfold look at k
  cases e : Nat.beq a r <;> rw [e] at k
  · exact .inr k
  · exact .inl ⟨Nat.eq_of_beq_eq_true e,Option.some.inj k⟩

private theorem nat {x : ℕ} (h : x < 2^64) : (u x).toNat = x := toNat_ofNat_lt h

/-- A register that is kept is below the offered registers. -/
theorem offered_kept {sh e w : ℕ} {ρ : SymRegs} (hρ : ∀ a ∈ ρ, a.1 < 33 ∨ 146 < a.1) {r : ℕ}
    {v : UInt64} (k : look ρ r = some v) : look (offered sh e w ρ) r = some v := by
  obtain ⟨p,hp,rfl⟩ := look_mem k
  have h := hρ p hp
  unfold offered Filter.outcome Filter.voted Filter.inputs
  rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
    look_skip (by omega),look_skip (by omega),look_skip (by omega)]
  exact k

/-! ## The lane -/

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem} {s : Thread}
  {ρ : SymRegs} {w e a sh : ℕ} {C : List PInstr}

open Candidate (loadWidth loaded) in
/-- A lane runs instructions 31 to 155 of the kernel without a store, for every shift
except 11. It starts after the load of the first tape word `w` into register 32, with
its address in register 31 and zero in register 23, and reaches the first ballot at 156
with the registers `offered sh e w ρ`. A shift above zero loads the second word `e`.
The list `ρ` may hold any registers below 33 or above 146. -/
theorem offer (site : Candidate.Code Candidate.white sh C) (K : Filter.Code sh C)
    (hs : sh ≤ 30) (plain : sh ≠ 11) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (safe : s.fault = false) (line : s.pc = 31) (word : s.regs 32 = some w)
    (lt : w < 2^64) (zero : s.regs 23 = some 0) (ad : sh ≠ 0 → s.regs 31 = some a)
    (ld : sh ≠ 0 → Load (P.env t) R M (.sp .global) (loadWidth sh)
      (Lachesis.ofInt 64 ((a : ℤ)+256)) (loaded sh e))
    (hρ : ∀ a ∈ ρ, a.1 < 33 ∨ 146 < a.1)
    (held : ∀ r v, look ρ r = some v → s.regs r = some v.toNat) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 156 (offered sh e w ρ) := by
  obtain ⟨y,pre,bk,vl,ld',ds,keep⟩ := Candidate.site_run (R := R) (M := M) (N := N) (e := e)
    site hs plain hc safe line word lt zero ad ld
  have hy : Abs y 54
      (Filter.inputs (distance sh e w) (bucketOf w) (lead w).val
        ((39,u (signed sh e w))::ρ)) := by
    refine ⟨pre.safe,pre.line,fun r v k => ?_⟩
    unfold Filter.inputs at k
    rcases look_cons k with ⟨rfl,rfl⟩ | k
    · rw [nat (distance_lt hs e w)]
      exact ds
    rcases look_cons k with ⟨rfl,rfl⟩ | k
    · rw [nat ((Candidate.bucketOf_le w).trans_lt (by decide))]
      exact bk
    rcases look_cons k with ⟨rfl,rfl⟩ | k
    · rw [nat ((lead w).isLt.trans (by decide)),lead_val lt]
      exact ld'
    rcases look_cons k with ⟨rfl,rfl⟩ | k
    · rw [nat (signed_lt sh e w)]
      exact vl
    obtain ⟨p,hp,rfl⟩ := look_mem k
    rw [keep p.1 ((hρ p hp).elim .inl fun h => .inr (Nat.lt_trans (by decide : 51 < 146) h))]
    exact held _ _ k
  obtain ⟨z,run,hz⟩ := Filter.filter_white (R := R) (M := M) (N := N) hc K hw hs
    (distance_lt hs e w) (Candidate.bucketOf_le w) (lead w)
    (ρ := (39,u (signed sh e w))::ρ) (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact .inl (by decide : 39 < 52)
      · have := hρ a ha
        omega) hy
  exact ⟨z,pre.path.before run,hz⟩

/-- The registers of an offer stated one by one. Register 61 holds 0 for a rejection,
1 for an acceptance and 2 for a tie, and register 145 holds 1 exactly for a tie. Every
register of `ρ` keeps its value. -/
theorem offered_registers {z : Thread} (hs : sh ≤ 30) (lt : w < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < 33 ∨ 146 < a.1) (hz : Abs z 156 (offered sh e w ρ)) :
    z.fault = false ∧ z.pc = 156 ∧
      z.regs 38 = some (bucketOf w) ∧
      z.regs 39 = some (Lachesis.ofInt 64 (valueOf sh e w)) ∧
      z.regs 40 = some (prefixOf 0 w) ∧
      z.regs 50 = some (valueOf sh e w).natAbs ∧
      z.regs 61 = some (code (verdict sh e w)) ∧
      z.regs 145 = some (if verdict sh e w = none then 1 else 0) ∧
      z.regs 146 = some 4294967295 ∧
      ∀ r v, look ρ r = some v → z.regs r = some v.toNat := by
  obtain ⟨safe',line',regs⟩ := hz
  have r38 := regs 38 (u (bucketOf w)) rfl
  have r39 := regs 39 (u (signed sh e w)) rfl
  have r40 := regs 40 (u (lead w).val) rfl
  have r50 := regs 50 (u (distance sh e w)) rfl
  have r61 := regs 61 (u (code (verdict sh e w))) rfl
  have r145 := regs 145 (u (if code (verdict sh e w) = 2 then 1 else 0)) rfl
  have r146 := regs 146 (u 4294967295) rfl
  rw [nat ((Candidate.bucketOf_le w).trans_lt (by decide))] at r38
  rw [nat (signed_lt sh e w)] at r39
  rw [nat ((lead w).isLt.trans (by decide)),lead_val lt] at r40
  rw [nat (distance_lt hs e w)] at r50
  rw [nat ((Filter.code_lt _).trans (by decide))] at r61
  rw [Filter.code_open,nat (by split <;> decide)] at r145
  exact ⟨safe',line',r38,r39,r40,r50,r61,r145,r146,
    fun r v k => regs r v (offered_kept hρ k)⟩

/-- Instructions 31 to 155 of the kernel at radix 2, where the offset is a field of
the tape word. -/
theorem white_offer (hc : (P.env t).code = white_kernel.body) (hw : (P.env t).window = 0)
    (safe : s.fault = false) (line : s.pc = 31) (word : s.regs 32 = some w)
    (lt : w < 2^64) (zero : s.regs 23 = some 0) (hρ : ∀ a ∈ ρ, a.1 < 33 ∨ 146 < a.1)
    (held : ∀ r v, look ρ r = some v → s.regs r = some v.toNat) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 156 (offered 0 e w ρ) :=
  offer (a := 0) Candidate.white_code Filter.white_code (by decide) (by decide) hc hw safe
    line word lt zero (fun n => (n rfl).elim) (fun n => (n rfl).elim) hρ held

/-- The same lane with every result register stated exactly. -/
theorem white_offer_registers (hc : (P.env t).code = white_kernel.body)
    (hw : (P.env t).window = 0) (safe : s.fault = false) (line : s.pc = 31)
    (word : s.regs 32 = some w) (lt : w < 2^64) (zero : s.regs 23 = some 0)
    (hρ : ∀ a ∈ ρ, a.1 < 33 ∨ 146 < a.1)
    (held : ∀ r v, look ρ r = some v → s.regs r = some v.toNat) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = 156 ∧
      z.regs 38 = some (bucketOf w) ∧
      z.regs 39 = some (Lachesis.ofInt 64 (valueOf 0 e w)) ∧
      z.regs 40 = some (prefixOf 0 w) ∧
      z.regs 50 = some (valueOf 0 e w).natAbs ∧
      z.regs 61 = some (code (verdict 0 e w)) ∧
      z.regs 145 = some (if verdict 0 e w = none then 1 else 0) ∧
      z.regs 146 = some 4294967295 ∧
      ∀ r v, look ρ r = some v → z.regs r = some v.toNat := by
  obtain ⟨z,run,hz⟩ := white_offer (R := R) (M := M) (N := N) (e := e) hc hw safe line
    word lt zero hρ held
  exact ⟨z,run,offered_registers (by decide) lt hρ hz⟩

/-! ## The model of the outcome -/

/-- A word without a bucket has the sentinel bucket 16, the candidate zero and the
prefix zero, and the filter rejects it. -/
theorem sentinel (hs : sh ≤ 30) (far : bucketOf w = 16) :
    valueOf sh e w = 0 ∧ prefixOf 0 w = 0 ∧ verdict sh e w = some false := by
  have eb := Candidate.bucketOf_sentinel.mp far
  refine ⟨?_,?_,?_⟩
  · unfold valueOf
    rw [eb]
    rfl
  · unfold prefixOf
    rw [eb]
    rfl
  · unfold verdict
    rw [← Filter.test_white hs (distance_lt hs e w) (Candidate.bucketOf_le w),Filter.test_eq,
      ite_eq_left (.inl far)]

variable {k : ℕ}

/-- The argument of the white source of a radix with `S/2 = 2^(21+sh)` is the argument
of the filter at the distance of the integer. Every radix satisfies the hypothesis at
its shift by `Candidate.half_eq`. -/
theorem source_arg (half : whiteHalf k = 2^(21+sh)) (x : ℤ) :
    (Source.white k).arg x = Filter.arg sh x.natAbs := by
  have e : 2^Geometric.gLog k * 2^18 = 2^(22+sh) := by
    have even : 2 ∣ 2^Geometric.gLog k * 2^18 := Dvd.dvd.mul_left (by decide) _
    have two : 2^(22+sh) = 2*2^(21+sh) := by rw [show 22+sh = (21+sh)+1 by omega,pow_succ']
    unfold whiteHalf at half
    omega
  change Argument.white x.natAbs (2^Geometric.gLog k * 2^18) = .white x.natAbs (2^(22+sh))
  rw [e]


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Offer
