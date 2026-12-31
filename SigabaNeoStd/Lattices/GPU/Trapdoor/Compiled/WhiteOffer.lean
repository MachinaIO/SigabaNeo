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
tape word, for every base `k` with `S/2 = 2^21`. A word without a bucket gives the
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
def distance (w : ℕ) : ℕ := (valueOf w).natAbs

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

theorem distance_lt (w : ℕ) : distance w < 2^64 :=
  (Candidate.valueOf_bound w).trans_lt (by decide)

/-- The outcome of the filter of the white argument on the fields of a tape word. -/
noncomputable def verdict (w : ℕ) : Option Bool :=
  (Filter.arg (distance w)).data.test (bucketOf w) (lead w)

/-- The signed candidate in two's complement, in register 39. -/
def signed (w : ℕ) : ℕ := Lachesis.ofInt 64 (valueOf w)

theorem signed_lt (w : ℕ) : signed w < 2^64 := by
  unfold signed Lachesis.ofInt
  omega

/-- The registers at the first ballot: the mask in register 146, the tie predicate in
register 145, the outcome in register 61, the distance in register 50, the bucket in
register 38, the prefix in register 40 and the signed candidate in register 39, above
the registers that are kept. -/
noncomputable def offered (w : ℕ) (ρ : SymRegs) : SymRegs :=
  Filter.outcome (code (verdict w)) (distance w) (bucketOf w) (lead w).val ((39,u (signed w))::ρ)

/-! ## Register lists -/

theorem look_cons {a r : ℕ} {x v : UInt64} {ρ : SymRegs} (k : look ((a,x)::ρ) r = some v) :
    (a = r ∧ x = v) ∨ look ρ r = some v := by
  unfold look at k
  cases e : Nat.beq a r <;> rw [e] at k
  · exact .inr k
  · exact .inl ⟨Nat.eq_of_beq_eq_true e,Option.some.inj k⟩

private theorem nat {x : ℕ} (h : x < 2^64) : (u x).toNat = x := toNat_ofNat_lt h

/-- A register that is kept is below the offered registers. -/
theorem offered_kept {w : ℕ} {ρ : SymRegs} (hρ : ∀ a ∈ ρ, a.1 < 33 ∨ 146 < a.1) {r : ℕ}
    {v : UInt64} (k : look ρ r = some v) : look (offered w ρ) r = some v := by
  obtain ⟨p,hp,rfl⟩ := look_mem k
  have h := hρ p hp
  unfold offered Filter.outcome Filter.voted Filter.inputs
  rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
    look_skip (by omega),look_skip (by omega),look_skip (by omega)]
  exact k

/-! ## The lane -/

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem} {s : Thread}
  {ρ : SymRegs} {w : ℕ}

/-- A lane runs instructions 31 to 155 of `white_kernel` without a store. It starts
after the load of the tape word `w` into register 32, with zero in register 23, and
reaches the first ballot at 156 with the registers `offered w ρ`. The list `ρ` may hold
any registers below 33 or above 146. -/
theorem white_offer (hc : (P.env t).code = white_kernel.body) (hw : (P.env t).window = 0)
    (safe : s.fault = false) (line : s.pc = 31) (word : s.regs 32 = some w)
    (lt : w < 2^64) (zero : s.regs 23 = some 0) (hρ : ∀ a ∈ ρ, a.1 < 33 ∨ 146 < a.1)
    (held : ∀ r v, look ρ r = some v → s.regs r = some v.toNat) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 156 (offered w ρ) := by
  obtain ⟨y,pre,bk,vl,ld,ds,keep⟩ := Candidate.white_run (R := R) (M := M) (N := N)
    hc safe line word lt zero
  have hy : Abs y 54
      (Filter.inputs (distance w) (bucketOf w) (lead w).val ((39,u (signed w))::ρ)) := by
    refine ⟨pre.safe,pre.line,fun r v k => ?_⟩
    unfold Filter.inputs at k
    rcases look_cons k with ⟨rfl,rfl⟩ | k
    · rw [nat (distance_lt w)]
      exact ds
    rcases look_cons k with ⟨rfl,rfl⟩ | k
    · rw [nat ((Candidate.bucketOf_le w).trans_lt (by decide))]
      exact bk
    rcases look_cons k with ⟨rfl,rfl⟩ | k
    · rw [nat ((lead w).isLt.trans (by decide)),lead_val lt]
      exact ld
    rcases look_cons k with ⟨rfl,rfl⟩ | k
    · rw [nat (signed_lt w)]
      exact vl
    obtain ⟨p,hp,rfl⟩ := look_mem k
    rw [keep p.1 ((hρ p hp).elim .inl fun h => .inr (Nat.lt_trans (by decide : 51 < 146) h))]
    exact held _ _ k
  obtain ⟨z,run,hz⟩ := Filter.white_filter (R := R) (M := M) (N := N) hc hw
    (distance_lt w) (Candidate.bucketOf_le w) (lead w)
    (ρ := (39,u (signed w))::ρ) (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact .inl (by decide : 39 < 52)
      · have := hρ a ha
        omega) hy
  exact ⟨z,pre.path.before run,hz⟩

/-- The same lane with every result register stated exactly. Register 61 holds 0 for a
rejection, 1 for an acceptance and 2 for a tie, and register 145 holds 1 exactly for a
tie. Every register of `ρ` keeps its value. -/
theorem white_offer_registers (hc : (P.env t).code = white_kernel.body)
    (hw : (P.env t).window = 0) (safe : s.fault = false) (line : s.pc = 31)
    (word : s.regs 32 = some w) (lt : w < 2^64) (zero : s.regs 23 = some 0)
    (hρ : ∀ a ∈ ρ, a.1 < 33 ∨ 146 < a.1)
    (held : ∀ r v, look ρ r = some v → s.regs r = some v.toNat) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = 156 ∧
      z.regs 38 = some (bucketOf w) ∧
      z.regs 39 = some (Lachesis.ofInt 64 (valueOf w)) ∧
      z.regs 40 = some (prefixOf 0 w) ∧
      z.regs 50 = some (valueOf w).natAbs ∧
      z.regs 61 = some (code (verdict w)) ∧
      z.regs 145 = some (if verdict w = none then 1 else 0) ∧
      z.regs 146 = some 4294967295 ∧
      ∀ r v, look ρ r = some v → z.regs r = some v.toNat := by
  obtain ⟨z,run,safe',line',regs⟩ := white_offer (R := R) (M := M) (N := N) hc hw safe line
    word lt zero hρ held
  have r38 := regs 38 (u (bucketOf w)) rfl
  have r39 := regs 39 (u (signed w)) rfl
  have r40 := regs 40 (u (lead w).val) rfl
  have r50 := regs 50 (u (distance w)) rfl
  have r61 := regs 61 (u (code (verdict w))) rfl
  have r145 := regs 145 (u (if code (verdict w) = 2 then 1 else 0)) rfl
  have r146 := regs 146 (u 4294967295) rfl
  rw [nat ((Candidate.bucketOf_le w).trans_lt (by decide))] at r38
  rw [nat (signed_lt w)] at r39
  rw [nat ((lead w).isLt.trans (by decide)),lead_val lt] at r40
  rw [nat (distance_lt w)] at r50
  rw [nat ((Filter.code_lt _).trans (by decide))] at r61
  rw [Filter.code_open,nat (by split <;> decide)] at r145
  exact ⟨z,run,safe',line',r38,r39,r40,r50,r61,r145,r146,
    fun r v k => regs r v (offered_kept hρ k)⟩

/-! ## The model of the outcome -/

/-- A word without a bucket has the sentinel bucket 16, the candidate zero and the
prefix zero, and the filter rejects it. -/
theorem sentinel (far : bucketOf w = 16) :
    valueOf w = 0 ∧ prefixOf 0 w = 0 ∧ verdict w = some false := by
  have e := Candidate.bucketOf_sentinel.mp far
  refine ⟨?_,?_,?_⟩
  · unfold valueOf
    rw [e]
    rfl
  · unfold prefixOf
    rw [e]
    rfl
  · unfold verdict
    rw [← Filter.test_white (distance_lt w) (Candidate.bucketOf_le w),Filter.test_eq,
      ite_eq_left (.inl far)]

variable {k : ℕ}

/-- The argument of the white source of a base with `S/2 = 2^21` is the argument of the
filter at the distance of the integer. The compiled base 2 satisfies the hypothesis by
`Candidate.white_half`. -/
theorem source_arg (half : whiteHalf k = 2^21) (x : ℤ) :
    (Source.white k).arg x = Filter.arg x.natAbs := by
  have e : 2^Geometric.gLog k * 2^18 = 2^22 := by
    unfold whiteHalf at half
    omega
  change Argument.white x.natAbs (2^Geometric.gLog k * 2^18) = .white x.natAbs (2^22)
  rw [e]


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Offer
