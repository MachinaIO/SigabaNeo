import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCandidateLift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCandidateDigit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDistanceRun
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTrial

/-!
# The offers of the lift and digit proposals in `gadget_kernel`

The candidate block and the distance site of each inlined sampler form one lane without a
store. The lift lane runs instructions 236 to 287 and the digit lane instructions 2691 to
2744. Each lane starts after the load of the tape word, with the floor of the centre, the
remainder and a zero high word in their registers. It ends with the two words of the scaled
distance, the zero stored before the branch, the bucket, the candidate in two's complement
and the 26-bit prefix above the registers that are kept.

The fields are those of `Trial`: the candidate is `Trial.value` and the distance is
`Trial.distance`. A word without a bucket gives bucket 16, candidate zero and prefix zero.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Offer
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open White.Candidate (bucketOf prefixOf bucketOf_le)
open White.Offer (lead lead_val look_cons)
open Sum.DecisionFirst.FP (look_mem)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-! ## The registers of an offer -/

/-- The registers at instruction 288: the distance in registers 242 and 243, zero in
register 208, the bucket in register 209, the candidate in register 210 and the prefix in
register 211. -/
def lifted (p : Trial.Params) (r : Word64) : SymRegs :=
  [(242,u (Trial.distance p r % 2^64)),(243,u (Trial.distance p r / 2^64)),(208,0),
   (209,u (bucketOf r.val)),(210,u (ofInt 64 (Trial.value p r))),(211,u (lead r.val).val)]

/-- The registers at instruction 2745: the distance in registers 2450 and 2451, zero in
register 2414, the bucket in register 2415, the candidate in register 2402 and the prefix in
register 2416. -/
def digitized (p : Trial.Params) (r : Word64) : SymRegs :=
  [(2450,u (Trial.distance p r % 2^64)),(2451,u (Trial.distance p r / 2^64)),(2414,0),
   (2415,u (bucketOf r.val)),(2402,u (ofInt 64 (Trial.value p r))),(2416,u (lead r.val).val)]

variable {p : Trial.Params} {r : Word64} {γ : SymRegs} {s y : Thread}

/-- A thread after a candidate block holds its four fields above the registers that the
block kept. -/
theorem fields {a b c d pc pc' : ℕ} (safe : y.fault = false) (line : y.pc = pc')
    (zero : y.regs a = some 0) (bk : y.regs b = some (bucketOf r.val))
    (vl : y.regs c = some (ofInt 64 (Trial.value p r)))
    (ld : y.regs d = some (prefixOf 0 r.val))
    (keep : ∀ e ∈ γ, y.regs e.1 = s.regs e.1) (hs : Abs s pc γ) :
    Abs y pc' ((a,0)::(b,u (bucketOf r.val))::(c,u (ofInt 64 (Trial.value p r)))::
      (d,u (lead r.val).val)::γ) := by
  refine ⟨safe,line,fun x v k => ?_⟩
  rcases look_cons k with ⟨rfl,rfl⟩ | k
  · exact zero
  rcases look_cons k with ⟨rfl,rfl⟩ | k
  · rw [toNat_ofNat_lt ((bucketOf_le _).trans_lt (by decide))]
    exact bk
  rcases look_cons k with ⟨rfl,rfl⟩ | k
  · rw [toNat_ofNat_lt (by unfold Lachesis.ofInt; omega)]
    exact vl
  rcases look_cons k with ⟨rfl,rfl⟩ | k
  · rw [toNat_ofNat_lt ((lead _).isLt.trans (by decide)),lead_val r.isLt]
    exact ld
  obtain ⟨e,he,rfl⟩ := look_mem k
  rw [keep e he]
  exact hs.2.2 _ _ k

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}

/-! ## The lift offer -/

/-- A lane runs instructions 236 to 287 of `gadget_kernel` without a store. It starts after
the load of the tape word `r` into register 197, with the floor of the centre in register
148, the remainder in register 150 and zero in register 154. At instruction 288 it holds
`lifted p r` above every listed register, which may be any register below 194 other than
register 40. -/
theorem lift_offer (hc : (P.env t).code = gadget_kernel.body) (p : Trial.Params)
    (hp : Trial.Valid p) (r : Word64) (shift : p.k = 3) (denom : p.D = 2013265921)
    (hγ : ∀ e ∈ γ, e.1 < 194 ∧ e.1 ≠ 40) (hs : Abs s 236 γ)
    (word : s.regs 197 = some r.val)
    (centre : s.regs 148 = some (ofInt 64 (Trial.center p)))
    (low : s.regs 150 = some (Trial.rem p)) (high : s.regs 154 = some 0) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 288 (lifted p r ++ γ) := by
  obtain ⟨y,pre,bk,vl,ld,zero,keep⟩ := Candidate.lift_run (R := R) (M := M) (N := N)
    hc hs.1 hs.2.1 word r.isLt centre
  have vl' : y.regs 210 = some (ofInt 64 (Trial.value p r)) := by
    rw [← Trial.value_word,shift]
    exact vl
  have hy := fields pre.safe pre.line zero bk vl' ld
    (fun e he => keep e.1 (.inl ((hγ e he).1.trans (by decide)))) hs
  have lt := hp.rem_lt
  rw [denom] at lt
  obtain ⟨z,run,hz⟩ := Distance.lift_code.abs (R := R) (M := M) (N := N) hc
    (z := Trial.value p r) (f := Trial.center p) (fun e he => by
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | rfl | rfl | he
      · rfl
      · rfl
      · rfl
      · rfl
      · have := hγ e he
        unfold Distance.liftWritten
        simp only [Bool.or_eq_false_iff,Bool.and_eq_false_iff,beq_eq_false_iff_ne,
          decide_eq_false_iff_not]
        omega) hy vl'
    (by rw [keep 148 (.inl (by decide))]; exact centre)
    (by rw [keep 150 (.inl (by decide))]; exact low)
    (by rw [keep 154 (.inl (by decide))]; exact high) (hp.delta r) lt
  refine ⟨z,pre.path.before run,?_⟩
  unfold lifted Trial.distance
  rw [denom]
  exact hz

/-! ## The digit offer -/

/-- A lane runs instructions 2691 to 2744 of `gadget_kernel` without a store. It starts
after the load of the tape word `r` into register 2403, with zero in register 2402, the
floor of the centre in register 2371, the remainder in register 2373, zero in register 2377
and the denominator in register 2256. At instruction 2745 it holds `digitized p r` above
every listed register, which may be any register below 2399 other than register 40. -/
theorem digit_offer (hc : (P.env t).code = gadget_kernel.body) (p : Trial.Params)
    (hp : Trial.Valid p) (r : Word64) (shift : p.k = 2)
    (hγ : ∀ e ∈ γ, e.1 < 2399 ∧ e.1 ≠ 40) (hs : Abs s 2691 γ)
    (word : s.regs 2403 = some r.val) (old : s.regs 2402 = some 0)
    (centre : s.regs 2371 = some (ofInt 64 (Trial.center p)))
    (low : s.regs 2373 = some (Trial.rem p)) (high : s.regs 2377 = some 0)
    (denom : s.regs 2256 = some p.D) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 2745 (digitized p r ++ γ) := by
  obtain ⟨y,pre,bk,vl,ld,zero,keep⟩ := Candidate.digit_run (R := R) (M := M) (N := N)
    hc hs.1 hs.2.1 word r.isLt centre old
  have vl' : y.regs 2402 = some (ofInt 64 (Trial.value p r)) := by
    rw [← Trial.value_word,shift]
    exact vl
  have hy := fields pre.safe pre.line zero bk vl' ld
    (fun e he => keep e.1 (.inl ((hγ e he).1.trans (by decide)))) hs
  obtain ⟨z,run,hz⟩ := Distance.digit_code.abs (R := R) (M := M) (N := N) hc
    (z := Trial.value p r) (f := Trial.center p) (fun e he => by
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | rfl | rfl | he
      · rfl
      · rfl
      · rfl
      · rfl
      · have := hγ e he
        unfold Distance.digitWritten
        simp only [Bool.or_eq_false_iff,Bool.and_eq_false_iff,beq_eq_false_iff_ne,
          decide_eq_false_iff_not]
        omega) hy vl'
    (by rw [keep 2371 (.inl (by decide))]; exact centre)
    (by rw [keep 2256 (.inl (by decide))]; exact denom)
    (by rw [keep 2373 (.inl (by decide))]; exact low)
    (by rw [keep 2377 (.inl (by decide))]; exact high) (hp.delta r) hp.divisor.2 hp.rem_lt
  exact ⟨z,pre.path.before run,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Offer
