import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCandidateWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetDefs

/-!
# The candidate of a digit proposal in `gadget_kernel`

Instructions 2691 to 2712 of `gadget_kernel` are the second inlined
`candidate(first, floor, h, extra)` of `GadgetStream::sample`, compiled for
a bucket of `2^2` points. Register 2403 holds the tape word and register
2371 the floor of the centre. The block has one forward branch for a word
without a bucket. Both paths end at instruction 2713 with the bucket in
register 2415, the value in register 2402 and the prefix in register 2416.

The compiler reuses register 2402 for the value. The sentinel path does not
write it, so it keeps the value that it had at instruction 2691. The kernel
stores zero there at instruction 2682, which gives the sentinel `{0,16,0}`.

The proof covers every 64-bit word and every integer centre. The block
reads no memory and writes registers 2402 and 2409 to 2426 only.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Candidate
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open White.Candidate (bucketOf prefixOf scan far low scan_some far_none far_some left pre pre_eq)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## The instructions -/

/-- Instructions 2691 to 2712 of `gadget_kernel`. -/
def digitSegment : List PInstr :=
  [(none,.alu (.cvt 32 64 false) 2409 [.reg 2403]),
   (none,.alu (.and 32) 2410 [.reg 2409,.imm 65535]),
   (none,.alu (.brev 32) 2411 [.reg 2410]),
   (none,.alu (.bfind 32 false true) 2412 [.reg 2411]),
   (none,.alu (.setp .gt 32 false) 2413 [.reg 2412,.imm 15]),
   (none,.alu .mov 2414 [.imm 0]),
   (none,.alu .mov 2415 [.imm 16]),
   (none,.alu .mov 2416 [.reg 2414]),
   (some (2413,true),.bra 2713),
   (none,.alu (.shr 64 false) 2417 [.reg 2403,.imm 17]),
   (none,.alu (.and 64) 2418 [.reg 2417,.imm 3]),
   (none,.alu (.cvt 64 32 false) 2419 [.reg 2412]),
   (none,.alu (.bfi 64) 2420 [.reg 2419,.reg 2418,.imm 2,.imm 32]),
   (none,.alu (.and 64) 2421 [.reg 2403,.imm 65536]),
   (none,.alu (.setp .eq 64 true) 2422 [.reg 2421,.imm 0]),
   (none,.alu (.add 64) 2423 [.reg 2420,.imm 1]),
   (none,.alu (.neg 64) 2424 [.reg 2420]),
   (none,.alu .selp 2425 [.reg 2424,.reg 2423,.reg 2422]),
   (none,.alu (.shr 64 false) 2426 [.reg 2403,.imm 38]),
   (none,.alu (.add 64) 2402 [.reg 2425,.reg 2371]),
   (none,.alu (.cvt 32 64 false) 2416 [.reg 2426]),
   (none,.alu .mov 2415 [.reg 2412])]

/-- The instruction list carries the digit candidate at instructions 2691 to 2712. -/
def DigitCode (C : List PInstr) : Prop := (C.drop 2691).take 22 = digitSegment

/-- The compiled `gadget_kernel` carries its own digit candidate. -/
theorem digit_code : DigitCode gadget_kernel.body := rfl

variable {C : List PInstr}

/-- Read one instruction of the digit candidate. -/
theorem DigitCode.get (K : DigitCode C) (m : ℕ) (hm : m < 22) {x : PInstr}
    (e : digitSegment[m]? = some x) : C[2691+m]? = some x := by
  rw [← e,← K,List.getElem?_take_of_lt hm,List.getElem?_drop]

/-- The load that precedes the block writes the tape word to register 2403. -/
theorem digit_load : gadget_kernel.body[2690]? =
    some (none,.ld .weak (.sp .global) 8 [2403] (.disp 2408 64 0)) := rfl

/-- The kernel clears the value register before the block. The path without
a load copies that zero to the tape word and enters the block. -/
theorem digit_skip : gadget_kernel.body[2682]? = some (none,.alu .mov 2402 [.imm 0]) ∧
    gadget_kernel.body[2683]? = some (none,.alu .mov 2403 [.reg 2402]) ∧
    gadget_kernel.body[2684]? = some (some (2401,true),.bra 2691) := ⟨rfl,rfl,rfl⟩

/-- The registers that the block leaves unchanged. -/
def DigitKept (r : ℕ) : Prop := r < 2402 ∨ (2402 < r ∧ r < 2409) ∨ 2426 < r

/-! ## The block -/

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem} {s : Thread}
  {w u : ℕ} {m : ℤ}

/-- Functional correctness of instructions 2691 to 2712 on an arbitrary
tape word in register 2403, an arbitrary integer centre in register 2371
and an arbitrary old value `u` in register 2402. At instruction 2713
register 2415 holds the bucket, register 2402 the candidate around the
centre in two's complement and register 2416 the prefix. A word without a
bucket gives bucket 16, the old value `u` and prefix zero. Register 2414
holds the zero stored before the branch on both paths. Every other
register outside 2409 to 2426 keeps its value, including the tape word and
the centre. -/
theorem DigitCode.run (code : DigitCode C) (hc : (P.env t).code = C)
    (safe : s.fault = false) (line : s.pc = 2691)
    (word : s.regs 2403 = some w) (hw : w < 2^64)
    (center : s.regs 2371 = some (Lachesis.ofInt 64 m))
    (old : s.regs 2402 = some u) :
    ∃ z, Prefix P t R M N C s 2713 z ∧
      z.regs 2415 = some (bucketOf w) ∧
      z.regs 2402 = some (valueOf 2 u m w) ∧
      z.regs 2416 = some (prefixOf 0 w) ∧
      z.regs 2414 = some 0 ∧
      ∀ r, DigitKept r → z.regs r = s.regs r := by
  have h := Prefix.start (R := R) (M := M) (N := N) hc safe line
  have h := h.alu (code.get 0 (by decide) rfl) [w] _ rfl (by simp [TState.val,word]) rfl rfl
  have h := h.alu (code.get 1 (by decide) rfl) [_,65535] (low w) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl rfl
  have h := h.alu (code.get 2 (by decide) rfl) [low w] _ rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl rfl
  have h := h.alu (code.get 3 (by decide) rfl) [_] (scan w) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl rfl
  have h := h.alu (code.get 4 (by decide) rfl) [scan w,15] (far w) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl rfl
  have h := h.mov (code.get 5 (by decide) rfl) 0 rfl
  have h := h.mov (code.get 6 (by decide) rfl) 16 rfl
  have h := h.mov (code.get 7 (by decide) rfl) 0 (by simp [TState.val,TState.set,TState.adv])
  cases e : Trapdoor.bucket (White.Candidate.bitsOf w) with
  | none =>
    have b₀ : bucketOf w = 16 := by unfold bucketOf; rw [e]; rfl
    have p₀ : prefixOf 0 w = 0 := by unfold prefixOf; rw [e]; rfl
    have h := h.jump (code.get 8 (by decide) rfl)
      (by simp [Guard.eval,TState.val,TState.set,TState.adv,far_none e])
    refine ⟨_,h,?_,?_,?_,?_,?_⟩
    · simp [TState.set,TState.adv,b₀]
    · simp [TState.set,TState.adv,valueOf_none m e,old]
    · simp [TState.set,TState.adv,p₀]
    · simp [TState.set,TState.adv]
    · intro r hr
      unfold DigitKept at hr
      have ne : ∀ k, 2409 ≤ k → k ≤ 2426 → r ≠ k := fun k _ _ => by omega
      simp [TState.set,TState.adv,ne 2409,ne 2410,ne 2411,ne 2412,ne 2413,ne 2414,ne 2415,
        ne 2416]
  | some b =>
    have b₁ : bucketOf w = scan w := by unfold bucketOf; rw [e,scan_some e]; rfl
    have p₁ : prefixOf 0 w = pre w := by unfold prefixOf; rw [e,pre_eq hw]; rfl
    have v₁ := valueOf_some (u := u) (by decide : 2 ≤ 21) hw e m
    have h := h.skip (code.get 8 (by decide) rfl)
      (by simp [Guard.eval,TState.val,TState.set,TState.adv,far_some e])
    have h := h.alu (code.get 9 (by decide) rfl) [w,17] _ rfl
      (by simp [TState.val,TState.set,TState.adv,word]) rfl rfl
    have h := h.alu (code.get 10 (by decide) rfl) [_,3] (off 2 w) rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 11 (by decide) rfl) [scan w] _ rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 12 (by decide) rfl) [_,off 2 w,2,32] (mag 2 w) rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 13 (by decide) rfl) [w,65536] _ rfl
      (by simp [TState.val,TState.set,TState.adv,word]) rfl rfl
    have h := h.alu (code.get 14 (by decide) rfl) [_,0] (left w) rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 15 (by decide) rfl) [mag 2 w,1] _ rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 16 (by decide) rfl) [mag 2 w] _ rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 17 (by decide) rfl) [_,_,left w] (signed 2 w) rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 18 (by decide) rfl) [w,38] _ rfl
      (by simp [TState.val,TState.set,TState.adv,word]) rfl rfl
    have h := h.alu (code.get 19 (by decide) rfl) [signed 2 w,Lachesis.ofInt 64 m]
      (placed 2 w (Lachesis.ofInt 64 m)) rfl
      (by simp [TState.val,TState.set,TState.adv,center]) rfl rfl
    have h := h.alu (code.get 20 (by decide) rfl) [_] (pre w) rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.mov (code.get 21 (by decide) rfl) (scan w)
      (by simp [TState.val,TState.set,TState.adv])
    refine ⟨_,h,?_,?_,?_,?_,?_⟩
    · simp [TState.set,TState.adv,b₁]
    · simp [TState.set,TState.adv,v₁]
    · simp [TState.set,TState.adv,p₁]
    · simp [TState.set,TState.adv]
    · intro r hr
      unfold DigitKept at hr
      have ne : ∀ k, 2409 ≤ k → k ≤ 2426 → r ≠ k := fun k _ _ => by omega
      have n₀ : r ≠ 2402 := by omega
      simp [TState.set,TState.adv,n₀,ne 2409,ne 2410,ne 2411,ne 2412,ne 2413,ne 2414,ne 2415,
        ne 2416,ne 2417,ne 2418,ne 2419,ne 2420,ne 2421,ne 2422,ne 2423,ne 2424,ne 2425,
        ne 2426]

/-- Instructions 2691 to 2712 of the compiled `gadget_kernel`. -/
theorem digit_run (hc : (P.env t).code = gadget_kernel.body)
    (safe : s.fault = false) (line : s.pc = 2691)
    (word : s.regs 2403 = some w) (hw : w < 2^64)
    (center : s.regs 2371 = some (Lachesis.ofInt 64 m))
    (old : s.regs 2402 = some u) :
    ∃ z, Prefix P t R M N gadget_kernel.body s 2713 z ∧
      z.regs 2415 = some (bucketOf w) ∧
      z.regs 2402 = some (valueOf 2 u m w) ∧
      z.regs 2416 = some (prefixOf 0 w) ∧
      z.regs 2414 = some 0 ∧
      ∀ r, (r < 2402 ∨ (2402 < r ∧ r < 2409) ∨ 2426 < r) → z.regs r = s.regs r :=
  digit_code.run hc safe line word hw center old

/-! ## The tape of the compiled bucket -/

section Tape

variable {h : ℕ} [NeZero h] (r extra a b d : Word64) {σ c : ℝ} (f : Geometric.Source σ c h)

/-- `digit_half` of the compiled base. -/
theorem digit_half : Geometric.digitHalf 2 = 2^2 := by
  have e : Nat.clog 2 2 = 1 := Nat.clog_pow 2 1 (by decide)
  unfold Geometric.digitHalf
  rw [e]
  rfl

/-- The registers are the bucket, the candidate and the 26-bit prefix of
the proposal fields decoded from the tape words. -/
theorem digit_decoded (half : h = 2^2) (m : ℤ) (v : ℕ) :
    let x := decode h (r,extra,a,b,d)
    bucketOf r.val = (bucket x.1).elim 16 (·.val) ∧
    pointOf 2 m r.val = (bucket x.1).map (fun i => candidate m h i x.2.1 x.2.2.1) ∧
    prefixOf v r.val = (bucket x.1).elim v (fun _ => (highBits x.2.2.2).val) :=
  decoded r extra a b d half (by decide) m v

/-- The sentinel bucket is a rejection without a tie. -/
theorem digit_sentinel (far : bucketOf r.val = 16) :
    Double.PTX.read f (r,extra,a,b,d) = (none,false) :=
  read_sentinel r extra a b d f far

/-- Every integer accepted from the tape is the value register, read as a
two's complement word, when the centre register holds `⌊c⌋`. -/
theorem digit_value (half : h = 2^2) (u : ℕ) {z : ℤ}
    (hit : (Double.PTX.read f (r,extra,a,b,d)).1 = some z) :
    valueOf 2 u ⌊c⌋ r.val = Lachesis.ofInt 64 z ∧ bucketOf r.val < 16 :=
  have p := read_value r extra a b d f half (by decide) hit
  ⟨valueOf_point p.1,p.2⟩

end Tape

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Candidate
