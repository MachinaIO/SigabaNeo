import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCandidateWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetDefs

/-!
# The candidate of a lift proposal in `gadget_kernel`

Instructions 236 to 258 of `gadget_kernel` are the first inlined
`candidate(first, floor, h, extra)` of `GadgetStream::sample`, compiled for
a bucket of `2^3` points. Register 197 holds the tape word and register 148
the floor of the centre. The block has one forward branch for a word
without a bucket. Both paths end at instruction 259 with the bucket in
register 209, the value in register 210 and the prefix in register 211.
The sentinel path stores `{0,16,0}`.

The proof covers every 64-bit word and every integer centre. The block
reads no memory and writes registers 203 to 221 only.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Candidate
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open White.Candidate (bucketOf prefixOf scan far low scan_some far_none far_some left pre pre_eq)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## The instructions -/

/-- Instructions 236 to 258 of `gadget_kernel`. -/
def liftSegment : List PInstr :=
  [(none,.alu (.cvt 32 64 false) 203 [.reg 197]),
   (none,.alu (.and 32) 204 [.reg 203,.imm 65535]),
   (none,.alu (.brev 32) 205 [.reg 204]),
   (none,.alu (.bfind 32 false true) 206 [.reg 205]),
   (none,.alu (.setp .gt 32 false) 207 [.reg 206,.imm 15]),
   (none,.alu .mov 208 [.imm 0]),
   (none,.alu .mov 209 [.imm 16]),
   (none,.alu .mov 210 [.imm 0]),
   (none,.alu .mov 211 [.reg 208]),
   (some (207,true),.bra 259),
   (none,.alu (.shr 64 false) 212 [.reg 197,.imm 17]),
   (none,.alu (.and 64) 213 [.reg 212,.imm 7]),
   (none,.alu (.cvt 64 32 false) 214 [.reg 206]),
   (none,.alu (.bfi 64) 215 [.reg 214,.reg 213,.imm 3,.imm 32]),
   (none,.alu (.and 64) 216 [.reg 197,.imm 65536]),
   (none,.alu (.setp .eq 64 true) 217 [.reg 216,.imm 0]),
   (none,.alu (.add 64) 218 [.reg 215,.imm 1]),
   (none,.alu (.neg 64) 219 [.reg 215]),
   (none,.alu .selp 220 [.reg 219,.reg 218,.reg 217]),
   (none,.alu (.shr 64 false) 221 [.reg 197,.imm 38]),
   (none,.alu (.add 64) 210 [.reg 220,.reg 148]),
   (none,.alu (.cvt 32 64 false) 211 [.reg 221]),
   (none,.alu .mov 209 [.reg 206])]

/-- The instruction list carries the lift candidate at instructions 236 to 258. -/
def LiftCode (C : List PInstr) : Prop := (C.drop 236).take 23 = liftSegment

/-- The compiled `gadget_kernel` carries its own lift candidate. -/
theorem lift_code : LiftCode gadget_kernel.body := rfl

variable {C : List PInstr}

/-- Read one instruction of the lift candidate. -/
theorem LiftCode.get (K : LiftCode C) (m : ℕ) (hm : m < 23) {x : PInstr}
    (e : liftSegment[m]? = some x) : C[236+m]? = some x := by
  rw [← e,← K,List.getElem?_take_of_lt hm,List.getElem?_drop]

/-- The load that precedes the block writes the tape word to register 197. -/
theorem lift_load :
    gadget_kernel.body[235]? = some (none,.ld .weak (.sp .global) 8 [197] (.disp 202 64 0)) := rfl

/-- The path without a load copies register 166 and enters the block. -/
theorem lift_skip : gadget_kernel.body[228]? = some (none,.alu .mov 197 [.reg 166]) ∧
    gadget_kernel.body[229]? = some (some (196,true),.bra 236) := ⟨rfl,rfl⟩

/-- The registers that the block leaves unchanged. -/
def LiftKept (r : ℕ) : Prop := r < 203 ∨ 221 < r

/-! ## The block -/

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem} {s : Thread}
  {w : ℕ} {m : ℤ}

/-- Functional correctness of instructions 236 to 258 on an arbitrary tape
word in register 197 and an arbitrary integer centre in register 148. At
instruction 259 register 209 holds the bucket, register 210 the candidate
around the centre in two's complement and register 211 the prefix. A word
without a bucket gives bucket 16, value zero and prefix zero. Register 208
holds the zero stored before the branch on both paths. Every
register outside 203 to 221 keeps its value, including the tape word and
the centre. -/
theorem LiftCode.run (code : LiftCode C) (hc : (P.env t).code = C)
    (safe : s.fault = false) (line : s.pc = 236)
    (word : s.regs 197 = some w) (hw : w < 2^64)
    (center : s.regs 148 = some (Lachesis.ofInt 64 m)) :
    ∃ z, Prefix P t R M N C s 259 z ∧
      z.regs 209 = some (bucketOf w) ∧
      z.regs 210 = some (valueOf 3 0 m w) ∧
      z.regs 211 = some (prefixOf 0 w) ∧
      z.regs 208 = some 0 ∧
      ∀ r, LiftKept r → z.regs r = s.regs r := by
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
  have h := h.mov (code.get 7 (by decide) rfl) 0 rfl
  have h := h.mov (code.get 8 (by decide) rfl) 0 (by simp [TState.val,TState.set,TState.adv])
  cases e : Trapdoor.bucket (White.Candidate.bitsOf w) with
  | none =>
    have b₀ : bucketOf w = 16 := by unfold bucketOf; rw [e]; rfl
    have p₀ : prefixOf 0 w = 0 := by unfold prefixOf; rw [e]; rfl
    have h := h.jump (code.get 9 (by decide) rfl)
      (by simp [Guard.eval,TState.val,TState.set,TState.adv,far_none e])
    refine ⟨_,h,?_,?_,?_,?_,?_⟩
    · simp [TState.set,TState.adv,b₀]
    · simp [TState.set,TState.adv,valueOf_none m e]
    · simp [TState.set,TState.adv,p₀]
    · simp [TState.set,TState.adv]
    · intro r hr
      unfold LiftKept at hr
      have ne : ∀ k, 203 ≤ k → k ≤ 221 → r ≠ k := fun k _ _ => by omega
      simp [TState.set,TState.adv,ne 203,ne 204,ne 205,ne 206,ne 207,ne 208,ne 209,ne 210,
        ne 211]
  | some b =>
    have b₁ : bucketOf w = scan w := by unfold bucketOf; rw [e,scan_some e]; rfl
    have p₁ : prefixOf 0 w = pre w := by unfold prefixOf; rw [e,pre_eq hw]; rfl
    have v₁ := valueOf_some (u := 0) (by decide : 3 ≤ 21) hw e m
    have h := h.skip (code.get 9 (by decide) rfl)
      (by simp [Guard.eval,TState.val,TState.set,TState.adv,far_some e])
    have h := h.alu (code.get 10 (by decide) rfl) [w,17] _ rfl
      (by simp [TState.val,TState.set,TState.adv,word]) rfl rfl
    have h := h.alu (code.get 11 (by decide) rfl) [_,7] (off 3 w) rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 12 (by decide) rfl) [scan w] _ rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 13 (by decide) rfl) [_,off 3 w,3,32] (mag 3 w) rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 14 (by decide) rfl) [w,65536] _ rfl
      (by simp [TState.val,TState.set,TState.adv,word]) rfl rfl
    have h := h.alu (code.get 15 (by decide) rfl) [_,0] (left w) rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 16 (by decide) rfl) [mag 3 w,1] _ rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 17 (by decide) rfl) [mag 3 w] _ rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 18 (by decide) rfl) [_,_,left w] (signed 3 w) rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 19 (by decide) rfl) [w,38] _ rfl
      (by simp [TState.val,TState.set,TState.adv,word]) rfl rfl
    have h := h.alu (code.get 20 (by decide) rfl) [signed 3 w,Lachesis.ofInt 64 m]
      (placed 3 w (Lachesis.ofInt 64 m)) rfl
      (by simp [TState.val,TState.set,TState.adv,center]) rfl rfl
    have h := h.alu (code.get 21 (by decide) rfl) [_] (pre w) rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.mov (code.get 22 (by decide) rfl) (scan w)
      (by simp [TState.val,TState.set,TState.adv])
    refine ⟨_,h,?_,?_,?_,?_,?_⟩
    · simp [TState.set,TState.adv,b₁]
    · simp [TState.set,TState.adv,v₁]
    · simp [TState.set,TState.adv,p₁]
    · simp [TState.set,TState.adv]
    · intro r hr
      unfold LiftKept at hr
      have ne : ∀ k, 203 ≤ k → k ≤ 221 → r ≠ k := fun k _ _ => by omega
      simp [TState.set,TState.adv,ne 203,ne 204,ne 205,ne 206,ne 207,ne 208,ne 209,ne 210,
        ne 211,ne 212,ne 213,ne 214,ne 215,ne 216,ne 217,ne 218,ne 219,ne 220,ne 221]

/-- Instructions 236 to 258 of the compiled `gadget_kernel`. -/
theorem lift_run (hc : (P.env t).code = gadget_kernel.body)
    (safe : s.fault = false) (line : s.pc = 236)
    (word : s.regs 197 = some w) (hw : w < 2^64)
    (center : s.regs 148 = some (Lachesis.ofInt 64 m)) :
    ∃ z, Prefix P t R M N gadget_kernel.body s 259 z ∧
      z.regs 209 = some (bucketOf w) ∧
      z.regs 210 = some (valueOf 3 0 m w) ∧
      z.regs 211 = some (prefixOf 0 w) ∧
      z.regs 208 = some 0 ∧
      ∀ r, (r < 203 ∨ 221 < r) → z.regs r = s.regs r :=
  lift_code.run hc safe line word hw center

/-! ## The tape of the compiled bucket -/

section Tape

variable {h : ℕ} [NeZero h] (r extra a b d : Word64) {σ c : ℝ} (f : Geometric.Source σ c h)

/-- The registers are the bucket, the candidate and the 26-bit prefix of
the proposal fields decoded from the tape words. -/
theorem lift_decoded (half : h = 2^3) (m : ℤ) (v : ℕ) :
    let x := decode h (r,extra,a,b,d)
    bucketOf r.val = (bucket x.1).elim 16 (·.val) ∧
    pointOf 3 m r.val = (bucket x.1).map (fun i => candidate m h i x.2.1 x.2.2.1) ∧
    prefixOf v r.val = (bucket x.1).elim v (fun _ => (highBits x.2.2.2).val) :=
  decoded r extra a b d half (by decide) m v

/-- The sentinel bucket is a rejection without a tie. -/
theorem lift_sentinel (far : bucketOf r.val = 16) :
    Double.PTX.read f (r,extra,a,b,d) = (none,false) :=
  read_sentinel r extra a b d f far

/-- Every integer accepted from the tape is the value register, read as a
two's complement word, when the centre register holds `⌊c⌋`. -/
theorem lift_value (half : h = 2^3) (u : ℕ) {z : ℤ}
    (hit : (Double.PTX.read f (r,extra,a,b,d)).1 = some z) :
    valueOf 3 u ⌊c⌋ r.val = Lachesis.ofInt 64 z ∧ bucketOf r.val < 16 :=
  have p := read_value r extra a b d f half (by decide) hit
  ⟨valueOf_point p.1,p.2⟩

end Tape

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Candidate
