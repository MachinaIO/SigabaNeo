import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteCandidateWords

/-!
# The compiled candidate of a white proposal

`white_kernel` loads one 64-bit tape word and runs the inlined
`candidate(word[0], 0, S/2, 0)` of `cuda/gaussian.cuh`, followed by the
absolute value that becomes the distance. The block has one forward branch
for a word without a bucket. Both paths end at the same instruction with
the three fields of the `Candidate` and the distance in fixed registers.
The proof covers every 64-bit word and identifies the four registers with
`bucketOf`, `valueOf` and `prefixOf`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Candidate
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- A compiled copy starts at `pc`. Register `word` holds the loaded tape
word and register `zero` the constant written to the prefix of a sentinel. -/
structure Site where
  pc : ℕ
  word : ℕ
  zero : ℕ

namespace Site

/-- The bucket, the signed value and the prefix of the candidate. -/
def bucket (c : Site) : ℕ := c.word+6
def value (c : Site) : ℕ := c.word+7
def lead (c : Site) : ℕ := c.word+8

/-- The absolute value of the candidate. -/
def abs (c : Site) : ℕ := c.word+18

def stop (c : Site) : ℕ := c.pc+23

/-- The registers that the block leaves unchanged. -/
def Kept (c : Site) (r : ℕ) : Prop := r < c.word+1 ∨ c.word+19 < r

end Site

/-- The twenty-three instructions of a site. The branch skips the thirteen
instructions that compute the fields of a candidate with a bucket. -/
def program (c : Site) : List PInstr :=
  [(none,.alu (.cvt 32 64 false) (c.word+1) [.reg c.word]),
   (none,.alu (.and 32) (c.word+2) [.reg (c.word+1),.imm 65535]),
   (none,.alu (.brev 32) (c.word+3) [.reg (c.word+2)]),
   (none,.alu (.bfind 32 false true) (c.word+4) [.reg (c.word+3)]),
   (none,.alu (.setp .gt 32 false) (c.word+5) [.reg (c.word+4),.imm 15]),
   (none,.alu .mov (c.word+6) [.imm 16]),
   (none,.alu .mov (c.word+7) [.imm 0]),
   (none,.alu .mov (c.word+8) [.reg c.zero]),
   (some (c.word+5,true),.bra (c.pc+21)),
   (none,.alu (.shr 64 false) (c.word+9) [.reg c.word,.imm 17]),
   (none,.alu (.and 64) (c.word+10) [.reg (c.word+9),.imm 2097151]),
   (none,.alu (.cvt 64 32 false) (c.word+11) [.reg (c.word+4)]),
   (none,.alu (.bfi 64) (c.word+12) [.reg (c.word+11),.reg (c.word+10),.imm 21,.imm 32]),
   (none,.alu (.and 64) (c.word+13) [.reg c.word,.imm 65536]),
   (none,.alu (.setp .eq 64 true) (c.word+14) [.reg (c.word+13),.imm 0]),
   (none,.alu (.add 64) (c.word+15) [.reg (c.word+12),.imm 1]),
   (none,.alu (.neg 64) (c.word+16) [.reg (c.word+12)]),
   (none,.alu (.shr 64 false) (c.word+17) [.reg c.word,.imm 38]),
   (none,.alu .selp (c.word+7) [.reg (c.word+16),.reg (c.word+15),.reg (c.word+14)]),
   (none,.alu (.cvt 32 64 false) (c.word+8) [.reg (c.word+17)]),
   (none,.alu .mov (c.word+6) [.reg (c.word+4)]),
   (none,.alu (.neg 64) (c.word+19) [.reg (c.word+7)]),
   (none,.alu (.max 64 true) (c.word+18) [.reg (c.word+7),.reg (c.word+19)])]

/-- Every instruction of a site, with all operands and widths. -/
def Code (c : Site) (C : List PInstr) : Prop := (C.drop c.pc).take 23 = program c

variable {c : Site} {C : List PInstr} {w v : ℕ}

theorem Code.get (h : Code c C) (m : ℕ) (hm : m < 23) {x : PInstr}
    (e : (program c)[m]? = some x) : C[c.pc+m]? = some x := by
  rw [← e,← h,List.getElem?_take_of_lt hm,List.getElem?_drop]

/-! ## The block -/

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem} {s : Thread}

theorem zero_eq : Lachesis.ofInt 64 0 = 0 := by simp [Lachesis.ofInt]

theorem neg_zero : (AluOp.neg 64).apply [0] = 0 := zero_eq

/-- The scan, the sentinel fields and the branch predicate. -/
theorem scanned (code : Code c C) (hc : (P.env t).code = C)
    (safe : s.fault = false) (line : s.pc = c.pc)
    (word : s.regs c.word = some w) (zero : s.regs c.zero = some v) (wf : c.Kept c.zero) :
    ∃ y, Prefix P t R M N C s (c.pc+8) y ∧ y.regs (c.word+4) = some (scan w) ∧
      y.regs (c.word+5) = some (far w) ∧ y.regs (c.word+6) = some 16 ∧
      y.regs (c.word+7) = some 0 ∧ y.regs (c.word+8) = some v ∧
      ∀ r, (r < c.word+1 ∨ c.word+8 < r) → y.regs r = s.regs r := by
  have z₀ : ∀ k, 1 ≤ k → k ≤ 19 → c.zero ≠ c.word+k := fun k _ _ => by
    unfold Site.Kept at wf
    omega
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
  have h := h.mov (code.get 5 (by decide) rfl) 16 rfl
  have h := h.mov (code.get 6 (by decide) rfl) 0 rfl
  have h := h.mov (code.get 7 (by decide) rfl) v
    (by simp [TState.val,TState.set,TState.adv,zero,z₀ 1,z₀ 2,z₀ 3,z₀ 4,z₀ 5,z₀ 6,z₀ 7])
  refine ⟨_,h,?_,?_,?_,?_,?_,?_⟩
  · simp [TState.set,TState.adv]
  · simp [TState.set,TState.adv]
  · simp [TState.set,TState.adv]
  · simp [TState.set,TState.adv]
  · simp [TState.set,TState.adv]
  · intro r hr
    have ne : ∀ k, 1 ≤ k → k ≤ 8 → r ≠ c.word+k := fun k _ _ => by omega
    simp [TState.set,TState.adv,ne 1,ne 2,ne 3,ne 4,ne 5,ne 6,ne 7,ne 8]

/-- Functional correctness of one compiled copy on an arbitrary tape word.
The four result registers hold the bucket, the signed value in two's
complement, the prefix and the absolute value. A word without a bucket
gives bucket 16, value zero and the prefix `v` of the zero register. No
memory is read or written and every register outside the nineteen
temporaries keeps its value, including the tape word. -/
theorem run (code : Code c C) (hc : (P.env t).code = C)
    (safe : s.fault = false) (line : s.pc = c.pc)
    (word : s.regs c.word = some w) (hw : w < 2^64)
    (zero : s.regs c.zero = some v) (wf : c.Kept c.zero) :
    ∃ z, Prefix P t R M N C s c.stop z ∧
      z.regs c.bucket = some (bucketOf w) ∧
      z.regs c.value = some (Lachesis.ofInt 64 (valueOf w)) ∧
      z.regs c.lead = some (prefixOf v w) ∧
      z.regs c.abs = some (valueOf w).natAbs ∧
      ∀ r, c.Kept r → z.regs r = s.regs r := by
  obtain ⟨y,h,scn,fr,bk,vl,ld,keep⟩ := scanned (R := R) (M := M) (N := N)
    code hc safe line word zero wf
  have wd : y.regs c.word = some w := (keep _ (.inl (by omega))).trans word
  cases e : Trapdoor.bucket (bitsOf w) with
  | none =>
    have b₀ : bucketOf w = 16 := by unfold bucketOf; rw [e]; rfl
    have v₀ : valueOf w = 0 := by unfold valueOf; rw [e]; rfl
    have p₀ : prefixOf v w = v := by unfold prefixOf; rw [e]; rfl
    have h := h.jump (code.get 8 (by decide) rfl)
      (by simp [Guard.eval,TState.val,fr,far_none e])
    have h := h.alu (code.get 21 (by decide) rfl) [0] 0 rfl
      (by simp [TState.val,vl]) rfl neg_zero
    have h := h.alu (code.get 22 (by decide) rfl) [0,0] (reach 0) rfl
      (by simp [TState.val,TState.set,TState.adv,vl]) rfl
      (by rw [reach,neg_zero])
    refine ⟨_,h,?_,?_,?_,?_,?_⟩
    · simp [Site.bucket,TState.set,TState.adv,bk,b₀]
    · simp [Site.value,TState.set,TState.adv,vl,v₀,zero_eq]
    · simp [Site.lead,TState.set,TState.adv,ld,p₀]
    · have := reach_value w
      rw [v₀,zero_eq] at this
      simp [Site.abs,TState.set,TState.adv,v₀,this]
    · intro r hr
      unfold Site.Kept at hr
      have ne₁ : r ≠ c.word+18 := by omega
      have ne₂ : r ≠ c.word+19 := by omega
      simp only [TState.set,TState.adv,ne₁,ne₂,↓reduceIte]
      exact keep r (by omega)
  | some b =>
    have b₁ : bucketOf w = scan w := by unfold bucketOf; rw [e,scan_some e]; rfl
    have v₁ : Lachesis.ofInt 64 (valueOf w) = signed w := by
      rw [signed_eq hw e]
      unfold valueOf
      rw [e]
      rfl
    have p₁ : prefixOf v w = pre w := by unfold prefixOf; rw [e,pre_eq hw]; rfl
    have h := h.skip (code.get 8 (by decide) rfl)
      (by simp [Guard.eval,TState.val,fr,far_some e])
    have h := h.alu (code.get 9 (by decide) rfl) [w,17] _ rfl
      (by simp [TState.val,TState.adv,wd]) rfl rfl
    have h := h.alu (code.get 10 (by decide) rfl) [_,2097151] (off w) rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 11 (by decide) rfl) [scan w] _ rfl
      (by simp [TState.val,TState.set,TState.adv,scn]) rfl rfl
    have h := h.alu (code.get 12 (by decide) rfl) [_,off w,21,32] (mag w) rfl
      (by simp [TState.val,TState.set,TState.adv]) (mag_unspec _ _) rfl
    have h := h.alu (code.get 13 (by decide) rfl) [w,65536] _ rfl
      (by simp [TState.val,TState.set,TState.adv,wd]) rfl rfl
    have h := h.alu (code.get 14 (by decide) rfl) [_,0] (left w) rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 15 (by decide) rfl) [mag w,1] _ rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 16 (by decide) rfl) [mag w] _ rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 17 (by decide) rfl) [w,38] _ rfl
      (by simp [TState.val,TState.set,TState.adv,wd]) rfl rfl
    have h := h.alu (code.get 18 (by decide) rfl) [_,_,left w] (signed w) rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 19 (by decide) rfl) [_] (pre w) rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.mov (code.get 20 (by decide) rfl) (scan w)
      (by simp [TState.val,TState.set,TState.adv,scn])
    have h := h.alu (code.get 21 (by decide) rfl) [signed w] _ rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.get 22 (by decide) rfl) [signed w,_] (reach (signed w)) rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    refine ⟨_,h,?_,?_,?_,?_,?_⟩
    · simp [Site.bucket,TState.set,TState.adv,b₁]
    · simp [Site.value,TState.set,TState.adv,v₁]
    · simp [Site.lead,TState.set,TState.adv,p₁]
    · have := reach_value w
      rw [v₁] at this
      simp [Site.abs,TState.set,TState.adv,this]
    · intro r hr
      unfold Site.Kept at hr
      have ne : ∀ k, 1 ≤ k → k ≤ 19 → r ≠ c.word+k := fun k _ _ => by omega
      simp only [TState.set,TState.adv,ne 6,ne 7,ne 8,ne 9,ne 10,ne 11,ne 12,ne 13,ne 14,
        ne 15,ne 16,ne 17,ne 18,ne 19,Nat.one_le_ofNat,Nat.reduceLeDiff,↓reduceIte]
      exact keep r (by omega)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Candidate
