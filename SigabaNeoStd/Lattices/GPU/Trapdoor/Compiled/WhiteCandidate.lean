import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteCandidateWords

/-!
# The compiled candidate of a white proposal

`white_kernel` loads one 64-bit tape word and runs the inlined
`candidate(word[0], word[1], S/2, 0)` of `cuda/gaussian.cuh`, followed by
the absolute value that becomes the distance. The block has one forward
branch for a word without a bucket. Both paths end at the same instruction
with the three fields of the `Candidate` and the distance in fixed
registers.

The instructions that form the offset depend on the shift `sh` of the
radix. For `sh = 0` they take a field of the first word. For a larger shift
they load the second word, which lies 256 bytes after the first. Shift 11
loads only its low 32 bits and needs no mask, so that block has three
instructions instead of four. The proof covers every pair of 64-bit words
and every shift up to 30.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Candidate
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- A compiled copy starts at `pc`. Register `word` holds the loaded tape
word, register `addr` its address and register `zero` the constant written
to the prefix of a sentinel. -/
structure Site where
  pc : ℕ
  word : ℕ
  zero : ℕ
  addr : ℕ

/-- Number of instructions that form the offset. -/
def len (sh : ℕ) : ℕ := if sh = 11 then 3 else 4

theorem len_cases (sh : ℕ) : len sh = 3 ∨ len sh = 4 := by
  unfold len
  split
  · exact .inl rfl
  · exact .inr rfl

namespace Site

/-- The bucket, the signed value and the prefix of the candidate. -/
def bucket (c : Site) : ℕ := c.word+6
def value (c : Site) : ℕ := c.word+7
def lead (c : Site) : ℕ := c.word+8

/-- The absolute value of the candidate. -/
def abs (c : Site) (sh : ℕ) : ℕ := c.word+(8+len sh+6)

def stop (c : Site) (sh : ℕ) : ℕ := c.pc+(9+len sh+10)

/-- The registers that the block leaves unchanged. -/
def Kept (c : Site) (sh r : ℕ) : Prop := r < c.word+1 ∨ c.word+(8+len sh+7) < r

end Site

/-- The scan, the sentinel fields and the branch over the candidate with
a bucket. -/
def head (c : Site) (sh : ℕ) : List PInstr :=
  [(none,.alu (.cvt 32 64 false) (c.word+1) [.reg c.word]),
   (none,.alu (.and 32) (c.word+2) [.reg (c.word+1),.imm 65535]),
   (none,.alu (.brev 32) (c.word+3) [.reg (c.word+2)]),
   (none,.alu (.bfind 32 false true) (c.word+4) [.reg (c.word+3)]),
   (none,.alu (.setp .gt 32 false) (c.word+5) [.reg (c.word+4),.imm 15]),
   (none,.alu .mov (c.word+6) [.imm 16]),
   (none,.alu .mov (c.word+7) [.imm 0]),
   (none,.alu .mov (c.word+8) [.reg c.zero]),
   (some (c.word+5,true),.bra (c.pc+(9+len sh+8)))]

/-- The magnitude `b * h + offset` in register `word+8+len sh`. -/
def middle (c : Site) (sh : ℕ) : List PInstr :=
  if sh = 0 then
    [(none,.alu (.shr 64 false) (c.word+9) [.reg c.word,.imm 17]),
     (none,.alu (.and 64) (c.word+10) [.reg (c.word+9),.imm 2097151]),
     (none,.alu (.cvt 64 32 false) (c.word+11) [.reg (c.word+4)]),
     (none,.alu (.bfi 64) (c.word+12) [.reg (c.word+11),.reg (c.word+10),.imm 21,.imm 32])]
  else if sh < 11 then
    [(none,.ld .weak (.sp .global) 8 [c.word+9] (.disp c.addr 64 256)),
     (none,.alu (.and 64) (c.word+10) [.reg (c.word+9),.imm (2^(21+sh)-1)]),
     (none,.alu (.cvt 64 32 false) (c.word+11) [.reg (c.word+4)]),
     (none,.alu (.bfi 64) (c.word+12)
       [.reg (c.word+11),.reg (c.word+10),.imm (21+sh),.imm (span sh)])]
  else if sh = 11 then
    [(none,.ld .weak (.sp .global) 4 [c.word+9] (.disp c.addr 64 256)),
     (none,.alu (.cvt 64 32 false) (c.word+10) [.reg (c.word+4)]),
     (none,.alu (.bfi 64) (c.word+11) [.reg (c.word+10),.reg (c.word+9),.imm 32,.imm 32])]
  else
    [(none,.alu (.cvt 64 32 false) (c.word+9) [.reg (c.word+4)]),
     (none,.ld .weak (.sp .global) 8 [c.word+10] (.disp c.addr 64 256)),
     (none,.alu (.and 64) (c.word+11) [.reg (c.word+10),.imm (2^(21+sh)-1)]),
     (none,.alu (.bfi 64) (c.word+12)
       [.reg (c.word+9),.reg (c.word+11),.imm (21+sh),.imm (span sh)])]

/-- The side, the prefix and the distance, from the magnitude in register
`word+j`. The branch of a sentinel enters at the ninth instruction. -/
def tail (c : Site) (j : ℕ) : List PInstr :=
  [(none,.alu (.and 64) (c.word+(j+1)) [.reg c.word,.imm 65536]),
   (none,.alu (.setp .eq 64 true) (c.word+(j+2)) [.reg (c.word+(j+1)),.imm 0]),
   (none,.alu (.add 64) (c.word+(j+3)) [.reg (c.word+j),.imm 1]),
   (none,.alu (.neg 64) (c.word+(j+4)) [.reg (c.word+j)]),
   (none,.alu (.shr 64 false) (c.word+(j+5)) [.reg c.word,.imm 38]),
   (none,.alu .selp (c.word+7)
     [.reg (c.word+(j+4)),.reg (c.word+(j+3)),.reg (c.word+(j+2))]),
   (none,.alu (.cvt 32 64 false) (c.word+8) [.reg (c.word+(j+5))]),
   (none,.alu .mov (c.word+6) [.reg (c.word+4)]),
   (none,.alu (.neg 64) (c.word+(j+7)) [.reg (c.word+7)]),
   (none,.alu (.max 64 true) (c.word+(j+6)) [.reg (c.word+7),.reg (c.word+(j+7))])]

/-- The instructions of a site. The branch skips the instructions that
compute the fields of a candidate with a bucket. -/
def program (c : Site) (sh : ℕ) : List PInstr :=
  head c sh ++ (middle c sh ++ tail c (8+len sh))

/-- Every instruction of a site, with all operands and widths. -/
def Code (c : Site) (sh : ℕ) (C : List PInstr) : Prop :=
  (C.drop c.pc).take (9+len sh+10) = program c sh

variable {c : Site} {C : List PInstr} {w v e a sh : ℕ}

theorem middle_low (c : Site) (h0 : sh ≠ 0) (h1 : sh < 11) : middle c sh =
    [(none,.ld .weak (.sp .global) 8 [c.word+9] (.disp c.addr 64 256)),
     (none,.alu (.and 64) (c.word+10) [.reg (c.word+9),.imm (2^(21+sh)-1)]),
     (none,.alu (.cvt 64 32 false) (c.word+11) [.reg (c.word+4)]),
     (none,.alu (.bfi 64) (c.word+12)
       [.reg (c.word+11),.reg (c.word+10),.imm (21+sh),.imm (span sh)])] := by
  rw [middle,ite_eq_right h0,ite_eq_left h1]

theorem middle_high (c : Site) (h1 : ¬sh < 11) (h2 : sh ≠ 11) : middle c sh =
    [(none,.alu (.cvt 64 32 false) (c.word+9) [.reg (c.word+4)]),
     (none,.ld .weak (.sp .global) 8 [c.word+10] (.disp c.addr 64 256)),
     (none,.alu (.and 64) (c.word+11) [.reg (c.word+10),.imm (2^(21+sh)-1)]),
     (none,.alu (.bfi 64) (c.word+12)
       [.reg (c.word+9),.reg (c.word+11),.imm (21+sh),.imm (span sh)])] := by
  rw [middle,ite_eq_right (by omega),ite_eq_right h1,ite_eq_right h2]

theorem middle_length (c : Site) (sh : ℕ) : (middle c sh).length = len sh := by
  unfold middle len
  split_ifs <;> first | rfl | omega

theorem Code.get (h : Code c sh C) (m : ℕ) (hm : m < 9+len sh+10) {x : PInstr}
    (e : (program c sh)[m]? = some x) : C[c.pc+m]? = some x := by
  rw [← e,← h,List.getElem?_take_of_lt hm,List.getElem?_drop]

theorem Code.head (h : Code c sh C) (m : ℕ) (hm : m < 9) {x : PInstr}
    (e : (head c sh)[m]? = some x) : C[c.pc+m]? = some x := by
  refine h.get m (by omega) ?_
  rw [program,List.getElem?_append_left (by exact hm)]
  exact e

theorem Code.middle (h : Code c sh C) (m : ℕ) (hm : m < len sh) {x : PInstr}
    (e : (middle c sh)[m]? = some x) : C[c.pc+(9+m)]? = some x := by
  refine h.get (9+m) (by omega) ?_
  rw [program,List.getElem?_append_right (by exact Nat.le_add_right 9 m),
    List.getElem?_append_left (by rw [middle_length]; exact (by
      change 9+m-9 < len sh
      omega))]
  rw [← e]
  congr 1
  change 9+m-9 = m
  omega

theorem Code.tail (h : Code c sh C) (m : ℕ) (hm : m < 10) {x : PInstr}
    (e : (tail c (8+len sh))[m]? = some x) : C[c.pc+(9+len sh+m)]? = some x := by
  refine h.get (9+len sh+m) (by omega) ?_
  rw [program,List.getElem?_append_right (by
      change 9 ≤ 9+len sh+m
      omega),
    List.getElem?_append_right (by
      rw [middle_length]
      change len sh ≤ 9+len sh+m-9
      omega)]
  rw [← e,middle_length]
  congr 1
  change 9+len sh+m-9-len sh = m
  omega

/-! ## The block -/

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem} {s y : Thread}

theorem zero_eq : Lachesis.ofInt 64 0 = 0 := by simp [Lachesis.ofInt]

theorem neg_zero : (AluOp.neg 64).apply [0] = 0 := zero_eq

/-- The scan, the sentinel fields and the branch predicate. -/
theorem scanned (code : Code c sh C) (hc : (P.env t).code = C)
    (safe : s.fault = false) (line : s.pc = c.pc)
    (word : s.regs c.word = some w) (zero : s.regs c.zero = some v) (wf : c.Kept sh c.zero) :
    ∃ y, Prefix P t R M N C s (c.pc+8) y ∧ y.regs (c.word+4) = some (scan w) ∧
      y.regs (c.word+5) = some (far w) ∧ y.regs (c.word+6) = some 16 ∧
      y.regs (c.word+7) = some 0 ∧ y.regs (c.word+8) = some v ∧
      ∀ r, (r < c.word+1 ∨ c.word+8 < r) → y.regs r = s.regs r := by
  have z₀ : ∀ k, 1 ≤ k → k ≤ 18 → c.zero ≠ c.word+k := fun k _ _ => by
    have := len_cases sh
    unfold Site.Kept at wf
    omega
  have h := Prefix.start (R := R) (M := M) (N := N) hc safe line
  have h := h.alu (code.head 0 (by decide) rfl) [w] _ rfl (by simp [TState.val,word]) rfl rfl
  have h := h.alu (code.head 1 (by decide) rfl) [_,65535] (low w) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl rfl
  have h := h.alu (code.head 2 (by decide) rfl) [low w] _ rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl rfl
  have h := h.alu (code.head 3 (by decide) rfl) [_] (scan w) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl rfl
  have h := h.alu (code.head 4 (by decide) rfl) [scan w,15] (far w) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl rfl
  have h := h.mov (code.head 5 (by decide) rfl) 16 rfl
  have h := h.mov (code.head 6 (by decide) rfl) 0 rfl
  have h := h.mov (code.head 7 (by decide) rfl) v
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

/-- The second tape word as the offset instructions load it: all eight
bytes, or the low four for shift 11. -/
def loaded (sh e : ℕ) : ℕ := if sh = 11 then e % 2^32 else e

/-- Number of bytes of that load. -/
def loadWidth (sh : ℕ) : ℕ := if sh = 11 then 4 else 8

/-- The offset instructions leave the magnitude of a candidate with a
bucket. A shift above zero reads the second tape word. -/
theorem offset (code : Code c sh C) (hs : sh ≤ 30) (h : Prefix P t R M N C s (c.pc+9) y)
    (wd : y.regs c.word = some w) (scn : y.regs (c.word+4) = some (scan w))
    (ad : sh ≠ 0 → y.regs c.addr = some a) (low : c.addr < c.word+1)
    (ld : sh ≠ 0 → Load (P.env t) R M (.sp .global) (loadWidth sh)
      (Lachesis.ofInt 64 ((a : ℤ)+256)) (loaded sh e)) :
    ∃ x, Prefix P t R M N C s (c.pc+(9+len sh)) x ∧
      x.regs (c.word+(8+len sh)) = some (mag sh e w) ∧
      ∀ r, (r < c.word+9 ∨ c.word+(8+len sh) < r) → x.regs r = y.regs r := by
  have fit := span_fit hs
  have a₀ : ∀ k, 9 ≤ k → c.addr ≠ c.word+k := fun k _ => by omega
  by_cases h0 : sh = 0
  · subst h0
    have h := h.alu (code.middle 0 (by decide) rfl) [w,17] _ rfl
      (by simp [TState.val,wd]) rfl rfl
    have h := h.alu (code.middle 1 (by decide) rfl) [(AluOp.shr 64 false).apply [w,17],2097151]
      (field 0 (raw 0 e w)) rfl (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (code.middle 2 (by decide) rfl) [scan w] _ rfl
      (by simp [TState.val,TState.set,TState.adv,scn]) rfl rfl
    have h := h.alu (code.middle 3 (by decide) rfl)
      [(AluOp.cvt 64 32 false).apply [scan w],field 0 (raw 0 e w),21,32] (mag 0 e w) rfl
      (by simp [TState.val,TState.set,TState.adv]) (insert_unspec _ _ (by decide) (by decide)) rfl
    refine ⟨_,h,by simp [TState.set,TState.adv,len],fun r hr => ?_⟩
    have ne : ∀ k, 9 ≤ k → k ≤ 12 → r ≠ c.word+k := fun k _ _ => by
      have : len 0 = 4 := rfl
      omega
    simp [TState.set,TState.adv,ne 9,ne 10,ne 11,ne 12]
  have rw₀ : raw sh e w = e := by rw [raw,ite_eq_right h0]
  have mem := ld h0
  have adr := ad h0
  have reada : ∀ {z : Thread}, z.regs c.addr = some a →
      z.val (P.env t) (.disp c.addr 64 256) = some (Lachesis.ofInt 64 ((a : ℤ)+256)) := by
    intro z hz
    simp [TState.val,hz]
  by_cases h1 : sh < 11
  · have mid := middle_low c h0 h1
    have ln : len sh = 4 := by rw [len,ite_eq_right (by omega)]
    have ew : loaded sh e = e := by rw [loaded,ite_eq_right (by omega)]
    rw [loadWidth,ite_eq_right (by omega),ew] at mem
    have h := h.load (code.middle 0 (by omega) (by rw [mid]; rfl)) mem (reada adr)
    have h := h.alu (code.middle 1 (by omega) (by rw [mid]; rfl)) [e,2^(21+sh)-1]
      (field sh (raw sh e w)) rfl (by simp [TState.val,TState.set,TState.adv]) rfl (by rw [rw₀]; rfl)
    have h := h.alu (code.middle 2 (by omega) (by rw [mid]; rfl)) [scan w] _ rfl
      (by simp [TState.val,TState.set,TState.adv,scn]) rfl rfl
    have h := h.alu (code.middle 3 (by omega) (by rw [mid]; rfl))
      [(AluOp.cvt 64 32 false).apply [scan w],field sh (raw sh e w),21+sh,span sh] (mag sh e w) rfl
      (by simp [TState.val,TState.set,TState.adv]) (mag_unspec hs _ _) rfl
    rw [ln]
    refine ⟨_,h,by simp [TState.set,TState.adv],fun r hr => ?_⟩
    have ne : ∀ k, 9 ≤ k → k ≤ 12 → r ≠ c.word+k := fun k _ _ => by omega
    simp [TState.set,TState.adv,ne 9,ne 10,ne 11,ne 12]
  by_cases h2 : sh = 11
  · subst h2
    have mem : Load (P.env t) R M (.sp .global) 4 (Lachesis.ofInt 64 ((a : ℤ)+256))
        (e % 2^32) := mem
    have h := h.load (code.middle 0 (by decide) rfl) mem (reada adr)
    have h := h.alu (code.middle 1 (by decide) rfl) [scan w] _ rfl
      (by simp [TState.val,TState.set,TState.adv,scn]) rfl rfl
    have h := h.alu (code.middle 2 (by decide) rfl)
      [(AluOp.cvt 64 32 false).apply [scan w],e % 2^32,32,32] (mag 11 e w) rfl
      (by simp [TState.val,TState.set,TState.adv])
      (insert_unspec _ _ (by decide) (by decide)) (by
        unfold mag
        rw [rw₀,field_narrow]
        rfl)
    refine ⟨_,h,by simp [TState.set,TState.adv,len],fun r hr => ?_⟩
    have ne : ∀ k, 9 ≤ k → k ≤ 11 → r ≠ c.word+k := fun k _ _ => by
      have : len 11 = 3 := rfl
      omega
    simp [TState.set,TState.adv,ne 9,ne 10,ne 11]
  · have mid := middle_high c h1 h2
    have ln : len sh = 4 := by rw [len,ite_eq_right h2]
    have ew : loaded sh e = e := by rw [loaded,ite_eq_right h2]
    rw [loadWidth,ite_eq_right h2,ew] at mem
    have h := h.alu (code.middle 0 (by omega) (by rw [mid]; rfl)) [scan w] _ rfl
      (by simp [TState.val,scn]) rfl rfl
    have h := h.load (code.middle 1 (by omega) (by rw [mid]; rfl)) mem
      (reada (by simp [TState.set,TState.adv,adr,a₀ 9]))
    have h := h.alu (code.middle 2 (by omega) (by rw [mid]; rfl)) [e,2^(21+sh)-1]
      (field sh (raw sh e w)) rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl (by rw [rw₀]; rfl)
    have h := h.alu (code.middle 3 (by omega) (by rw [mid]; rfl))
      [(AluOp.cvt 64 32 false).apply [scan w],field sh (raw sh e w),21+sh,span sh] (mag sh e w) rfl
      (by simp [TState.val,TState.set,TState.adv]) (mag_unspec hs _ _) rfl
    rw [ln]
    refine ⟨_,h,by simp [TState.set,TState.adv],fun r hr => ?_⟩
    have ne : ∀ k, 9 ≤ k → k ≤ 12 → r ≠ c.word+k := fun k _ _ => by omega
    simp [TState.set,TState.adv,ne 9,ne 10,ne 11,ne 12]

variable {j q g x₀ : ℕ} {x : Thread}

/-- The two instructions that a sentinel still runs. -/
theorem closing (hj : j = 11 ∨ j = 12)
    (tl : ∀ i u, (tail c j)[i]? = some u → C[q+i]? = some u)
    (h : Prefix P t R M N C s (q+8) x) (vl : x.regs (c.word+7) = some 0) :
    ∃ z, Prefix P t R M N C s (q+10) z ∧ z.regs (c.word+(j+6)) = some 0 ∧
      ∀ r, r ≠ c.word+(j+6) → r ≠ c.word+(j+7) → z.regs r = x.regs r := by
  have h := h.alu (tl 8 _ rfl) [0] 0 rfl (by simp [TState.val,vl]) rfl neg_zero
  have h := h.alu (tl 9 _ rfl) [0,0] 0 rfl
    (by rcases hj with rfl | rfl <;> simp [TState.val,TState.set,TState.adv,vl]) rfl
    (by
      change reach 0 = 0
      have := reach_eq (z := 0) (by decide)
      rwa [zero_eq] at this)
  refine ⟨_,h,by simp [TState.set,TState.adv],fun r n₁ n₂ => ?_⟩
  simp [TState.set,TState.adv,n₁,n₂]

/-- The ten instructions after the magnitude `g` of a candidate with a
bucket. -/
theorem fields (hj : j = 11 ∨ j = 12)
    (tl : ∀ i u, (tail c j)[i]? = some u → C[q+i]? = some u)
    (h : Prefix P t R M N C s q x) (wd : x.regs c.word = some w)
    (scn : x.regs (c.word+4) = some x₀) (mg : x.regs (c.word+j) = some g) :
    ∃ z, Prefix P t R M N C s (q+10) z ∧ z.regs (c.word+6) = some x₀ ∧
      z.regs (c.word+7) = some (AluOp.selp.apply
        [(AluOp.neg 64).apply [g],(AluOp.add 64).apply [g,1],left w]) ∧
      z.regs (c.word+8) = some (pre w) ∧
      z.regs (c.word+(j+6)) = some (reach (AluOp.selp.apply
        [(AluOp.neg 64).apply [g],(AluOp.add 64).apply [g,1],left w])) ∧
      ∀ r, (r < c.word+6 ∨ c.word+(j+7) < r) → z.regs r = x.regs r := by
  rcases hj with rfl | rfl
  all_goals
    have h := h.alu (tl 0 _ rfl) [w,65536] _ rfl (by simp [TState.val,wd]) rfl rfl
    have h := h.alu (tl 1 _ rfl) [(AluOp.and 64).apply [w,65536],0] (left w) rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (tl 2 _ rfl) [g,1] _ rfl
      (by simp [TState.val,TState.set,TState.adv,mg]) rfl rfl
    have h := h.alu (tl 3 _ rfl) [g] _ rfl
      (by simp [TState.val,TState.set,TState.adv,mg]) rfl rfl
    have h := h.alu (tl 4 _ rfl) [w,38] _ rfl
      (by simp [TState.val,TState.set,TState.adv,wd]) rfl rfl
    have h := h.alu (tl 5 _ rfl) [(AluOp.neg 64).apply [g],(AluOp.add 64).apply [g,1],left w]
      (AluOp.selp.apply [(AluOp.neg 64).apply [g],(AluOp.add 64).apply [g,1],left w]) rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (tl 6 _ rfl) [(AluOp.shr 64 false).apply [w,38]] (pre w) rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.mov (tl 7 _ rfl) x₀
      (by simp [TState.val,TState.set,TState.adv,scn])
    have h := h.alu (tl 8 _ rfl)
      [AluOp.selp.apply [(AluOp.neg 64).apply [g],(AluOp.add 64).apply [g,1],left w]] _ rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have h := h.alu (tl 9 _ rfl)
      [AluOp.selp.apply [(AluOp.neg 64).apply [g],(AluOp.add 64).apply [g,1],left w],
        (AluOp.neg 64).apply
          [AluOp.selp.apply [(AluOp.neg 64).apply [g],(AluOp.add 64).apply [g,1],left w]]] _ rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    refine ⟨_,h,?_,?_,?_,?_,?_⟩
    · simp [TState.set,TState.adv]
    · simp [TState.set,TState.adv]
    · simp [TState.set,TState.adv]
    · simp [TState.set,TState.adv,reach]
    · intro r hr
      have ne : ∀ k, 6 ≤ k → k ≤ 18 → r ≠ c.word+k := fun k _ _ => by omega
      first
        | have top : r ≠ c.word+19 := by omega
          simp [TState.set,TState.adv,ne 6,ne 7,ne 8,ne 13,ne 14,ne 15,ne 16,ne 17,ne 18,top]
        | simp [TState.set,TState.adv,ne 6,ne 7,ne 8,ne 12,ne 13,ne 14,ne 15,ne 16,ne 17,ne 18]

/-- Functional correctness of one compiled copy on arbitrary tape words.
The four result registers hold the bucket, the signed value in two's
complement, the prefix and the absolute value. A word without a bucket
gives bucket 16, value zero and the prefix `v` of the zero register. The
only memory access is the load of the second word for a shift above zero.
Every register outside the temporaries keeps its value, including the tape
word and its address. -/
theorem run (code : Code c sh C) (hs : sh ≤ 30) (hc : (P.env t).code = C)
    (safe : s.fault = false) (line : s.pc = c.pc)
    (word : s.regs c.word = some w) (hw : w < 2^64)
    (zero : s.regs c.zero = some v) (wf : c.Kept sh c.zero)
    (ad : sh ≠ 0 → s.regs c.addr = some a) (low : c.addr < c.word+1)
    (ld : sh ≠ 0 → Load (P.env t) R M (.sp .global) (loadWidth sh)
      (Lachesis.ofInt 64 ((a : ℤ)+256)) (loaded sh e)) :
    ∃ z, Prefix P t R M N C s (c.stop sh) z ∧
      z.regs c.bucket = some (bucketOf w) ∧
      z.regs c.value = some (Lachesis.ofInt 64 (valueOf sh e w)) ∧
      z.regs c.lead = some (prefixOf v w) ∧
      z.regs (c.abs sh) = some (valueOf sh e w).natAbs ∧
      ∀ r, c.Kept sh r → z.regs r = s.regs r := by
  obtain ⟨y,h,scn,fr,bk,vl,ld',keep⟩ := scanned (R := R) (M := M) (N := N)
    code hc safe line word zero wf
  have wd : y.regs c.word = some w := (keep _ (.inl (by omega))).trans word
  have ya : sh ≠ 0 → y.regs c.addr = some a := fun n => (keep _ (.inl low)).trans (ad n)
  have hj : 8+len sh = 11 ∨ 8+len sh = 12 := by
    rcases len_cases sh with e | e <;> rw [e] <;> decide
  have tl : ∀ i u, (tail c (8+len sh))[i]? = some u → C[c.pc+(9+len sh)+i]? = some u := by
    intro i u hu
    have lt : i < 10 := by
      by_contra n
      have : (tail c (8+len sh)).length ≤ i := by
        change 10 ≤ i
        omega
      rw [List.getElem?_eq_none this] at hu
      cases hu
    rw [Nat.add_assoc]
    exact code.tail i lt hu
  cases eb : Trapdoor.bucket (bitsOf w) with
  | none =>
    have b₀ : bucketOf w = 16 := by unfold bucketOf; rw [eb]; rfl
    have v₀ : valueOf sh e w = 0 := by unfold valueOf; rw [eb]; rfl
    have p₀ : prefixOf v w = v := by unfold prefixOf; rw [eb]; rfl
    have h := h.jump (code.head 8 (by decide) rfl)
      (by simp [Guard.eval,TState.val,fr,far_none eb])
    rw [show c.pc+(9+len sh+8) = c.pc+(9+len sh)+8 by omega] at h
    obtain ⟨z,h,ab,same⟩ := closing hj tl h vl
    have out : ∀ r, c.word+(8+len sh+6) ≠ r → c.word+(8+len sh+7) ≠ r → z.regs r = y.regs r :=
      fun r n₁ n₂ => same r (Ne.symm n₁) (Ne.symm n₂)
    refine ⟨z,by rw [Site.stop,show c.pc+(9+len sh+10) = c.pc+(9+len sh)+10 by omega]; exact h,
      ?_,?_,?_,?_,?_⟩
    · rw [Site.bucket,out _ (by omega) (by omega),bk,b₀]
    · rw [Site.value,out _ (by omega) (by omega),vl,v₀,zero_eq]
    · rw [Site.lead,out _ (by omega) (by omega),ld',p₀]
    · rw [Site.abs,ab,v₀]
      rfl
    · intro r hr
      unfold Site.Kept at hr
      rw [out _ (by omega) (by omega)]
      exact keep r (by omega)
  | some b =>
    have b₁ : bucketOf w = scan w := by unfold bucketOf; rw [eb,scan_some eb]; rfl
    have v₁ : Lachesis.ofInt 64 (valueOf sh e w) = signed sh e w := by
      rw [signed_eq hs hw eb]
      unfold valueOf
      rw [eb]
      rfl
    have p₁ : prefixOf v w = pre w := by unfold prefixOf; rw [eb,pre_eq hw]; rfl
    have h := h.skip (code.head 8 (by decide) rfl)
      (by simp [Guard.eval,TState.val,fr,far_some eb])
    have ywd : y.adv.regs c.word = some w := wd
    have yscn : y.adv.regs (c.word+4) = some (scan w) := scn
    have yad : sh ≠ 0 → y.adv.regs c.addr = some a := ya
    obtain ⟨x,h,mg,same⟩ := offset (e := e) code hs h ywd yscn yad low ld
    have xwd : x.regs c.word = some w := (same _ (.inl (by omega))).trans wd
    have xscn : x.regs (c.word+4) = some (scan w) := (same _ (.inl (by omega))).trans scn
    obtain ⟨z,h,bk',vl',pr',ab',frame⟩ := fields hj tl h xwd xscn mg
    refine ⟨z,by rw [Site.stop,show c.pc+(9+len sh+10) = c.pc+(9+len sh)+10 by omega]; exact h,
      ?_,?_,?_,?_,?_⟩
    · rw [Site.bucket,bk',b₁]
    · rw [Site.value,vl',v₁]
      rfl
    · rw [Site.lead,pr',p₁]
    · have := reach_value hs e w
      rw [v₁] at this
      rw [Site.abs,ab']
      exact congrArg some this
    · intro r hr
      unfold Site.Kept at hr
      have := len_cases sh
      rw [frame r (by omega),same r (by omega)]
      exact keep r (by omega)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Candidate
