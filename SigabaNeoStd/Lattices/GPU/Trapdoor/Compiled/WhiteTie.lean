import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Ballots
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffALU
import SigabaNeoStd.GPU.PTX.Block.Prefix

/-!
# The tie triple of one lane after the ballot of `white_kernel`

Nineteen instructions follow the vote. The lane counts the tied lanes of its warp and leaves
through the capacity exit when they do not fit into the 24 triples. A lane that is not tied
leaves with its acceptance flag. A tied lane ranks itself among the earlier tied lanes and
loads its three tape words.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Tie
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 2250000

/-- The population count of the low 32 bits. -/
def count (x : ℕ) : ℕ := (AluOp.popc 32).apply [x]

theorem count_le (x : ℕ) : count x ≤ 32 :=
  (List.length_filter_le _ _).trans (by rw [List.length_range])

theorem count_and_le (x y : ℕ) : count (x &&& y) ≤ count x := by
  refine (List.monotone_filter_right _ fun i h => ?_).length_le
  rw [Nat.testBit_and,Bool.and_eq_true] at h
  exact h.1

/-- Tape index of the first word of the triple of a tied lane. `slot` is the index of the
first triple of the warp, `used` the triples of earlier rounds and `low` the earlier lanes. -/
def triple (slot used mask low : ℕ) : ℕ := slot + 3*(used + count (mask &&& low))

/-- With the ballot of the warp and the bits below lane `a`, the triple is the one that
`Lanes.tieWord` assigns to the rank of the lane. A warp owns 24 rounds of `pw` rows of
32 proposal words, followed by 24 triples. -/
theorem triple_word (pw : ℕ) (i : Offers) (warp used a j : ℕ) :
    triple (warp*(pw*32*24+3*24)+pw*32*24) used (voteOf .ballot i) (2^a-1) + j =
      Lanes.tieWord pw warp (used + Lanes.rank i a) j := by
  unfold triple Lanes.tieWord
  rfl

/-- `mask`, `low`, `used`, `code`, `slot` and `tape` are the input registers, `temp` is the
first of seventeen result registers, and `cap` and `next` are the two exits. -/
structure Site where
  pc : ℕ
  mask : ℕ
  low : ℕ
  used : ℕ
  code : ℕ
  slot : ℕ
  tape : ℕ
  temp : ℕ
  cap : ℕ
  next : ℕ

structure Code (c : Site) (C : List PInstr) : Prop where
  maskLow : c.mask < c.temp
  lowLow : c.low < c.temp
  usedLow : c.used < c.temp
  codeLow : c.code < c.temp
  slotLow : c.slot < c.temp
  tapeLow : c.tape < c.temp
  total : C[c.pc]? = some (none,.alu (.popc 32) c.temp [.reg c.mask])
  sum : C[c.pc+1]? = some (none,.alu (.add 32) (c.temp+1) [.reg c.temp,.reg c.used])
  exceed : C[c.pc+2]? =
    some (none,.alu (.setp .gt 32 false) (c.temp+2) [.reg (c.temp+1),.imm 24])
  full : C[c.pc+3]? = some (some (c.temp+2,true),.bra c.cap)
  other : C[c.pc+4]? = some (none,.alu (.setp .ne 32 true) (c.temp+3) [.reg c.code,.imm 2])
  accept : C[c.pc+5]? = some (none,.alu (.setp .eq 32 true) (c.temp+4) [.reg c.code,.imm 1])
  flag : C[c.pc+6]? = some (none,.alu .selp (c.temp+5) [.imm 1,.imm 0,.reg (c.temp+4)])
  leave : C[c.pc+7]? = some (some (c.temp+3,true),.bra c.next)
  earlier : C[c.pc+8]? = some (none,.alu (.and 32) (c.temp+6) [.reg c.mask,.reg c.low])
  rank : C[c.pc+9]? = some (none,.alu (.popc 32) (c.temp+7) [.reg (c.temp+6)])
  index : C[c.pc+10]? = some (none,.alu (.add 32) (c.temp+8) [.reg (c.temp+7),.reg c.used])
  thrice : C[c.pc+11]? = some (none,.alu (.mulLo 32) (c.temp+9) [.reg (c.temp+8),.imm 3])
  widen : C[c.pc+12]? = some (none,.alu (.cvt 64 32 false) (c.temp+10) [.reg (c.temp+9)])
  word : C[c.pc+13]? = some (none,.alu (.add 64) (c.temp+11) [.reg c.slot,.reg (c.temp+10)])
  bytes : C[c.pc+14]? = some (none,.alu (.shl 64) (c.temp+12) [.reg (c.temp+11),.imm 3])
  addr : C[c.pc+15]? = some (none,.alu (.add 64) (c.temp+13) [.reg c.tape,.reg (c.temp+12)])
  load0 : C[c.pc+16]? =
    some (none,.ld .weak (.sp .global) 8 [c.temp+14] (.disp (c.temp+13) 64 0))
  load1 : C[c.pc+17]? =
    some (none,.ld .weak (.sp .global) 8 [c.temp+15] (.disp (c.temp+13) 64 8))
  load2 : C[c.pc+18]? =
    some (none,.ld .weak (.sp .global) 8 [c.temp+16] (.disp (c.temp+13) 64 16))

/-- Every register outside the seventeen result registers is unchanged. -/
def Frame (c : Site) (s z : Thread) : Prop :=
  ∀ r, (r < c.temp ∨ c.temp+17 ≤ r) → z.regs r = s.regs r

/-- `m` is the ballot, `l` the bits of the earlier lanes, `u` the triples used by earlier
rounds, `k` the proposal code, `q` the index of the first triple of the warp and `b` the
address of the tape. -/
structure Start (c : Site) (s : Thread) (m l u k q b : ℕ) : Prop where
  safe : s.fault = false
  line : s.pc = c.pc
  mask : s.regs c.mask = some m
  low : s.regs c.low = some l
  used : s.regs c.used = some u
  code : s.regs c.code = some k
  slot : s.regs c.slot = some q
  tape : s.regs c.tape = some b
  maskFits : m < 2^32
  usedFits : u ≤ 24
  codeFits : k < 2^32
  /-- On the load path this lane has a triple within the warp's reserve. -/
  tapeFits : u + count m ≤ 24 → k = 2 → b + 8*(triple q u m l + 3) ≤ 2^64

/-- The three exits. `w` gives the three tape words of the triple. -/
inductive Result (c : Site) (z : Thread) (m l u k : ℕ) (w : ℕ → ℕ) : Prop
  | cap (high : 24 < u + count m) (pc : z.pc = c.cap)
  | plain (fit : u + count m ≤ 24) (ne : k ≠ 2) (pc : z.pc = c.next)
      (used : z.regs (c.temp+1) = some (u + count m))
      (flag : z.regs (c.temp+5) = some (if k = 1 then 1 else 0))
  | tie (fit : u + count m ≤ 24) (eq : k = 2) (pc : z.pc = c.pc+19)
      (used : z.regs (c.temp+1) = some (u + count m))
      (words : ∀ j < 3, z.regs (c.temp+14+j) = some (w j))

theorem gt24 {x : ℕ} (hx : x < 2^32) :
    (AluOp.setp .gt 32 false).apply [x,24] = if 24 < x then 1 else 0 := by
  change (if Cmp.gt.on 32 false x 24 then 1 else 0) = _
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt hx,
    decide_eq_true_eq,Int.ofNat_lt]
  rfl

theorem toInt_inj {x y : ℕ} (hx : x < 2^32) (hy : y < 2^32) :
    Lachesis.toInt 32 x = Lachesis.toInt 32 y ↔ x = y := by
  unfold Lachesis.toInt
  rw [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  constructor
  · intro h
    split at h <;> split at h <;> omega
  · rintro rfl
    rfl

theorem ne2 {k : ℕ} (hk : k < 2^32) :
    (AluOp.setp .ne 32 true).apply [k,2] = if k = 2 then 0 else 1 := by
  change (if Cmp.ne.on 32 true k 2 then 1 else 0) = _
  simp only [Cmp.on,Cmp.test,ite_true,bne_iff_ne,ne_eq,toInt_inj hk (by decide : 2 < 2^32)]
  split_ifs <;> simp_all

theorem eq1 {k : ℕ} (hk : k < 2^32) :
    (AluOp.setp .eq 32 true).apply [k,1] = if k = 1 then 1 else 0 := by
  change (if Cmp.eq.on 32 true k 1 then 1 else 0) = _
  simp only [Cmp.on,Cmp.test,ite_true,beq_iff_eq,toInt_inj hk (by decide : 1 < 2^32)]

theorem address {a d : ℕ} (h : a+d < 2^64) :
    Lachesis.ofInt 64 ((a : ℤ) + ((d : ℕ) : ℤ)) = a+d := by
  unfold Lachesis.ofInt
  omega

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem}
  {s : Thread} {c : Site} {C : List PInstr} {m l u k q b : ℕ} {w : ℕ → ℕ}

/-- Instructions `pc` to `pc+18`. The loads are needed only on the tied path. -/
theorem run (code : Code c C) (hc : (P.env t).code = C) (h : Start c s m l u k q b)
    (loads : u + count m ≤ 24 → k = 2 → ∀ j < 3,
      Load (P.env t) R M (.sp .global) 8 (b + 8*triple q u m l + 8*j) (w j)) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ Frame c s z ∧ Result c z m l u k w := by
  have a₁ := code.maskLow
  have a₂ := code.lowLow
  have a₃ := code.usedLow
  have a₄ := code.codeLow
  have a₅ := code.slotLow
  have a₆ := code.tapeLow
  have tot := count_le m
  have h₀ := Prefix.start (R := R) (M := M) (N := N) hc h.safe h.line
  have h₁ := h₀.alu code.total [m] (count m) rfl (by simp [TState.val,h.mask]) rfl rfl
  have h₂ := h₁.alu code.sum [count m,u] (u + count m) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.used ≠ c.temp by omega,h.used]) rfl
    (by
      have := h.usedFits
      change (count m + u) % 2^32 = _
      omega)
  have h₃ := h₂.alu code.exceed [u + count m,24] (if 24 < u + count m then 1 else 0) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl
    (gt24 (by have := h.usedFits; omega))
  by_cases fit : u + count m ≤ 24
  swap
  · refine ⟨_,(h₃.jump code.full (by simp [Guard.eval,TState.val,TState.set,TState.adv,
      show 24 < u + count m by omega])).path,h₃.safe,?_,.cap (by omega) rfl⟩
    intro r hr
    simp [TState.set,TState.adv,show r ≠ c.temp by omega,show r ≠ c.temp+1 by omega,
      show r ≠ c.temp+2 by omega]
  have h₄ := h₃.skip code.full (by simp [Guard.eval,TState.val,TState.set,TState.adv,
    show ¬24 < u + count m by omega])
  have h₅ := h₄.alu code.other [k,2] (if k = 2 then 0 else 1) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.code ≠ c.temp by omega,
      show c.code ≠ c.temp+1 by omega,show c.code ≠ c.temp+2 by omega,h.code]) rfl
    (ne2 h.codeFits)
  have h₆ := h₅.alu code.accept [k,1] (if k = 1 then 1 else 0) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.code ≠ c.temp by omega,
      show c.code ≠ c.temp+1 by omega,show c.code ≠ c.temp+2 by omega,
      show c.code ≠ c.temp+3 by omega,h.code]) rfl
    (eq1 h.codeFits)
  have h₇ := h₆.alu code.flag [1,0,if k = 1 then 1 else 0] (if k = 1 then 1 else 0) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl
    (by
      change (if (if k = 1 then 1 else 0) = 0 then 0 else 1) = _
      split_ifs <;> simp_all)
  by_cases tied : k = 2
  swap
  · refine ⟨_,(h₇.jump code.leave (by simp [Guard.eval,TState.val,TState.set,TState.adv,
      tied])).path,h₇.safe,?_,.plain fit tied rfl ?_ ?_⟩
    · intro r hr
      simp [TState.set,TState.adv,show r ≠ c.temp by omega,show r ≠ c.temp+1 by omega,
        show r ≠ c.temp+2 by omega,show r ≠ c.temp+3 by omega,show r ≠ c.temp+4 by omega,
        show r ≠ c.temp+5 by omega]
    · simp [TState.set,TState.adv]
    · simp [TState.set,TState.adv]
  have h₈ := h₇.skip code.leave (by simp [Guard.eval,TState.val,TState.set,TState.adv,tied])
  have rk := count_and_le m l
  have h₉ := h₈.alu code.earlier [m,l] (m &&& l) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.mask ≠ c.temp by omega,
      show c.mask ≠ c.temp+1 by omega,show c.mask ≠ c.temp+2 by omega,
      show c.mask ≠ c.temp+3 by omega,show c.mask ≠ c.temp+4 by omega,
      show c.mask ≠ c.temp+5 by omega,show c.low ≠ c.temp by omega,
      show c.low ≠ c.temp+1 by omega,show c.low ≠ c.temp+2 by omega,
      show c.low ≠ c.temp+3 by omega,show c.low ≠ c.temp+4 by omega,
      show c.low ≠ c.temp+5 by omega,h.mask,h.low]) rfl
    (Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left h.maskFits))
  have h₁₀ := h₉.alu code.rank [m &&& l] (count (m &&& l)) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl rfl
  have h₁₁ := h₁₀.alu code.index [count (m &&& l),u] (u + count (m &&& l)) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.used ≠ c.temp by omega,
      show c.used ≠ c.temp+1 by omega,show c.used ≠ c.temp+2 by omega,
      show c.used ≠ c.temp+3 by omega,show c.used ≠ c.temp+4 by omega,
      show c.used ≠ c.temp+5 by omega,show c.used ≠ c.temp+6 by omega,
      show c.used ≠ c.temp+7 by omega,h.used]) rfl
    (by
      change (count (m &&& l) + u) % 2^32 = _
      omega)
  have h₁₂ := h₁₁.alu code.thrice [u + count (m &&& l),3] (3*(u + count (m &&& l))) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl
    (by
      change ((u + count (m &&& l)) * 3) % 2^32 = _
      omega)
  have h₁₃ := h₁₂.alu code.widen [3*(u + count (m &&& l))] (3*(u + count (m &&& l))) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl
    (Cutoff.cvt_u64_u32 (by omega))
  have tf := h.tapeFits fit tied
  have space : b + 8*(q + 3*(u + count (m &&& l)) + 3) ≤ 2^64 := tf
  have h₁₄ := h₁₃.alu code.word [q,3*(u + count (m &&& l))] (triple q u m l) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.slot ≠ c.temp by omega,
      show c.slot ≠ c.temp+1 by omega,show c.slot ≠ c.temp+2 by omega,
      show c.slot ≠ c.temp+3 by omega,show c.slot ≠ c.temp+4 by omega,
      show c.slot ≠ c.temp+5 by omega,show c.slot ≠ c.temp+6 by omega,
      show c.slot ≠ c.temp+7 by omega,show c.slot ≠ c.temp+8 by omega,
      show c.slot ≠ c.temp+9 by omega,show c.slot ≠ c.temp+10 by omega,h.slot]) rfl
    (by
      change (q + 3*(u + count (m &&& l))) % 2^64 = _
      unfold triple
      omega)
  have tl : triple q u m l ≤ q + 3*24 := by
    unfold triple
    omega
  have h₁₅ := h₁₄.alu code.bytes [triple q u m l,3] (8*triple q u m l) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl
    (by
      change (triple q u m l <<< Nat.min (3 % 2^32) 64) % 2^64 = _
      rw [show Nat.min (3 % 2^32) 64 = 3 by decide,Nat.shiftLeft_eq]
      omega)
  have h₁₆ := h₁₅.alu code.addr [b,8*triple q u m l] (b + 8*triple q u m l) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.tape ≠ c.temp by omega,
      show c.tape ≠ c.temp+1 by omega,show c.tape ≠ c.temp+2 by omega,
      show c.tape ≠ c.temp+3 by omega,show c.tape ≠ c.temp+4 by omega,
      show c.tape ≠ c.temp+5 by omega,show c.tape ≠ c.temp+6 by omega,
      show c.tape ≠ c.temp+7 by omega,show c.tape ≠ c.temp+8 by omega,
      show c.tape ≠ c.temp+9 by omega,show c.tape ≠ c.temp+10 by omega,
      show c.tape ≠ c.temp+11 by omega,show c.tape ≠ c.temp+12 by omega,h.tape]) rfl
    (by
      change (b + 8*triple q u m l) % 2^64 = _
      omega)
  have ld := loads fit tied
  have h₁₇ := h₁₆.load code.load0 (ld 0 (by decide)) (by
    have e := address (a := b + 8*triple q u m l) (d := 8*0) (by omega)
    simp only [TState.val,TState.set,TState.adv,ite_true]
    simpa using e)
  have h₁₈ := h₁₇.load code.load1 (ld 1 (by decide)) (by
    have e := address (a := b + 8*triple q u m l) (d := 8*1) (by omega)
    simp only [TState.val,TState.set,TState.adv,show c.temp+13 ≠ c.temp+14 by omega,
      ite_true,ite_false]
    simpa using e)
  have h₁₉ := h₁₈.load code.load2 (ld 2 (by decide)) (by
    have e := address (a := b + 8*triple q u m l) (d := 8*2) (by omega)
    simp only [TState.val,TState.set,TState.adv,show c.temp+13 ≠ c.temp+14 by omega,
      show c.temp+13 ≠ c.temp+15 by omega,ite_true,ite_false]
    simpa using e)
  refine ⟨_,h₁₉.path,h₁₉.safe,?_,.tie fit tied ?_ ?_ ?_⟩
  · intro r hr
    simp [TState.set,TState.adv,show r ≠ c.temp by omega,show r ≠ c.temp+1 by omega,
      show r ≠ c.temp+2 by omega,show r ≠ c.temp+3 by omega,show r ≠ c.temp+4 by omega,
      show r ≠ c.temp+5 by omega,show r ≠ c.temp+6 by omega,show r ≠ c.temp+7 by omega,
      show r ≠ c.temp+8 by omega,show r ≠ c.temp+9 by omega,show r ≠ c.temp+10 by omega,
      show r ≠ c.temp+11 by omega,show r ≠ c.temp+12 by omega,show r ≠ c.temp+13 by omega,
      show r ≠ c.temp+14 by omega,show r ≠ c.temp+15 by omega,show r ≠ c.temp+16 by omega]
  · exact h₁₉.line
  · simp [TState.set,TState.adv]
  · intro j hj
    interval_cases j <;> simp [TState.set,TState.adv]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Tie
