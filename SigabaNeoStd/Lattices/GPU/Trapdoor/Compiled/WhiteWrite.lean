import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteTie
import SigabaNeoStd.GPU.PTX.Block.Access

/-!
# The output store and the round counter of `white_kernel`

Eighteen instructions follow the last ballot of a round. A lane whose rejection flag is clear
ranks itself among the earlier accepted lanes of its warp. When the rank is below 128 the lane
stores its sample at that rank of the output row. Every lane then adds the accepted lanes of
the warp to the count and one to the round. The warp leaves through the capacity exit when the
count exceeds 127, returns to the head of the loop while the round is below 24 and falls
through otherwise. The three exits depend only on values that the lanes of a warp share.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Write
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Tie (count count_le count_and_le)

set_option maxRecDepth 8192
set_option maxHeartbeats 2250000

/-- Index of the output word of an accepted lane. `first` is the first word of the row,
`used` the samples of earlier rounds and `low` the earlier lanes. -/
def slot (first used mask low : ℕ) : ℕ := first + used + count (mask &&& low)

/-- A lane stores when its rejection flag is clear and its rank is below 128. -/
def Stores (flag used mask low : ℕ) : Prop := flag = 0 ∧ used + count (mask &&& low) ≤ 127

instance (flag used mask low : ℕ) : Decidable (Stores flag used mask low) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `mask`, `low`, `flag`, `first`, `draw`, `value` and `source` are input registers. `used`
and `round` are updated, `next` receives `source`, `temp` is the first of eleven scratch
registers, and `cap` and `head` are the two branch targets. -/
structure Site where
  pc : ℕ
  mask : ℕ
  low : ℕ
  flag : ℕ
  first : ℕ
  draw : ℕ
  value : ℕ
  source : ℕ
  used : ℕ
  round : ℕ
  next : ℕ
  temp : ℕ
  cap : ℕ
  head : ℕ

structure Code (c : Site) (C : List PInstr) : Prop where
  maskLow : c.mask < c.temp
  lowLow : c.low < c.temp
  flagLow : c.flag < c.temp
  firstLow : c.first < c.temp
  drawLow : c.draw < c.temp
  valueLow : c.value < c.temp
  sourceLow : c.source < c.temp
  usedLow : c.used < c.temp
  roundLow : c.round < c.temp
  nextLow : c.next < c.temp
  roundUsed : c.round ≠ c.used
  sourceUsed : c.source ≠ c.used
  sourceRound : c.source ≠ c.round
  nextUsed : c.next ≠ c.used
  nextRound : c.next ≠ c.round
  earlier : C[c.pc]? = some (none,.alu (.and 32) c.temp [.reg c.mask,.reg c.low])
  rank : C[c.pc+1]? = some (none,.alu (.popc 32) (c.temp+1) [.reg c.temp])
  index : C[c.pc+2]? = some (none,.alu (.add 32) (c.temp+2) [.reg (c.temp+1),.reg c.used])
  exceed : C[c.pc+3]? =
    some (none,.alu (.setp .gt 32 false) (c.temp+3) [.reg (c.temp+2),.imm 127])
  either : C[c.pc+4]? = some (none,.alu (.or 1) (c.temp+4) [.reg c.flag,.reg (c.temp+3)])
  pass : C[c.pc+5]? = some (some (c.temp+4,true),.bra (c.pc+10))
  word : C[c.pc+6]? = some (none,.alu (.add 32) (c.temp+5) [.reg (c.temp+2),.reg c.first])
  bytes : C[c.pc+7]? = some (none,.alu (.mulWide 32 false) (c.temp+6) [.reg (c.temp+5),.imm 8])
  addr : C[c.pc+8]? = some (none,.alu (.add 64) (c.temp+7) [.reg c.draw,.reg (c.temp+6)])
  store : C[c.pc+9]? =
    some (none,.st .weak (.sp .global) 8 (.disp (c.temp+7) 64 0) [.reg c.value])
  total : C[c.pc+10]? = some (none,.alu (.popc 32) (c.temp+8) [.reg c.mask])
  sum : C[c.pc+11]? = some (none,.alu (.add 32) c.used [.reg (c.temp+8),.reg c.used])
  full : C[c.pc+12]? = some (none,.alu (.setp .gt 32 false) (c.temp+9) [.reg c.used,.imm 127])
  step : C[c.pc+13]? = some (none,.alu (.add 32) c.round [.reg c.round,.imm 1])
  leave : C[c.pc+14]? = some (some (c.temp+9,true),.bra c.cap)
  more : C[c.pc+15]? = some (none,.alu (.setp .lt 32 false) (c.temp+10) [.reg c.round,.imm 24])
  copy : C[c.pc+16]? = some (none,.alu .mov c.next [.reg c.source])
  back : C[c.pc+17]? = some (some (c.temp+10,true),.bra c.head)

/-- Every register outside the eleven scratch registers and the three updated registers is
unchanged. -/
def Frame (c : Site) (s z : Thread) : Prop :=
  ∀ r, (r < c.temp ∨ c.temp+11 ≤ r) → r ≠ c.used → r ≠ c.round → r ≠ c.next →
    z.regs r = s.regs r

/-- `m` is the ballot, `l` the bits of the earlier lanes, `k` the rejection flag, `u` the
samples of earlier rounds, `n` the round, `f` the first word of the output row, `d` the
address of the output and `x` the content of the source register. -/
structure Start (c : Site) (s : Thread) (m l k u n f d x : ℕ) : Prop where
  safe : s.fault = false
  line : s.pc = c.pc
  mask : s.regs c.mask = some m
  low : s.regs c.low = some l
  flag : s.regs c.flag = some k
  used : s.regs c.used = some u
  round : s.regs c.round = some n
  first : s.regs c.first = some f
  draw : s.regs c.draw = some d
  source : s.regs c.source = some x
  maskFits : m < 2^32
  flagFits : k ≤ 1
  usedFits : u ≤ 127
  roundFits : n+1 < 2^32
  firstFits : f + 128 ≤ 2^32
  /-- The 128 words of the row lie inside the address space. -/
  drawFits : d + 8*(f + 128) ≤ 2^64

/-- The three exits. Count and round are advanced on each of them. The source register is
copied on the two exits that stay below the capacity, and `next` keeps its content `o` on
the capacity exit. -/
inductive Result (c : Site) (z : Thread) (m u n x : ℕ) (o : Option ℕ) : Prop
  | cap (high : 127 < u + count m) (pc : z.pc = c.cap)
      (used : z.regs c.used = some (u + count m)) (round : z.regs c.round = some (n+1))
      (next : z.regs c.next = o)
  | head (fit : u + count m ≤ 127) (lt : n+1 < 24) (pc : z.pc = c.head)
      (used : z.regs c.used = some (u + count m)) (round : z.regs c.round = some (n+1))
      (next : z.regs c.next = some x)
  | last (fit : u + count m ≤ 127) (ge : 24 ≤ n+1) (pc : z.pc = c.pc+18)
      (used : z.regs c.used = some (u + count m)) (round : z.regs c.round = some (n+1))
      (next : z.regs c.next = some x)

theorem gt127 {x : ℕ} (hx : x < 2^32) :
    (AluOp.setp .gt 32 false).apply [x,127] = if 127 < x then 1 else 0 := by
  change (if Cmp.gt.on 32 false x 127 then 1 else 0) = _
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt hx,
    decide_eq_true_eq,Int.ofNat_lt]
  rfl

theorem lt24 {x : ℕ} (hx : x < 2^32) :
    (AluOp.setp .lt 32 false).apply [x,24] = if x < 24 then 1 else 0 := by
  change (if Cmp.lt.on 32 false x 24 then 1 else 0) = _
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt hx,
    decide_eq_true_eq,Int.ofNat_lt]
  rfl

theorem either {k g : ℕ} (hk : k ≤ 1) (hg : g ≤ 1) :
    (AluOp.or 1).apply [k,g] = if k = 0 ∧ g = 0 then 0 else 1 := by
  interval_cases k <;> interval_cases g <;> rfl

theorem wide {x : ℕ} (hx : x < 2^32) : (AluOp.mulWide 32 false).apply [x,8] = 8*x := by
  unfold AluOp.apply product ofInt
  simp only [Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt hx]
  omega

variable {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop} {M N : Mem}
  {s a : Thread} {c : Site} {C : List PInstr} {m l k u n f d x v : ℕ}

/-- A store after a read-only prefix. The lane continues at the next instruction. -/
theorem stored {y : Thread} {pc w addr : ℕ} {sp : Win} {p q : Src Reg}
    (h : Prefix P t R M N C s pc y) (atPC : C[pc]? = some (none,.st .weak sp w p [q]))
    (ha : y.val (P.env t) p = some addr) (hb : y.val (P.env t) q = some v)
    (hw : Store (P.env t) N sp w addr v W) :
    Lane P t R M N s y.adv W ∧ y.adv.fault = false ∧ y.adv.pc = pc+1 :=
  ⟨h.path.before (Lane.store h.safe (h.next atPC) ha hb hw),h.safe,congrArg (·+1) h.line⟩

/-- Instructions `pc+10` to `pc+17`, which both paths around the store share. -/
theorem tail (code : Code c C) (hc : (P.env t).code = C) (safe : a.fault = false)
    (line : a.pc = c.pc+10) (mask : a.regs c.mask = some m) (used : a.regs c.used = some u)
    (round : a.regs c.round = some n) (source : a.regs c.source = some x)
    (usedFits : u ≤ 127) (roundFits : n+1 < 2^32) :
    ∃ z, Lane P t R M N a z blank ∧ z.fault = false ∧
      (∀ r, (r < c.temp ∨ c.temp+11 ≤ r) → r ≠ c.used → r ≠ c.round → r ≠ c.next →
        z.regs r = a.regs r) ∧ Result c z m u n x (a.regs c.next) := by
  have a₁ := code.maskLow
  have a₂ := code.usedLow
  have a₃ := code.roundLow
  have a₄ := code.sourceLow
  have a₅ := code.nextLow
  have a₆ := code.roundUsed
  have a₇ := code.sourceUsed
  have a₈ := code.sourceRound
  have a₉ := code.nextUsed
  have a₁₀ := code.nextRound
  have tot := count_le m
  have h₀ := Prefix.start (R := R) (M := M) (N := N) hc safe line
  have h₁ := h₀.alu code.total [m] (count m) rfl (by simp [TState.val,mask]) rfl rfl
  have h₂ := h₁.alu code.sum [count m,u] (u + count m) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.used ≠ c.temp+8 by omega,used]) rfl
    (by
      change (count m + u) % 2^32 = _
      omega)
  have h₃ := h₂.alu code.full [u + count m,127] (if 127 < u + count m then 1 else 0) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl (gt127 (by omega))
  have h₄ := h₃.alu code.step [n,1] (n+1) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.round ≠ c.temp+9 by omega,a₆,
      show c.round ≠ c.temp+8 by omega,round]) rfl
    (by
      change (n + 1) % 2^32 = _
      omega)
  by_cases fit : u + count m ≤ 127
  swap
  · refine ⟨_,(h₄.jump code.leave (by simp [Guard.eval,TState.val,TState.set,TState.adv,
      show c.temp+9 ≠ c.round by omega,show 127 < u + count m by omega])).path,h₄.safe,?_,
      .cap (by omega) rfl ?_ ?_ ?_⟩
    · intro r hr r₁ r₂ r₃
      simp [TState.set,TState.adv,r₁,r₂,show r ≠ c.temp+8 by omega,
        show r ≠ c.temp+9 by omega]
    · simp [TState.set,TState.adv,a₆.symm,show c.used ≠ c.temp+9 by omega]
    · simp [TState.set,TState.adv]
    · simp [TState.set,TState.adv,a₉,a₁₀,show c.next ≠ c.temp+8 by omega,
        show c.next ≠ c.temp+9 by omega]
  have h₅ := h₄.skip code.leave (by simp [Guard.eval,TState.val,TState.set,TState.adv,
    show c.temp+9 ≠ c.round by omega,show ¬127 < u + count m by omega])
  have h₆ := h₅.alu code.more [n+1,24] (if n+1 < 24 then 1 else 0) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl (lt24 roundFits)
  have h₇ := h₆.mov code.copy x
    (by simp [TState.val,TState.set,TState.adv,a₇,a₈,show c.source ≠ c.temp+8 by omega,
      show c.source ≠ c.temp+9 by omega,show c.source ≠ c.temp+10 by omega,source])
  have frame : ∀ y : Thread, y.regs = (((((((a.set (c.temp+8) (count m)).adv.set c.used
      (u + count m)).adv.set (c.temp+9) (if 127 < u + count m then 1 else 0)).adv.set c.round
      (n+1)).adv.adv.set (c.temp+10) (if n+1 < 24 then 1 else 0)).adv.set c.next x).adv).regs →
      (∀ r, (r < c.temp ∨ c.temp+11 ≤ r) → r ≠ c.used → r ≠ c.round → r ≠ c.next →
        y.regs r = a.regs r) ∧ y.regs c.used = some (u + count m) ∧
        y.regs c.round = some (n+1) ∧ y.regs c.next = some x := by
    intro y e
    rw [e]
    refine ⟨?_,?_,?_,?_⟩
    · intro r hr r₁ r₂ r₃
      simp [TState.set,TState.adv,r₁,r₂,r₃,show r ≠ c.temp+8 by omega,
        show r ≠ c.temp+9 by omega,show r ≠ c.temp+10 by omega]
    · simp [TState.set,TState.adv,a₆.symm,a₉.symm,show c.used ≠ c.temp+9 by omega,
        show c.used ≠ c.temp+10 by omega]
    · simp [TState.set,TState.adv,a₁₀.symm,show c.round ≠ c.temp+10 by omega]
    · simp [TState.set,TState.adv]
  by_cases lt : n+1 < 24
  · obtain ⟨fr,r₁,r₂,r₃⟩ := frame _ rfl
    exact ⟨_,(h₇.jump code.back (by simp [Guard.eval,TState.val,TState.set,TState.adv,
      show c.temp+10 ≠ c.next by omega,lt])).path,h₇.safe,fr,.head fit lt rfl r₁ r₂ r₃⟩
  · have h₈ := h₇.skip code.back (by simp [Guard.eval,TState.val,TState.set,TState.adv,
      show c.temp+10 ≠ c.next by omega,lt])
    obtain ⟨fr,r₁,r₂,r₃⟩ := frame _ rfl
    exact ⟨_,h₈.path,h₈.safe,fr,.last fit (by omega) h₈.line r₁ r₂ r₃⟩

/-- Instructions `pc` to `pc+17`. The sample register and the output bytes are needed only
on a lane that stores, and such a lane writes exactly the eight bytes of its slot. -/
theorem run (code : Code c C) (hc : (P.env t).code = C) (h : Start c s m l k u n f d x)
    (put : Stores k u m l → s.regs c.value = some v ∧
      Store (P.env t) N (.sp .global) 8 (d + 8*slot f u m l) v W) :
    ∃ z, Lane P t R M N s z (if Stores k u m l then W else blank) ∧ z.fault = false ∧
      Frame c s z ∧ Result c z m u n x (s.regs c.next) := by
  have a₁ := code.maskLow
  have a₂ := code.lowLow
  have a₃ := code.flagLow
  have a₄ := code.firstLow
  have a₅ := code.drawLow
  have a₆ := code.valueLow
  have a₇ := code.sourceLow
  have a₈ := code.usedLow
  have a₉ := code.roundLow
  have a₁₀ := code.nextLow
  have rk := count_and_le m l
  have tot := count_le m
  have uf := h.usedFits
  have ff := h.firstFits
  have df := h.drawFits
  have h₀ := Prefix.start (R := R) (M := M) (N := N) hc h.safe h.line
  have h₁ := h₀.alu code.earlier [m,l] (m &&& l) rfl (by simp [TState.val,h.mask,h.low]) rfl
    (Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left h.maskFits))
  have h₂ := h₁.alu code.rank [m &&& l] (count (m &&& l)) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl rfl
  have h₃ := h₂.alu code.index [count (m &&& l),u] (u + count (m &&& l)) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.used ≠ c.temp by omega,
      show c.used ≠ c.temp+1 by omega,h.used]) rfl
    (by
      change (count (m &&& l) + u) % 2^32 = _
      omega)
  have h₄ := h₃.alu code.exceed [u + count (m &&& l),127]
    (if 127 < u + count (m &&& l) then 1 else 0) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl (gt127 (by omega))
  have h₅ := h₄.alu code.either [k,if 127 < u + count (m &&& l) then 1 else 0]
    (if Stores k u m l then 0 else 1) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.flag ≠ c.temp by omega,
      show c.flag ≠ c.temp+1 by omega,show c.flag ≠ c.temp+2 by omega,
      show c.flag ≠ c.temp+3 by omega,h.flag]) rfl
    (by
      rw [either h.flagFits (by split_ifs <;> omega)]
      unfold Stores
      by_cases e : u + count (m &&& l) ≤ 127
      · simp [e,show ¬127 < u + count (m &&& l) by omega]
      · simp [e,show 127 < u + count (m &&& l) by omega])
  by_cases st : Stores k u m l
  swap
  · have h₆ := h₅.jump code.pass (by simp [Guard.eval,TState.val,TState.set,TState.adv,st])
    obtain ⟨z,path,safe,frame,res⟩ := tail (R := R) (M := M) (N := N) code hc h₆.safe rfl
      (m := m) (u := u) (n := n) (x := x)
      (by simp [TState.set,TState.adv,show c.mask ≠ c.temp by omega,
        show c.mask ≠ c.temp+1 by omega,show c.mask ≠ c.temp+2 by omega,
        show c.mask ≠ c.temp+3 by omega,show c.mask ≠ c.temp+4 by omega,h.mask])
      (by simp [TState.set,TState.adv,show c.used ≠ c.temp by omega,
        show c.used ≠ c.temp+1 by omega,show c.used ≠ c.temp+2 by omega,
        show c.used ≠ c.temp+3 by omega,show c.used ≠ c.temp+4 by omega,h.used])
      (by simp [TState.set,TState.adv,show c.round ≠ c.temp by omega,
        show c.round ≠ c.temp+1 by omega,show c.round ≠ c.temp+2 by omega,
        show c.round ≠ c.temp+3 by omega,show c.round ≠ c.temp+4 by omega,h.round])
      (by simp [TState.set,TState.adv,show c.source ≠ c.temp by omega,
        show c.source ≠ c.temp+1 by omega,show c.source ≠ c.temp+2 by omega,
        show c.source ≠ c.temp+3 by omega,show c.source ≠ c.temp+4 by omega,h.source])
      uf h.roundFits
    rw [ite_eq_right st]
    refine ⟨z,h₆.path.before path,safe,?_,?_⟩
    swap
    · convert res using 1
      simp [TState.set,TState.adv,show c.next ≠ c.temp by omega,
        show c.next ≠ c.temp+1 by omega,show c.next ≠ c.temp+2 by omega,
        show c.next ≠ c.temp+3 by omega,show c.next ≠ c.temp+4 by omega]
    intro r hr r₁ r₂ r₃
    rw [frame r hr r₁ r₂ r₃]
    simp [TState.set,TState.adv,show r ≠ c.temp by omega,show r ≠ c.temp+1 by omega,
      show r ≠ c.temp+2 by omega,show r ≠ c.temp+3 by omega,show r ≠ c.temp+4 by omega]
  obtain ⟨hv,hw⟩ := put st
  have sr := st.2
  have h₆ := h₅.skip code.pass (by simp [Guard.eval,TState.val,TState.set,TState.adv,st])
  have h₇ := h₆.alu code.word [u + count (m &&& l),f] (slot f u m l) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.first ≠ c.temp by omega,
      show c.first ≠ c.temp+1 by omega,show c.first ≠ c.temp+2 by omega,
      show c.first ≠ c.temp+3 by omega,show c.first ≠ c.temp+4 by omega,h.first]) rfl
    (by
      change (u + count (m &&& l) + f) % 2^32 = _
      unfold slot
      omega)
  have sl : slot f u m l ≤ f + 127 := by
    unfold slot
    omega
  have h₈ := h₇.alu code.bytes [slot f u m l,8] (8*slot f u m l) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl (wide (by omega))
  have h₉ := h₈.alu code.addr [d,8*slot f u m l] (d + 8*slot f u m l) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.draw ≠ c.temp by omega,
      show c.draw ≠ c.temp+1 by omega,show c.draw ≠ c.temp+2 by omega,
      show c.draw ≠ c.temp+3 by omega,show c.draw ≠ c.temp+4 by omega,
      show c.draw ≠ c.temp+5 by omega,show c.draw ≠ c.temp+6 by omega,h.draw]) rfl
    (by
      change (d + 8*slot f u m l) % 2^64 = _
      omega)
  obtain ⟨write,safe',line'⟩ := stored h₉ code.store (addr := d + 8*slot f u m l) (v := v)
    (by
      simp [TState.val,TState.adv,TState.set]
      unfold Lachesis.ofInt
      omega)
    (by simp [TState.val,TState.set,TState.adv,show c.value ≠ c.temp by omega,
      show c.value ≠ c.temp+1 by omega,show c.value ≠ c.temp+2 by omega,
      show c.value ≠ c.temp+3 by omega,show c.value ≠ c.temp+4 by omega,
      show c.value ≠ c.temp+5 by omega,show c.value ≠ c.temp+6 by omega,
      show c.value ≠ c.temp+7 by omega,hv]) hw
  obtain ⟨z,path,safe,frame,res⟩ := tail (R := blank) (M := M) (N := N) code hc safe' line'
    (m := m) (u := u) (n := n) (x := x)
    (by simp [TState.set,TState.adv,show c.mask ≠ c.temp by omega,
      show c.mask ≠ c.temp+1 by omega,show c.mask ≠ c.temp+2 by omega,
      show c.mask ≠ c.temp+3 by omega,show c.mask ≠ c.temp+4 by omega,
      show c.mask ≠ c.temp+5 by omega,show c.mask ≠ c.temp+6 by omega,
      show c.mask ≠ c.temp+7 by omega,h.mask])
    (by simp [TState.set,TState.adv,show c.used ≠ c.temp by omega,
      show c.used ≠ c.temp+1 by omega,show c.used ≠ c.temp+2 by omega,
      show c.used ≠ c.temp+3 by omega,show c.used ≠ c.temp+4 by omega,
      show c.used ≠ c.temp+5 by omega,show c.used ≠ c.temp+6 by omega,
      show c.used ≠ c.temp+7 by omega,h.used])
    (by simp [TState.set,TState.adv,show c.round ≠ c.temp by omega,
      show c.round ≠ c.temp+1 by omega,show c.round ≠ c.temp+2 by omega,
      show c.round ≠ c.temp+3 by omega,show c.round ≠ c.temp+4 by omega,
      show c.round ≠ c.temp+5 by omega,show c.round ≠ c.temp+6 by omega,
      show c.round ≠ c.temp+7 by omega,h.round])
    (by simp [TState.set,TState.adv,show c.source ≠ c.temp by omega,
      show c.source ≠ c.temp+1 by omega,show c.source ≠ c.temp+2 by omega,
      show c.source ≠ c.temp+3 by omega,show c.source ≠ c.temp+4 by omega,
      show c.source ≠ c.temp+5 by omega,show c.source ≠ c.temp+6 by omega,
      show c.source ≠ c.temp+7 by omega,h.source])
    uf h.roundFits
  rw [ite_eq_left st]
  have both := write.follow path (fun _ hl => hl.elim) (fun _ _ hl => hl)
  refine ⟨z,by simpa only [blank,or_false] using both,safe,?_,?_⟩
  swap
  · convert res using 1
    simp [TState.set,TState.adv,show c.next ≠ c.temp by omega,
      show c.next ≠ c.temp+1 by omega,show c.next ≠ c.temp+2 by omega,
      show c.next ≠ c.temp+3 by omega,show c.next ≠ c.temp+4 by omega,
      show c.next ≠ c.temp+5 by omega,show c.next ≠ c.temp+6 by omega,
      show c.next ≠ c.temp+7 by omega]
  intro r hr r₁ r₂ r₃
  rw [frame r hr r₁ r₂ r₃]
  simp [TState.set,TState.adv,show r ≠ c.temp by omega,show r ≠ c.temp+1 by omega,
    show r ≠ c.temp+2 by omega,show r ≠ c.temp+3 by omega,show r ≠ c.temp+4 by omega,
    show r ≠ c.temp+5 by omega,show r ≠ c.temp+6 by omega,show r ≠ c.temp+7 by omega]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Write
