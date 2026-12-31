import SigabaNeoStd.GPU.PTX.Block.Prefix
import SigabaNeoStd.GPU.PTX.Block.Access
import SigabaNeoStd.GPU.PTX.Block.MaximumPath
import SigabaNeoStd.GPU.PTX.Block.MaximumGroup

/-!
# The overflow suffix of a sampling warp

A warp that leaves its last round with fewer than 128 samples runs eighteen instructions. Lane
`l` of the warp clears the words `first+count+l+32*i` of the output row for every `i` with
`count+l+32*i < 128`, so the 32 lanes together clear every unused word of the row exactly once.
Lane zero then raises the status word to at least one with an atomic maximum, and every lane
exits. The other lanes issue no atomic. A warp that filled its row enters at the last
instruction and only exits.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Overflow
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 2250000

/-- Number of words that lane `l` clears when the warp holds `k` samples. -/
def fills (k l : ℕ) : ℕ := (159 - (k + l))/32

/-- Index of the `i`-th word that lane `l` clears. `f` is the first word of the row. -/
def slot (f k l i : ℕ) : ℕ := f + k + l + 32*i

theorem fills_pos {k l : ℕ} (h : k + l ≤ 127) : 0 < fills k l := by
  unfold fills
  omega

theorem fills_zero {k l : ℕ} (h : 127 < k + l) : fills k l = 0 := by
  unfold fills
  omega

/-- A cleared word lies behind the samples and inside the row. -/
theorem slot_lt {k l i : ℕ} (h : i < fills k l) : k + l + 32*i < 128 := by
  unfold fills at h
  omega

theorem fills_le {k l i : ℕ} (h : k + l + 32*i < 128) : i < fills k l := by
  unfold fills
  omega

/-- Two lanes of a warp never clear the same word. -/
theorem slot_unique {f k l l' i i' : ℕ} (hl : l < 32) (hl' : l' < 32)
    (h : slot f k l i = slot f k l' i') : l = l' ∧ i = i' := by
  unfold slot at h
  omega

/-- Every unused word of the row is cleared by some lane. -/
theorem slot_cover {f k j : ℕ} (hk : k ≤ j) (hj : j < 128) :
    ∃ l < 32, ∃ i < fills k l, slot f k l i = f + j := by
  refine ⟨(j-k)%32,Nat.mod_lt _ (by decide),(j-k)/32,?_,?_⟩
  · unfold fills
    omega
  · unfold slot
    omega

/-- `count`, `lane`, `first` and `draw` are input registers, `temp` is the first of eleven
scratch registers, and `status` is the byte offset of the status word from `draw`. -/
structure Site where
  pc : ℕ
  count : ℕ
  lane : ℕ
  first : ℕ
  draw : ℕ
  temp : ℕ
  status : ℕ

structure Code (c : Site) (C : List PInstr) : Prop where
  countLow : c.count < c.temp
  laneLow : c.lane < c.temp
  firstLow : c.first < c.temp
  drawLow : c.draw < c.temp
  reach : C[c.pc]? = some (none,.alu (.add 32) c.temp [.reg c.count,.reg c.lane])
  full : C[c.pc+1]? = some (none,.alu (.setp .gt 32 false) (c.temp+1) [.reg c.temp,.imm 127])
  pass : C[c.pc+2]? = some (some (c.temp+1,true),.bra (c.pc+13))
  base : C[c.pc+3]? = some (none,.alu (.add 32) (c.temp+2) [.reg c.count,.reg c.first])
  word : C[c.pc+4]? = some (none,.alu (.add 32) (c.temp+3) [.reg (c.temp+2),.reg c.lane])
  bytes : C[c.pc+5]? = some (none,.alu (.mulWide 32 false) (c.temp+4) [.reg (c.temp+3),.imm 8])
  addr : C[c.pc+6]? = some (none,.alu (.add 64) (c.temp+5) [.reg c.draw,.reg (c.temp+4)])
  zero : C[c.pc+7]? = some (none,.alu .mov (c.temp+6) [.imm 0])
  store : C[c.pc+8]? =
    some (none,.st .weak (.sp .global) 8 (.disp (c.temp+5) 64 0) [.reg (c.temp+6)])
  next : C[c.pc+9]? = some (none,.alu (.add 32) (c.temp+3) [.reg (c.temp+3),.imm 32])
  more : C[c.pc+10]? = some (none,.alu (.add 32) c.temp [.reg c.temp,.imm 32])
  again : C[c.pc+11]? = some (none,.alu (.setp .lt 32 false) (c.temp+7) [.reg c.temp,.imm 128])
  back : C[c.pc+12]? = some (some (c.temp+7,true),.bra (c.pc+5))
  test : C[c.pc+13]? = some (none,.alu (.setp .ne 32 true) (c.temp+8) [.reg c.lane,.imm 0])
  other : C[c.pc+14]? = some (some (c.temp+8,true),.bra (c.pc+17))
  flag : C[c.pc+15]? = some (none,.alu (.add 64) (c.temp+9) [.reg c.draw,.imm c.status])
  raise : C[c.pc+16]? = some (none,.atom (.strong (.relaxed,.relaxed) .gpu) (.sp .global) 4
    (.alu (.max 32 false)) (c.temp+10) (.disp (c.temp+9) 64 0) [.imm 1])
  leave : C[c.pc+17]? = some (none,.exit)

/-- `k` is the number of samples of the warp, `l` the lane, `f` the first word of the output
row and `d` the address of the output. -/
structure Start (c : Site) (s : Thread) (k l f d : ℕ) : Prop where
  safe : s.fault = false
  line : s.pc = c.pc
  count : s.regs c.count = some k
  lane : s.regs c.lane = some l
  first : s.regs c.first = some f
  draw : s.regs c.draw = some d
  countFits : k < 128
  laneFits : l < 32
  /-- The index register passes the row by at most 32 words after the last store. -/
  firstFits : f + 160 ≤ 2^32
  /-- The 128 words of the row lie inside the address space. -/
  drawFits : d + 8*(f + 128) ≤ 2^64

theorem gt127 {x : ℕ} (hx : x < 2^32) :
    (AluOp.setp .gt 32 false).apply [x,127] = if 127 < x then 1 else 0 := by
  change (if Cmp.gt.on 32 false x 127 then 1 else 0) = _
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt hx,
    decide_eq_true_eq,Int.ofNat_lt]
  rfl

theorem lt128 {x : ℕ} (hx : x < 2^32) :
    (AluOp.setp .lt 32 false).apply [x,128] = if x < 128 then 1 else 0 := by
  change (if Cmp.lt.on 32 false x 128 then 1 else 0) = _
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt hx,
    decide_eq_true_eq,Int.ofNat_lt]
  rfl

theorem ne0 : ∀ x < 32, (AluOp.setp .ne 32 true).apply [x,0] = if x = 0 then 0 else 1 := by
  decide

theorem wide {x : ℕ} (hx : x < 2^32) : (AluOp.mulWide 32 false).apply [x,8] = 8*x := by
  unfold AluOp.apply product ofInt
  simp only [Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt hx]
  omega

theorem grow (W : ℕ → Loc → Prop) (m : ℕ) :
    (fun loc => (∃ i < m, W i loc) ∨ W m loc) = fun loc => ∃ i < m+1, W i loc := by
  funext loc
  apply propext
  constructor
  · rintro (⟨i,hi,h⟩|h)
    · exact ⟨i,by omega,h⟩
    · exact ⟨m,by omega,h⟩
  · rintro ⟨i,hi,h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
    · exact .inl ⟨i,lt,h⟩
    · exact .inr h

theorem none (W : ℕ → Loc → Prop) : (fun loc => ∃ i < 0, W i loc) = blank := by
  funext loc
  simp [blank]

variable {T : Type} {P : Machine T} {t : T} {R U : Loc → Prop} {M N : Mem}
  {s a : Thread} {c : Site} {C : List PInstr} {k l f d x y : ℕ} {W : ℕ → Loc → Prop}
  {w : Maximum.Word}

/-- The registers outside the eleven scratch registers are unchanged. -/
def Frame (c : Site) (s z : Thread) : Prop :=
  ∀ r, (r < c.temp ∨ c.temp+11 ≤ r) → z.regs r = s.regs r

/-- Instructions `pc` to `pc+4` on a lane that clears at least one word. -/
theorem head (code : Code c C) (hc : (P.env t).code = C) (h : Start c s k l f d)
    (fit : k + l ≤ 127) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = c.pc+5 ∧
      z.regs (c.temp+3) = some (slot f k l 0) ∧ z.regs c.temp = some (k + l) ∧ Frame c s z := by
  have a₁ := code.countLow
  have a₂ := code.laneLow
  have a₃ := code.firstLow
  have ff := h.firstFits
  have h₀ := Prefix.start (R := R) (M := M) (N := N) hc h.safe h.line
  have h₁ := h₀.alu code.reach [k,l] (k + l) rfl (by simp [TState.val,h.count,h.lane]) rfl
    (by
      change (k + l) % 2^32 = _
      omega)
  have h₂ := h₁.alu code.full [k + l,127] (if 127 < k + l then 1 else 0) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl (gt127 (by omega))
  have h₃ := h₂.skip code.pass (by simp [Guard.eval,TState.val,TState.set,TState.adv,
    show ¬127 < k + l by omega])
  have h₄ := h₃.alu code.base [k,f] (k + f) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.count ≠ c.temp by omega,
      show c.count ≠ c.temp+1 by omega,show c.first ≠ c.temp by omega,
      show c.first ≠ c.temp+1 by omega,h.count,h.first]) rfl
    (by
      change (k + f) % 2^32 = _
      omega)
  have h₅ := h₄.alu code.word [k + f,l] (slot f k l 0) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.lane ≠ c.temp by omega,
      show c.lane ≠ c.temp+1 by omega,show c.lane ≠ c.temp+2 by omega,h.lane]) rfl
    (by
      change (k + f + l) % 2^32 = _
      unfold slot
      omega)
  refine ⟨_,h₅.path,h₅.safe,h₅.line,?_,?_,?_⟩
  · simp [TState.set,TState.adv]
  · simp [TState.set,TState.adv]
  · intro r hr
    simp [TState.set,TState.adv,show r ≠ c.temp by omega,show r ≠ c.temp+1 by omega,
      show r ≠ c.temp+2 by omega,show r ≠ c.temp+3 by omega]

/-- Instructions `pc` to `pc+2` on a lane whose first word is already beyond the row. -/
theorem miss (code : Code c C) (hc : (P.env t).code = C) (h : Start c s k l f d)
    (past : 127 < k + l) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = c.pc+13 ∧ Frame c s z := by
  have h₀ := Prefix.start (R := R) (M := M) (N := N) hc h.safe h.line
  have h₁ := h₀.alu code.reach [k,l] (k + l) rfl (by simp [TState.val,h.count,h.lane]) rfl
    (by
      have := h.countFits
      have := h.laneFits
      change (k + l) % 2^32 = _
      omega)
  have h₂ := h₁.alu code.full [k + l,127] (if 127 < k + l then 1 else 0) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl
    (gt127 (by
      have := h.countFits
      have := h.laneFits
      omega))
  have h₃ := h₂.jump code.pass (by simp [Guard.eval,TState.val,TState.set,TState.adv,past])
  refine ⟨_,h₃.path,h₃.safe,h₃.line,?_⟩
  intro r hr
  simp [TState.set,TState.adv,show r ≠ c.temp by omega,show r ≠ c.temp+1 by omega]

/-- Instructions `pc+5` to `pc+11`: one zero store and the two increments. The lane writes
exactly the eight bytes of word `x`. -/
theorem body {V : Loc → Prop} (code : Code c C) (hc : (P.env t).code = C)
    (safe : a.fault = false) (line : a.pc = c.pc+5) (index : a.regs (c.temp+3) = some x)
    (reach : a.regs c.temp = some y) (draw : a.regs c.draw = some d)
    (hx : x + 32 < 2^32) (hy : y < 128) (hd : d + 8*x + 8 ≤ 2^64)
    (put : Store (P.env t) N (.sp .global) 8 (d + 8*x) 0 V) :
    ∃ z, Lane P t R M N a z V ∧ z.fault = false ∧ z.pc = c.pc+12 ∧
      z.regs (c.temp+3) = some (x + 32) ∧ z.regs c.temp = some (y + 32) ∧
      z.regs (c.temp+7) = some (if y + 32 < 128 then 1 else 0) ∧ Frame c a z := by
  have a₁ := code.drawLow
  have h₀ := Prefix.start (R := R) (M := M) (N := N) hc safe line
  have h₁ := h₀.alu code.bytes [x,8] (8*x) rfl (by simp [TState.val,index]) rfl
    (wide (by omega))
  have h₂ := h₁.alu code.addr [d,8*x] (d + 8*x) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.draw ≠ c.temp+4 by omega,draw]) rfl
    (by
      change (d + 8*x) % 2^64 = _
      omega)
  have h₃ := h₂.mov code.zero 0 (by simp [TState.val])
  obtain ⟨b,p₃,ptr,val,index₃,reach₃,frame₃⟩ : ∃ b,
      Prefix P t R M N C a (c.pc+5+1+1+1) b ∧
      b.val (P.env t) (.disp (c.temp+5) 64 0) = some (d + 8*x) ∧
      b.val (P.env t) (.reg (c.temp+6)) = some 0 ∧ b.regs (c.temp+3) = some x ∧
      b.regs c.temp = some y ∧ Frame c a b := by
    refine ⟨_,h₃,?_,?_,?_,?_,?_⟩
    · simp [TState.val,TState.adv,TState.set]
      unfold Lachesis.ofInt
      omega
    · simp [TState.val,TState.set,TState.adv]
    · simp [TState.set,TState.adv,index]
    · simp [TState.set,TState.adv,reach]
    · intro r hr
      simp [TState.set,TState.adv,show r ≠ c.temp+4 by omega,show r ≠ c.temp+5 by omega,
        show r ≠ c.temp+6 by omega]
  have write := Lane.store (R := R) (M := M) p₃.safe (p₃.next code.store) ptr val put
  have g₀ := Prefix.start (R := blank) (M := M) (N := N) (s := b.adv) hc p₃.safe
    (congrArg (·+1) p₃.line)
  have g₁ := g₀.alu code.next [x,32] (x + 32) rfl
    (by simp [TState.val,TState.adv,index₃]) rfl
    (by
      change (x + 32) % 2^32 = _
      omega)
  have g₂ := g₁.alu code.more [y,32] (y + 32) rfl
    (by simp [TState.val,TState.set,TState.adv,reach₃]) rfl
    (by
      change (y + 32) % 2^32 = _
      omega)
  have g₃ := g₂.alu code.again [y + 32,128] (if y + 32 < 128 then 1 else 0) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl (lt128 (by omega))
  have both := (p₃.path.before write).follow g₃.path (fun _ hl => hl.elim) (fun _ _ hl => hl)
  refine ⟨_,by simpa only [blank,or_false] using both,g₃.safe,g₃.line,?_,?_,?_,?_⟩
  · simp [TState.set,TState.adv]
  · simp [TState.set,TState.adv]
  · simp [TState.set,TState.adv]
  · intro r hr
    rw [← frame₃ r hr]
    simp [TState.set,TState.adv,show r ≠ c.temp by omega,show r ≠ c.temp+3 by omega,
      show r ≠ c.temp+7 by omega]

/-- Instructions `pc` to `pc+12`. The lane stores zero into each of its `fills k l` words and
reaches the leader test with its input registers intact. -/
theorem fill (code : Code c C) (hc : (P.env t).code = C) (h : Start c s k l f d)
    (put : ∀ i < fills k l, Store (P.env t) N (.sp .global) 8 (d + 8*slot f k l i) 0 (W i))
    (free : ∀ i < fills k l, ∀ loc, W i loc → ¬R loc) :
    ∃ z, Lane P t R M N s z (fun loc => ∃ i < fills k l, W i loc) ∧ z.fault = false ∧
      z.pc = c.pc+13 ∧ Frame c s z := by
  have a₁ := code.drawLow
  have ff := h.firstFits
  have df := h.drawFits
  by_cases past : 127 < k + l
  · rw [fills_zero past,none]
    exact miss code hc h past
  have step : ∀ m, m < fills k l → ∃ z, Lane P t R M N s z (fun loc => ∃ i < m, W i loc) ∧
      z.fault = false ∧ z.pc = c.pc+5 ∧ z.regs (c.temp+3) = some (slot f k l m) ∧
      z.regs c.temp = some (k + l + 32*m) ∧ Frame c s z := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [none]
      exact head code hc h (by omega)
    | succ m ih =>
      intro hm
      obtain ⟨b,lane,safe,line,index,reach,frame⟩ := ih (by omega)
      have lo := slot_lt (show m < fills k l by omega)
      have hi := slot_lt hm
      obtain ⟨e,once,safe',line',index',reach',flag,frame'⟩ :=
        body (R := R) (M := M) (N := N) code hc safe line index reach
          ((frame _ (.inl a₁)).trans h.draw)
          (by unfold slot; omega) lo (by unfold slot; omega) (put m (by omega))
      have g := (Prefix.start (R := R) (M := M) (N := N) hc safe' line').jump code.back
        (by simp [Guard.eval,TState.val,flag,show k + l + 32*m + 32 < 128 by omega])
      have all := (lane.append once (fun loc ⟨i,hi,hw⟩ => free i (by omega) loc hw)).after
        g.path (fun loc hw => by
          rcases hw with ⟨i,hi,hw⟩|hw
          · exact free i (by omega) loc hw
          · exact free m (by omega) loc hw)
      rw [grow] at all
      refine ⟨_,all,g.safe,g.line,?_,?_,fun r hr => (frame' r hr).trans (frame r hr)⟩
      · rw [show slot f k l (m+1) = slot f k l m + 32 by unfold slot; omega]
        exact index'
      · rw [show k + l + 32*(m+1) = k + l + 32*m + 32 by omega]
        exact reach'
  obtain ⟨m,hm⟩ : ∃ m, fills k l = m+1 :=
    ⟨fills k l-1,by have := fills_pos (k := k) (l := l) (by omega); omega⟩
  obtain ⟨b,lane,safe,line,index,reach,frame⟩ := step m (by omega)
  have lo := slot_lt (show m < fills k l by omega)
  have hi : ¬k + l + 32*m + 32 < 128 := fun lt =>
    absurd (fills_le (show k + l + 32*(m+1) < 128 by omega)) (by omega)
  obtain ⟨e,once,safe',line',index',reach',flag,frame'⟩ :=
    body (R := R) (M := M) (N := N) code hc safe line index reach
      ((frame _ (.inl a₁)).trans h.draw)
      (by unfold slot; omega) lo (by unfold slot; omega) (put m (by omega))
  have g := (Prefix.start (R := R) (M := M) (N := N) hc safe' line').skip code.back
    (by simp [Guard.eval,TState.val,flag,hi])
  have all := (lane.append once (fun loc ⟨i,hi,hw⟩ => free i (by omega) loc hw)).after
    g.path (fun loc hw => by
      rcases hw with ⟨i,hi,hw⟩|hw
      · exact free i (by omega) loc hw
      · exact free m (by omega) loc hw)
  rw [grow,← hm] at all
  exact ⟨_,all,g.safe,g.line,fun r hr => (frame' r hr).trans (frame r hr)⟩

/-- The final `exit`, which a warp with a full row enters directly. -/
theorem leave (code : Code c C) (hc : (P.env t).code = C) (safe : a.fault = false)
    (line : a.pc = c.pc+17) :
    ∃ z, Lane P t R M N a z blank ∧ Maximum.halt P t z :=
  ⟨_,Lane.exit safe (by rw [hc,line,code.leave]),rfl,safe⟩

/-- Instructions `pc+13`, `pc+14` and `pc+17` on a lane other than the leader. The lane issues
no atomic. -/
theorem skip (code : Code c C) (hc : (P.env t).code = C) (safe : a.fault = false)
    (line : a.pc = c.pc+13) (lane : a.regs c.lane = some l) (small : l < 32) (ne : l ≠ 0) :
    ∃ z, Lane P t R M N a z blank ∧ Maximum.halt P t z := by
  have h₀ := Prefix.start (R := R) (M := M) (N := N) hc safe line
  have h₁ := h₀.alu code.test [l,0] (if l = 0 then 0 else 1) rfl
    (by simp [TState.val,lane]) rfl (ne0 l small)
  have h₂ := h₁.jump code.other (by simp [Guard.eval,TState.val,TState.set,TState.adv,ne])
  obtain ⟨z,last,done⟩ := leave (R := R) (M := M) (N := N) code hc h₂.safe h₂.line
  exact ⟨z,h₂.path.before last,done⟩

/-- Instructions `pc+13` to `pc+17` on the leader, which raises the status word to at least
one whatever value it finds there. -/
theorem lead (code : Code c C) (hc : (P.env t).code = C) (safe : a.fault = false)
    (line : a.pc = c.pc+13) (lane : a.regs c.lane = some 0) (draw : a.regs c.draw = some d)
    (size : w.n = 4) (fits : d + c.status < 2^64) (imm : c.status < 2^64)
    (addr : (P.env t).bytes (.sp .global) w.n w.n (d + c.status) = some w.locs) :
    Maximum.Path P t w R M N (Maximum.halt P t) a blank 1 := by
  have a₁ := code.drawLow
  have a₂ := code.laneLow
  have h₀ := Prefix.start (R := R) (M := M) (N := N) hc safe line
  have h₁ := h₀.alu code.test [0,0] 0 rfl (by simp [TState.val,lane]) rfl rfl
  have h₂ := h₁.skip code.other (by simp [Guard.eval,TState.val,TState.set,TState.adv])
  have h₃ := h₂.alu code.flag [d,c.status] (d + c.status) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.draw ≠ c.temp+8 by omega,draw]) rfl
    (by
      change (d + c.status) % 2^64 = _
      omega)
  obtain ⟨b,p₃,ptr⟩ : ∃ b, Prefix P t R M N C a (c.pc+13+1+1+1) b ∧
      b.val (P.env t) (.disp (c.temp+9) 64 0) = some (d + c.status) := by
    refine ⟨_,h₃,?_⟩
    simp [TState.val,TState.adv,TState.set]
    unfold Lachesis.ofInt
    omega
  refine Maximum.Path.before p₃.path ?_
  suffices step : Maximum.Path P t w R M N (Maximum.halt P t) b blank (max 1 0) by
    simpa only [Nat.max_zero] using step
  refine Maximum.Path.update (dest := c.temp+10) (ptr := .disp (c.temp+9) 64 0) (src := .imm 1)
    (i := d + c.status) p₃.safe ?_ ptr ?_ ?_ addr ?_
  · rw [p₃.next code.raise]
    unfold Maximum.Word.instr
    rw [size]
  · simp [TState.val]
  · rw [size]
    decide
  · intro old
    obtain ⟨z,last,done⟩ := leave (R := R) (M := M) (N := N)
      (a := (b.set (c.temp+10) old.val).adv) code hc p₃.safe (congrArg (·+1) p₃.line)
    exact .plain last done

/-- Instructions `pc` to `pc+17` on a lane other than the leader: an ordinary lane segment
that ends at the exit. -/
theorem quiet (code : Code c C) (hc : (P.env t).code = C) (h : Start c s k l f d)
    (put : ∀ i < fills k l, Store (P.env t) N (.sp .global) 8 (d + 8*slot f k l i) 0 (W i))
    (free : ∀ i < fills k l, ∀ loc, W i loc → ¬R loc) (ne : l ≠ 0) :
    ∃ z, Lane P t R M N s z (fun loc => ∃ i < fills k l, W i loc) ∧ Maximum.halt P t z := by
  obtain ⟨b,lane,safe,line,frame⟩ := fill (R := R) (M := M) code hc h put free
  obtain ⟨z,last,done⟩ := skip (R := R) (M := M) (N := N) code hc safe line
    ((frame _ (.inl code.laneLow)).trans h.lane) h.laneFits ne
  exact ⟨z,lane.after last (fun loc ⟨i,hi,hw⟩ => free i hi loc hw),done⟩

/-- Instructions `pc` to `pc+17`. The lane writes exactly its `fills k l` words, the leader
contributes one to the status word and every other lane contributes nothing. -/
theorem run (code : Code c C) (hc : (P.env t).code = C) (h : Start c s k l f d)
    (put : ∀ i < fills k l, Store (P.env t) N (.sp .global) 8 (d + 8*slot f k l i) 0 (W i))
    (free : ∀ i < fills k l, ∀ loc, W i loc → ¬R loc)
    (size : w.n = 4) (fits : d + c.status < 2^64) (imm : c.status < 2^64)
    (addr : l = 0 → (P.env t).bytes (.sp .global) w.n w.n (d + c.status) = some w.locs) :
    Maximum.Path P t w R M N (Maximum.halt P t) s (fun loc => ∃ i < fills k l, W i loc)
      (if l = 0 then 1 else 0) := by
  by_cases ne : l = 0
  swap
  · obtain ⟨z,lane,done⟩ := quiet (R := R) (M := M) code hc h put free ne
    rw [ite_eq_right ne]
    exact .plain lane done
  obtain ⟨b,lane,safe,line,frame⟩ := fill (R := R) (M := M) code hc h put free
  have rest := lead (R := R) (M := M) (N := N) (w := w) code hc safe line
    ((frame _ (.inl code.laneLow)).trans (ne ▸ h.lane))
    ((frame _ (.inl code.drawLow)).trans h.draw) size fits imm (addr ne)
  rw [ite_eq_left ne]
  simpa only [blank,or_false] using Maximum.Path.segment lane rest

/-- A warp with a full row: the lane at the final `exit` writes nothing and contributes
nothing. -/
theorem direct (code : Code c C) (hc : (P.env t).code = C) (safe : a.fault = false)
    (line : a.pc = c.pc+17) :
    Maximum.Path P t w R M N (Maximum.halt P t) a blank 0 := by
  obtain ⟨z,last,done⟩ := leave (R := R) (M := M) (N := N) code hc safe line
  exact .plain last done

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Overflow
