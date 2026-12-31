import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffCall
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordOrder

/-!
# The boolean returned by the comparison of the coin with the threshold

`compare` in `cuda/gaussian.cuh` returns the strict comparison of the coin
with the threshold as a `bool`. The compiler narrows the 0/1 result of the
lexicographic comparison to 16 bits, splits it into the four byte registers
of the return convention, copies them at the call site, packs them again
and widens the result into the flag register of the caller. The gadget
kernel invalidates the carry register in between, so the block uses the
optional invalidation of `CutoffCall.lean` and the byte registers of
`Unpack.lean`.

The block ends at the merge point with the quick decision, where the flag
register already holds a boolean. White then forms the predicate and the
mask of its ballot. Gadget narrows the flag to the 16-bit operand of its
shuffle, after an optional register move that only the slow path executes.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Flag
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Block.Choice
open Cutoff (Carry)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- A compiled copy starts at `pc`, where `res` holds the 0/1 result of the
comparison. `low` is the first of eight byte registers, `tmp` the first of
two temporaries and `flag` the register of the caller. `cc` is the carry
register that the decoder invalidates, if the site has one. -/
structure Site where
  pc : ℕ
  res : ℕ
  tmp : ℕ
  low : ℕ
  flag : ℕ
  cc : Option ℕ

namespace Site

/-- Byte `j` of the copy kept by the caller. -/
def val (c : Site) (j : ℕ) : ℕ := c.low+j

/-- Byte `j` of the returned value. -/
def ret (c : Site) (j : ℕ) : ℕ := c.low+(4+j)

/-- The register in which the bytes are packed again. -/
def acc (c : Site) : ℕ := c.tmp+1

/-- The first copy of a returned byte, after the optional invalidation. -/
def copy (c : Site) : ℕ := c.pc+3+(if c.cc.isSome then 1 else 0)

/-- The merge point with the quick decision. -/
def join (c : Site) : ℕ := c.copy+9

/-- The flag lies below the byte registers and the temporaries above them.
The carry register lies below the flag. -/
def Wf (c : Site) : Prop :=
  c.flag < c.low ∧ c.low+8 ≤ c.tmp ∧ c.cc.elim True (fun j => j < c.flag)

/-- The registers that the block leaves unchanged. -/
def Kept (c : Site) (r : ℕ) : Prop :=
  r ≠ c.flag ∧ (r < c.low ∨ c.low+8 ≤ r) ∧ r ≠ c.tmp ∧ r ≠ c.acc ∧ c.cc ≠ some r

/-- The trivial call frame that carries the optional invalidation. -/
def frame (c : Site) : Cutoff.Call := ⟨⟨0,c.flag⟩,0,fun _ => 0,none,c.cc⟩

end Site

/-- The nine instructions after the optional invalidation. -/
def program (c : Site) : List PInstr :=
  [(none,.alu .mov (c.val 0) [.reg (c.ret 0)]),
   (none,.alu .mov (c.val 1) [.reg (c.ret 1)]),
   (none,.alu .mov (c.val 2) [.reg (c.ret 2)]),
   (none,.alu .mov (c.val 3) [.reg (c.ret 3)]),
   (none,.alu .mov c.acc [.reg (c.val 0)]),
   (none,.alu (.pack 8) c.acc [.reg c.acc,.reg (c.val 1)]),
   (none,.alu (.pack 16) c.acc [.reg c.acc,.reg (c.val 2)]),
   (none,.alu (.pack 24) c.acc [.reg c.acc,.reg (c.val 3)]),
   (none,.alu (.cvt 16 32 false) c.flag [.reg c.acc])]

/-- Every instruction of a site, with all operands and widths. -/
structure Code (c : Site) (C : List PInstr) : Prop where
  narrow : C[c.pc]? = some (none,.alu (.cvt 32 16 false) c.tmp [.reg c.res])
  split : Unpack.Listing C (c.pc+1) 1 (c.ret 0) (fun _ => .reg c.tmp)
  jump : C[c.pc+2]? = some (none,.bra (c.pc+3))
  carry : Carry C (c.pc+3) c.copy c.cc
  body : (C.drop c.copy).take 9 = program c

variable {c : Site} {C : List PInstr} {b : Bool} {j m : ℕ}

theorem Code.get (h : Code c C) (m : ℕ) (hm : m < 9) {x : PInstr}
    (e : (program c)[m]? = some x) : C[c.copy+m]? = some x := by
  rw [← e,← h.body,List.getElem?_take_of_lt hm,List.getElem?_drop]

/-! ## Word arithmetic -/

/-- Byte `j` of a boolean. -/
def byte (b : Bool) (j : ℕ) : ℕ := if j = 0 then b.toNat else 0

theorem byte_bits (hj : j < 4) : bits b.toNat (8*j) 8 = byte b j := by
  interval_cases j <;> cases b <;> rfl

theorem narrow_eq : (AluOp.cvt 32 16 false).apply [b.toNat] = b.toNat := by
  cases b <;> rfl

theorem pack_eq (w : ℕ) (hw : w = 8 ∨ w = 16 ∨ w = 24) :
    (AluOp.pack w).apply [b.toNat,0] = b.toNat := by
  rcases hw with rfl|rfl|rfl <;> cases b <;> rfl

theorem widen_eq : (AluOp.cvt 16 32 false).apply [b.toNat] = b.toNat := by
  cases b <;> rfl

theorem operand_eq : (AluOp.cvt 32 16 true).apply [b.toNat] = b.toNat := by
  cases b <;> rfl

theorem reject_eq : (AluOp.setp .eq 16 true).apply [b.toNat,0] = (!b).toNat := by
  cases b <;> rfl

theorem accept_eq : (AluOp.setp .ne 16 true).apply [b.toNat,0] = b.toNat := by
  cases b <;> rfl

/-- The result register of the strict comparison holds a boolean. -/
theorem order_bool (x y : ℕ) : Lex.order 1 0 x y = (decide (x < y)).toNat := by
  rw [Lex.order_bit]
  split <;> simp [*]

/-! ## The block -/

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem}
  {s y z : Thread} {H : Thread → Prop}

/-- The state at the merge point. Every written register is determined,
except for the invalidated carry register. -/
structure Packed (c : Site) (b : Bool) (s z : Thread) : Prop where
  safe : z.fault = false
  line : z.pc = c.join
  flag : z.regs c.flag = some b.toNat
  val : ∀ j < 4, z.regs (c.val j) = some (byte b j)
  ret : ∀ j < 4, z.regs (c.ret j) = some (byte b j)
  tmp : z.regs c.tmp = some b.toNat
  acc : z.regs c.acc = some b.toNat
  keep : ∀ r, c.Kept r → z.regs r = s.regs r

/-- The narrowing, the split into the returned bytes and the branch. -/
theorem split (code : Code c C) (wf : c.Wf) (hc : (P.env t).code = C)
    (safe : s.fault = false) (line : s.pc = c.pc)
    (res : s.regs c.res = some b.toNat) :
    ∃ u, Prefix P t R M N C s (c.pc+3) u ∧ u.regs c.tmp = some b.toNat ∧
      (∀ j < 4, u.regs (c.ret j) = some (byte b j)) ∧
      ∀ r, r ≠ c.tmp → (r < c.low+4 ∨ c.low+8 ≤ r) → u.regs r = s.regs r := by
  obtain ⟨-,high,-⟩ := wf
  have h := (Prefix.start (R := R) (M := M) (N := N) hc safe line).alu code.narrow
    [b.toNat] b.toNat rfl (by simp [TState.val,res]) rfl narrow_eq
  have own : ((s.set c.tmp b.toNat).adv).regs c.tmp = some b.toNat := by
    simp [TState.set,TState.adv]
  obtain ⟨u,path,su,here,out,frame⟩ := Unpack.run (R := R) (M := M) (N := N)
    (word := fun _ => b.toNat) hc h.safe h.line code.split (fun i _ a keep => by
      change a.regs c.tmp = _
      rw [keep _ (.inr (by unfold Site.ret; omega)),own])
  have at₂ : Prefix P t R M N C s (c.pc+2) u := ⟨hc,h.path.before path,su,here⟩
  have at₃ := at₂.jump code.jump (by simp [Guard.eval])
  refine ⟨_,at₃,?_,?_,?_⟩
  · change u.regs c.tmp = _
    rw [frame _ (.inr (by unfold Site.ret; omega)),own]
  · intro j hj
    have := out 0 (by decide) j hj
    rw [byte_bits hj,show c.ret 0+4*0+j = c.ret j by unfold Site.ret; omega] at this
    exact this
  · intro r ne hr
    change u.regs r = _
    rw [frame _ (by unfold Site.ret; omega)]
    simp [TState.set,TState.adv,ne]

/-- The copies of the returned bytes, the packing and the widening. -/
theorem copy (code : Code c C) (wf : c.Wf) (hc : (P.env t).code = C)
    (safe : y.fault = false) (line : y.pc = c.copy)
    (ret : ∀ j < 4, y.regs (c.ret j) = some (byte b j)) :
    ∃ z, Prefix P t R M N C y c.join z ∧ z.regs c.flag = some b.toNat ∧
      (∀ j < 4, z.regs (c.val j) = some (byte b j)) ∧ z.regs c.acc = some b.toNat ∧
      ∀ r, r ≠ c.flag → (r < c.low ∨ c.low+4 ≤ r) → r ≠ c.acc → z.regs r = y.regs r := by
  obtain ⟨below,high,-⟩ := wf
  have r₀ : y.regs (c.low+4) = some b.toNat := ret 0 (by decide)
  have r₁ : y.regs (c.low+5) = some 0 := ret 1 (by decide)
  have r₂ : y.regs (c.low+6) = some 0 := ret 2 (by decide)
  have r₃ : y.regs (c.low+7) = some 0 := ret 3 (by decide)
  have e₀ : c.low ≠ c.tmp := by omega
  have e₁ : c.low+1 ≠ c.tmp := by omega
  have e₂ : c.low+2 ≠ c.tmp := by omega
  have e₃ : c.low ≠ c.tmp+1 := by omega
  have f₀ : c.low ≠ c.flag := by omega
  have f₁ : c.low+1 ≠ c.flag := by omega
  have f₂ : c.low+2 ≠ c.flag := by omega
  have f₃ : c.low+3 ≠ c.flag := by omega
  have af : c.tmp+1 ≠ c.flag := by omega
  have h := Prefix.start (R := R) (M := M) (N := N) hc safe line
  have h := h.alu (code.get 0 (by decide) rfl) [b.toNat] b.toNat rfl
    (by simp [TState.val,Site.ret,r₀]) rfl rfl
  have h := h.alu (code.get 1 (by decide) rfl) [0] 0 rfl
    (by simp [TState.val,TState.set,TState.adv,Site.ret,Site.val,r₁]) rfl rfl
  have h := h.alu (code.get 2 (by decide) rfl) [0] 0 rfl
    (by simp [TState.val,TState.set,TState.adv,Site.ret,Site.val,r₂]) rfl rfl
  have h := h.alu (code.get 3 (by decide) rfl) [0] 0 rfl
    (by simp [TState.val,TState.set,TState.adv,Site.ret,Site.val,r₃]) rfl rfl
  have h := h.alu (code.get 4 (by decide) rfl) [b.toNat] b.toNat rfl
    (by simp [TState.val,TState.set,TState.adv,Site.val]) rfl rfl
  have h := h.alu (code.get 5 (by decide) rfl) [b.toNat,0] b.toNat rfl
    (by simp [TState.val,TState.set,TState.adv,Site.val,Site.acc,e₀])
    rfl (pack_eq 8 (by simp))
  have h := h.alu (code.get 6 (by decide) rfl) [b.toNat,0] b.toNat rfl
    (by simp [TState.val,TState.set,TState.adv,Site.val,Site.acc,e₁])
    rfl (pack_eq 16 (by simp))
  have h := h.alu (code.get 7 (by decide) rfl) [b.toNat,0] b.toNat rfl
    (by simp [TState.val,TState.set,TState.adv,Site.val,Site.acc,e₂])
    rfl (pack_eq 24 (by simp))
  have h := h.alu (code.get 8 (by decide) rfl) [b.toNat] b.toNat rfl
    (by simp [TState.val,TState.set,TState.adv,Site.acc]) rfl widen_eq
  refine ⟨_,h,?_,?_,?_,?_⟩
  · simp [TState.set,TState.adv]
  · intro j hj
    interval_cases j <;>
      simp [TState.set,TState.adv,Site.val,Site.acc,byte,e₀,e₁,e₂,e₃,f₀,f₁,f₂,f₃]
  · simp [TState.set,TState.adv,Site.acc,af]
  · intro r nf lo na
    have n₀ : r ≠ c.low := by omega
    have n₁ : r ≠ c.low+1 := by omega
    have n₂ : r ≠ c.low+2 := by omega
    have n₃ : r ≠ c.low+3 := by omega
    have na : r ≠ c.tmp+1 := na
    simp [TState.set,TState.adv,Site.val,Site.acc,nf,na,n₀,n₁,n₂,n₃]

/-- Functional correctness of one compiled copy, for every value that the
invalidated carry register may take. -/
theorem run (code : Code c C) (wf : c.Wf) (hc : (P.env t).code = C)
    (safe : s.fault = false) (line : s.pc = c.pc)
    (res : s.regs c.res = some b.toNat)
    (rest : ∀ z, Packed c b s z → Path P t R M N H z blank) :
    Path P t R M N H s blank := by
  obtain ⟨u,h,tmp,ret,frame⟩ := split (R := R) (M := M) (N := N) code wf hc safe line res
  have below := wf.1
  have high := wf.2.1
  have small := wf.2.2
  refine Path.before h.path (Carry.pass (f := c.frame) code.carry hc small h.safe h.line ?_)
  intro y sy pc aside _
  have other : ∀ r, c.flag ≤ r → y.regs r = u.regs r := fun r hr => aside r (by
    intro e
    change c.cc = some r at e
    rw [e] at small
    change r < c.flag at small
    omega)
  obtain ⟨z,g,flag,val,acc,keep⟩ := copy (R := R) (M := M) (N := N) (b := b) code wf hc sy pc
    (fun j hj => (other _ (by unfold Site.ret; omega)).trans (ret j hj))
  refine Path.before g.path (rest z ⟨g.safe,g.line,flag,val,?_,?_,acc,?_⟩)
  · intro j hj
    rw [keep _ (by unfold Site.ret; omega) (by unfold Site.ret; omega)
      (by unfold Site.ret Site.acc; omega),other _ (by unfold Site.ret; omega)]
    exact ret j hj
  · rw [keep _ (by omega) (by omega) (by unfold Site.acc; omega),other _ (by omega)]
    exact tmp
  · rintro r ⟨nf,range,nt,na,nc⟩
    rw [keep r nf (by omega) na,aside r (fun e => nc e)]
    exact frame r nt (by omega)

/-- A site without a carry register has a single path. -/
theorem straight (code : Code c C) (wf : c.Wf) (plain : c.cc = none)
    (hc : (P.env t).code = C) (safe : s.fault = false) (line : s.pc = c.pc)
    (res : s.regs c.res = some b.toNat) :
    ∃ z, Prefix P t R M N C s c.join z ∧ Packed c b s z := by
  obtain ⟨u,h,tmp,ret,frame⟩ := split (R := R) (M := M) (N := N) code wf hc safe line res
  have below := wf.1
  have high := wf.2.1
  have here : u.pc = c.copy := by
    rw [h.line,Site.copy,plain]
    rfl
  obtain ⟨z,g,flag,val,acc,keep⟩ := copy (R := R) (M := M) (N := N) (b := b) code wf hc
    h.safe here ret
  refine ⟨z,⟨hc,h.path.before g.path,g.safe,g.line⟩,g.safe,g.line,flag,val,?_,?_,acc,?_⟩
  · intro j hj
    rw [keep _ (by unfold Site.ret; omega) (by unfold Site.ret; omega)
      (by unfold Site.ret Site.acc; omega)]
    exact ret j hj
  · rw [keep _ (by omega) (by omega) (by unfold Site.acc; omega)]
    exact tmp
  · rintro r ⟨nf,range,nt,na,-⟩
    rw [keep r nf (by omega) na]
    exact frame r nt (by omega)

/-! ## The ballot of white -/

/-- The merge point `pc` of white. The predicate of the ballot is the
flag itself and the mask selects every lane. -/
structure Ballot where
  pc : ℕ
  flag : ℕ
  tmp : ℕ

namespace Ballot

/-- The complement of the flag, the predicate, the mask and the ballot. -/
def reject (v : Ballot) : ℕ := v.tmp
def accept (v : Ballot) : ℕ := v.tmp+1
def mask (v : Ballot) : ℕ := v.tmp+2
def votes (v : Ballot) : ℕ := v.tmp+3

def stop (v : Ballot) : ℕ := v.pc+3

structure Code (v : Ballot) (C : List PInstr) : Prop where
  below : v.flag < v.tmp
  reject : C[v.pc]? = some (none,.alu (.setp .eq 16 true) v.reject [.reg v.flag,.imm 0])
  accept : C[v.pc+1]? = some (none,.alu (.setp .ne 16 true) v.accept [.reg v.flag,.imm 0])
  mask : C[v.pc+2]? = some (none,.alu .mov v.mask [.imm 4294967295])
  /-- The ballot reads the predicate without negation under the full mask. -/
  vote : C[v.stop]? = some (none,.vote .ballot v.votes (.reg v.accept) false (.reg v.mask))

/-- The state at the ballot. -/
structure Ready (v : Ballot) (b : Bool) (y z : Thread) : Prop where
  safe : z.fault = false
  line : z.pc = v.stop
  reject : z.regs v.reject = some (!b).toNat
  accept : z.regs v.accept = some b.toNat
  mask : z.regs v.mask = some 4294967295
  keep : ∀ r, r < v.tmp ∨ v.tmp+3 ≤ r → z.regs r = y.regs r

variable {v : Ballot}

/-- From the merge point to the ballot. The quick decision enters here. -/
theorem run (code : Code v C) (hc : (P.env t).code = C)
    (safe : y.fault = false) (line : y.pc = v.pc)
    (flag : y.regs v.flag = some b.toNat) :
    ∃ z, Prefix P t R M N C y v.stop z ∧ Ready v b y z := by
  have below := code.below
  have nf : v.flag ≠ v.tmp ∧ v.flag ≠ v.tmp+1 := by omega
  have h := Prefix.start (R := R) (M := M) (N := N) hc safe line
  have h := h.alu code.reject [b.toNat,0] (!b).toNat rfl
    (by simp [TState.val,flag]) rfl reject_eq
  have h := h.alu code.accept [b.toNat,0] b.toNat rfl
    (by simp [TState.val,TState.set,TState.adv,Ballot.reject,nf,flag]) rfl accept_eq
  have h := h.alu code.mask [4294967295] 4294967295 rfl
    (by simp [TState.val]) rfl rfl
  refine ⟨_,h,h.safe,h.line,?_,?_,?_,?_⟩
  · simp [TState.set,TState.adv,Ballot.reject,Ballot.accept,Ballot.mask]
  · simp [TState.set,TState.adv,Ballot.accept,Ballot.mask]
  · simp [TState.set,TState.adv]
  · intro r hr
    have n₀ : r ≠ v.tmp := by omega
    have n₁ : r ≠ v.tmp+1 := by omega
    have n₂ : r ≠ v.tmp+2 := by omega
    simp [TState.set,TState.adv,Ballot.reject,Ballot.accept,Ballot.mask,n₀,n₁,n₂]

end Ballot

/-! ## The shuffle operand of gadget -/

/-- The block before the shuffle of gadget. `side` is a register move
`(destination, source)` that precedes the merge point `pc`. -/
structure Shuffle where
  pc : ℕ
  flag : ℕ
  operand : ℕ
  side : Option (ℕ × ℕ)

namespace Shuffle

def stop (g : Shuffle) : ℕ := g.pc+1

/-- Where the slow path enters. -/
def enter (g : Shuffle) : ℕ := g.pc-(if g.side.isSome then 1 else 0)

structure Code (g : Shuffle) (C : List PInstr) : Prop where
  operand : C[g.pc]? = some (none,.alu (.cvt 32 16 true) g.operand [.reg g.flag])
  side : g.side.elim True fun d =>
    C[g.enter]? = some (none,.alu .mov d.1 [.reg d.2]) ∧ g.enter+1 = g.pc ∧
      d.1 ≠ g.flag ∧ d.1 ≠ g.operand

/-- The state at the shuffle. -/
structure Ready (g : Shuffle) (b : Bool) (y z : Thread) : Prop where
  safe : z.fault = false
  line : z.pc = g.stop
  operand : z.regs g.operand = some b.toNat
  keep : ∀ r, r ≠ g.operand → z.regs r = y.regs r

variable {g : Shuffle}

/-- From the merge point to the shuffle. The quick decision enters here. -/
theorem run (code : Code g C) (hc : (P.env t).code = C)
    (safe : y.fault = false) (line : y.pc = g.pc)
    (flag : y.regs g.flag = some b.toNat) :
    ∃ z, Prefix P t R M N C y g.stop z ∧ Ready g b y z := by
  have h := (Prefix.start (R := R) (M := M) (N := N) hc safe line).alu code.operand
    [b.toNat] b.toNat rfl (by simp [TState.val,flag]) rfl operand_eq
  refine ⟨_,h,h.safe,h.line,by simp [TState.set,TState.adv],fun r ne => ?_⟩
  simp [TState.set,TState.adv,ne]

/-- The state at the shuffle on the slow path. The destination of the
register move holds the value of its source. -/
structure Left (g : Shuffle) (b : Bool) (y z : Thread) : Prop where
  safe : z.fault = false
  line : z.pc = g.stop
  operand : z.regs g.operand = some b.toNat
  moved : ∀ d, g.side = some d → z.regs d.1 = y.regs d.2
  keep : ∀ r, r ≠ g.operand → (∀ d, g.side = some d → r ≠ d.1) → z.regs r = y.regs r

/-- The slow path executes the register move first. -/
theorem slow (code : Code g C) (hc : (P.env t).code = C)
    (safe : y.fault = false) (line : y.pc = g.enter)
    (flag : y.regs g.flag = some b.toNat)
    (source : ∀ d, g.side = some d → ∃ x, y.regs d.2 = some x) :
    ∃ z, Prefix P t R M N C y g.stop z ∧ Left g b y z := by
  cases e : g.side with
  | none =>
    have here : y.pc = g.pc := by
      rw [line,enter,e]
      rfl
    obtain ⟨z,h,ready⟩ := run (R := R) (M := M) (N := N) code hc safe here flag
    exact ⟨z,h,ready.safe,ready.line,ready.operand,fun _ k => (by rw [e] at k; cases k),
      fun r ne _ => ready.keep r ne⟩
  | some d =>
    obtain ⟨x,hx⟩ := source d e
    have side := code.side
    rw [e] at side
    obtain ⟨insn,next,nf,no⟩ := side
    have h := (Prefix.start (R := R) (M := M) (N := N) hc safe line).alu insn
      [x] x rfl (by simp [TState.val,hx]) rfl rfl
    obtain ⟨z,k,ready⟩ := run (R := R) (M := M) (N := N) (b := b) code hc h.safe
      (h.line.trans next) (by simp [TState.set,TState.adv,Ne.symm nf,flag])
    refine ⟨z,⟨hc,h.path.before k.path,k.safe,k.line⟩,ready.safe,ready.line,ready.operand,?_,?_⟩
    · intro d' e'
      rw [e] at e'
      cases e'
      rw [ready.keep _ no,hx]
      simp [TState.set,TState.adv]
    · intro r ne nd
      rw [ready.keep r ne]
      simp [TState.set,TState.adv,nd d e]

end Shuffle

/-! ## From the comparison to the warp instruction -/

/-- White, from the result of the comparison to the ballot. -/
theorem Ballot.exit {v : Ballot} (code : Flag.Code c C) (wf : c.Wf) (plain : c.cc = none)
    (tail : v.Code C) (pc : v.pc = c.join) (reg : v.flag = c.flag)
    (hc : (P.env t).code = C) (safe : s.fault = false) (line : s.pc = c.pc)
    (res : s.regs c.res = some b.toNat) :
    ∃ y z, Prefix P t R M N C s v.stop z ∧ Packed c b s y ∧ v.Ready b y z := by
  obtain ⟨y,h,packed⟩ := straight (R := R) (M := M) (N := N) code wf plain hc safe line res
  obtain ⟨z,k,ready⟩ := Ballot.run (R := R) (M := M) (N := N) (b := b) tail hc packed.safe
    (packed.line.trans pc.symm) (reg ▸ packed.flag)
  exact ⟨y,z,⟨hc,h.path.before k.path,k.safe,k.line⟩,packed,ready⟩

/-- Gadget, from the result of the comparison to the shuffle, for every
value of the invalidated carry register. The source of the register move
must be defined and outside the registers of the block. -/
theorem Shuffle.exit {g : Shuffle} (code : Flag.Code c C) (wf : c.Wf)
    (tail : g.Code C) (pc : g.enter = c.join) (reg : g.flag = c.flag)
    (hc : (P.env t).code = C) (safe : s.fault = false) (line : s.pc = c.pc)
    (res : s.regs c.res = some b.toNat)
    (source : ∀ d, g.side = some d → c.Kept d.2 ∧ ∃ x, s.regs d.2 = some x)
    (rest : ∀ y z, Packed c b s y → g.Left b y z → Path P t R M N H z blank) :
    Path P t R M N H s blank := by
  refine Flag.run code wf hc safe line res fun y packed => ?_
  obtain ⟨z,k,left⟩ := Shuffle.slow (R := R) (M := M) (N := N) (b := b) tail hc packed.safe
    (packed.line.trans pc.symm) (reg ▸ packed.flag) (fun d e => by
      obtain ⟨kept,x,hx⟩ := source d e
      exact ⟨x,(packed.keep _ kept).trans hx⟩)
  exact Path.before k.path (rest y z packed left)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Flag
