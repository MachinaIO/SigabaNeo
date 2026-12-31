import SigabaNeoStd.GPU.PTX.Block.Prefix
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientNormalize

/-!
# The two initialisations of the quotient loop

Two short blocks surround the normalisation of the denominator. The first
one clears the eight words of the local quotient with nine instructions.
The second one is the entry of the division when the quotient does not
saturate. It narrows remainder word three to its 32-bit register, widens
the eight words of the shifted denominator and sets the loop counter to
229. It ends at the first instruction of the remainder shift.

Both blocks are stated over `Shift.Site`. The three compiled copies differ
only by its offsets, so one proof covers every site that carries a code
certificate.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Init
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Shift (Site Run)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-! ## Registers and positions -/

/-- The register that the clearing block sets to zero. -/
def zero (c : Site) : ℕ := c.ptr+75

/-- The register that addresses the local quotient array. -/
def quot (c : Site) : ℕ := c.ptr+2

/-- The 64-bit register whose low half is remainder word three. -/
def wide (c : Site) : ℕ := c.ptr+56

/-- The register that holds word `i` of the shifted denominator, which is
`Normalize.Site.out`. -/
def den (c : Site) (i : ℕ) : ℕ := if i = 0 then c.ptr+203 else c.ptr+79+3*(42-i)

/-- The register that receives the zero extension of denominator word `i`. -/
def ext (c : Site) (i : ℕ) : ℕ := c.ptr+215+i

/-- The first instruction of the clearing block. -/
def clear (c : Site) : ℕ := c.pc-169

/-- The first instruction after the clearing block, where the normalisation starts. -/
def cleared (c : Site) : ℕ := c.pc-160

/-- The first instruction of the entry block. -/
def enter (c : Site) : ℕ := c.pc-10

/-- The registers that the entry block leaves unchanged. It writes exactly
`c.word 3`, the eight registers `ext c i` and `c.count`. -/
def Kept (c : Site) (r : ℕ) : Prop := r < c.ptr+214 ∨ c.ptr+223 < r

/-! ## The programs -/

def wipe (c : Site) (i : ℕ) : PInstr :=
  (none,.st .weak (.sp .local) 4 (.disp (quot c) 64 ((4*i : ℕ) : ℤ)) [.reg (zero c)])

def widen (c : Site) (i : ℕ) : PInstr :=
  (none,.alu (.cvt 64 32 false) (ext c i) [.reg (den c i)])

def clearProgram (c : Site) : List PInstr :=
  [(none,.alu .mov (zero c) [.imm 0]),
   wipe c 0,wipe c 1,wipe c 2,wipe c 3,wipe c 4,wipe c 5,wipe c 6,wipe c 7]

def enterProgram (c : Site) : List PInstr :=
  [(none,.alu (.cvt 32 64 false) (c.word 3) [.reg (wide c)]),
   widen c 0,widen c 1,widen c 2,widen c 3,widen c 4,widen c 5,widen c 6,widen c 7,
   (none,.alu .mov c.count [.imm 229])]

/-- The nine and the ten instructions of a site, with every operand and width. -/
structure Code (c : Site) (C : List PInstr) : Prop where
  room : 169 ≤ c.pc
  wipes : (C.drop (clear c)).take 9 = clearProgram c
  widens : (C.drop (enter c)).take 10 = enterProgram c

variable {c : Site} {C : List PInstr} {i k m : ℕ}

theorem Code.clearGet (h : Code c C) (hm : m < 9) : C[clear c+m]? = (clearProgram c)[m]? := by
  rw [← h.wipes,List.getElem?_take_of_lt hm,List.getElem?_drop]

theorem Code.wipe (h : Code c C) (hi : i < 8) : C[clear c+(1+i)]? = some (wipe c i) := by
  rw [h.clearGet (by omega)]
  interval_cases i <;> rfl

theorem Code.enterGet (h : Code c C) (hm : m < 10) : C[enter c+m]? = (enterProgram c)[m]? := by
  rw [← h.widens,List.getElem?_take_of_lt hm,List.getElem?_drop]

theorem Code.widen (h : Code c C) (hi : i < 8) : C[enter c+(1+i)]? = some (widen c i) := by
  rw [h.enterGet (by omega)]
  interval_cases i <;> rfl

theorem Code.cleared (h : Code c C) : clear c+9 = cleared c := by
  have := h.room
  unfold Init.clear Init.cleared
  omega

theorem Code.entered (h : Code c C) : enter c+10 = c.pc := by
  have := h.room
  unfold Init.enter
  omega

/-! ## Registers -/

theorem den_lt (hi : i < 8) : c.ptr+183 < den c i ∧ den c i < c.ptr+204 := by
  unfold den
  split <;> omega

theorem den_inj (hi : i < 8) (hk : k < 8) (e : den c i = den c k) : i = k := by
  unfold den at e
  split at e <;> split at e <;> omega

/-- The denominator registers are the outputs of the normalisation. -/
theorem den_eq (n : Normalize.Site) (e : n.ptr = c.ptr) (hi : i < 8) : den c i = n.out i := by
  have := n.le
  unfold den Normalize.Site.out Normalize.Site.last Normalize.Site.res Normalize.Site.base
  split <;> omega

/-- The normalisation keeps the cleared register and the address of the quotient. -/
theorem zero_kept (n : Normalize.Site) (e : n.ptr = c.ptr) : n.Kept (zero c) := by
  have := n.le
  unfold Normalize.Site.Kept Normalize.Site.cut Normalize.Site.base zero
  omega

theorem quot_kept (n : Normalize.Site) (e : n.ptr = c.ptr) : n.Kept (quot c) := by
  have := n.le
  unfold Normalize.Site.Kept Normalize.Site.cut Normalize.Site.base quot
  omega

theorem Kept.word (c : Site) (hi : i < 8) (ne : i ≠ 3) : Kept c (c.word i) := by
  unfold Kept Site.word
  interval_cases i <;> simp [Site.offset] at ne ⊢

theorem word_three (c : Site) : c.word 3 = c.ptr+214 := rfl

theorem Kept.ptr (c : Site) : Kept c c.ptr := .inl (by omega)

theorem Kept.quot (c : Site) : Kept c (quot c) := .inl (by unfold Init.quot; omega)

theorem Kept.den (c : Site) (hi : i < 8) : Kept c (den c i) :=
  .inl (by have := den_lt (c := c) hi; omega)

theorem Kept.wide (c : Site) : Kept c (wide c) := .inl (by unfold Init.wide; omega)

/-- Every register that the remainder shift writes besides the words and its
counter copy is kept by the entry block. -/
theorem Kept.above {r : ℕ} (h : c.count < r) : Kept c r := .inr (by unfold Site.count at h; omega)

theorem word_zero (i : ℕ) : Fixed.word 0 i = 0 := by simp [Fixed.word]

/-! ## The clearing block -/

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem} {s z : Thread}
  {W : ℕ → WriteSet} {l h : ℕ} {y : ℕ → ℕ}

theorem wipes (code : Code c C) (hc : (P.env t).code = C) (safe : s.fault = false)
    (line : s.pc = clear c) (ptr : s.regs (quot c) = some l) (room : l+32 ≤ 2^64)
    (stores : ∀ i < 8, Store (P.env t) N (.sp .local) 4 (l+4*i) (Fixed.word 0 i) (W i)) :
    ∀ k ≤ 8, ∃ z, Run P t M N C s (clear c+(1+k)) z (fun a => ∃ i < k, W i a) ∧
      z.regs (zero c) = some 0 ∧ ∀ r, r ≠ zero c → z.regs r = s.regs r := by
  intro k
  induction k with
  | zero =>
    intro _
    have r := (Run.start (M := M) (N := N) hc safe line).alu
      ((code.clearGet (m := 0) (by decide)).trans rfl) [0] 0 rfl rfl rfl rfl
    refine ⟨_,r.cast fun a => ⟨False.elim,?_⟩,?_,fun r hr => ?_⟩
    · rintro ⟨i,hi,-⟩
      omega
    · simp [TState.set,TState.adv]
    · simp [TState.set,TState.adv,hr]
  | succ k ih =>
    intro hk
    obtain ⟨z,run,val,frame⟩ := ih (by omega)
    have hp : z.regs (quot c) = some l :=
      (frame _ (by unfold quot zero; omega)).trans ptr
    have st := run.store (code.wipe (i := k) (by omega)) (addr := l+4*k) (v := Fixed.word 0 k)
      (by
        change Option.map _ _ = _
        rw [hp]
        exact congrArg some (Shift.address room (by omega)))
      (by simp [TState.val,val,word_zero])
      (stores k (by omega))
    refine ⟨_,(st.move (by omega)).cast fun a => ?_,val,frame⟩
    constructor
    · rintro (⟨i,hi,hw⟩|hw)
      · exact ⟨i,by omega,hw⟩
      · exact ⟨k,by omega,hw⟩
    · rintro ⟨i,hi,hw⟩
      by_cases e : i = k
      · subst i
        exact .inr hw
      · exact .inl ⟨i,by omega,hw⟩

/-- Functional correctness of the clearing block. It stores the eight words
of zero to the local quotient at `l` and reaches the normalisation. Only the
register `zero c` changes, and it holds zero. -/
theorem run_clear (code : Code c C) (hc : (P.env t).code = C) (safe : s.fault = false)
    (line : s.pc = clear c) (ptr : s.regs (quot c) = some l) (room : l+32 ≤ 2^64)
    (stores : ∀ i < 8, Store (P.env t) N (.sp .local) 4 (l+4*i) (Fixed.word 0 i) (W i)) :
    ∃ z, Lane P t R M N s z (fun a => ∃ i < 8, W i a) ∧ z.fault = false ∧
      z.pc = cleared c ∧ z.regs (zero c) = some 0 ∧ ∀ r, r ≠ zero c → z.regs r = s.regs r := by
  obtain ⟨z,run,val,frame⟩ := wipes (M := M) code hc safe line ptr room stores 8 le_rfl
  exact ⟨z,Spec.inputs run.path fun _ b => b.elim,run.safe,run.line.trans code.cleared,val,
    frame⟩

/-! ## The entry block -/

theorem narrow (h : ℕ) : (AluOp.cvt 32 64 false).apply [h] = h % 2^32 := by
  change h % 2^64 % 2^32 = _
  omega

theorem widened (v : ℕ) : (AluOp.cvt 64 32 false).apply [v] = v % 2^32 := by
  change v % 2^32 % 2^64 = _
  omega

theorem set_eq (u : Thread) (a v : ℕ) : ((u.set a v).adv).regs a = some v := by
  simp [TState.set,TState.adv]

theorem set_ne (u : Thread) {r a : ℕ} (v : ℕ) (ne : r ≠ a) :
    ((u.set a v).adv).regs r = u.regs r := by
  simp [TState.set,TState.adv,ne]

theorem widens (code : Code c C) (hc : (P.env t).code = C) (safe : s.fault = false)
    (line : s.pc = enter c) (top : s.regs (wide c) = some h)
    (dens : ∀ i < 8, s.regs (den c i) = some (y i)) :
    ∀ k ≤ 8, ∃ z, Prefix P t R M N C s (enter c+(1+k)) z ∧
      z.regs (c.word 3) = some (h % 2^32) ∧
      (∀ i < k, z.regs (ext c i) = some (y i % 2^32)) ∧
      ∀ r, r < c.ptr+214 ∨ c.ptr+215+k ≤ r → z.regs r = s.regs r := by
  intro k
  induction k with
  | zero =>
    intro _
    have r := (Prefix.start (R := R) (M := M) (N := N) hc safe line).alu
      ((code.enterGet (m := 0) (by decide)).trans rfl) [h] _ rfl
      (by simp [TState.val,top]) rfl (narrow h)
    refine ⟨_,r,?_,fun i hi => by omega,fun r hr => ?_⟩
    · simp [TState.set,TState.adv]
    · simp [TState.set,TState.adv,word_three,show r ≠ c.ptr+214 by omega]
  | succ k ih =>
    intro hk
    obtain ⟨z,run,val,done,frame⟩ := ih (by omega)
    have dl := den_lt (c := c) (i := k) (by omega)
    have src : z.regs (den c k) = some (y k) :=
      (frame _ (.inl (by omega))).trans (dens k (by omega))
    have r := run.alu (code.widen (i := k) (by omega)) [y k] _ rfl
      (by simp [TState.val,src]) rfl (widened (y k))
    refine ⟨_,(show enter c+(1+k)+1 = enter c+(1+(k+1)) by omega) ▸ r,?_,fun i hi => ?_,
      fun r hr => ?_⟩
    · exact (set_ne z _ (by rw [word_three]; unfold ext; omega)).trans val
    · by_cases e : i = k
      · subst i
        exact set_eq _ _ _
      · exact (set_ne z _ (by unfold ext; omega)).trans (done i (by omega))
    · exact (set_ne z _ (by unfold ext; omega)).trans (frame r (by omega))

/-- The registers at the first instruction of the remainder shift. -/
structure Entered (c : Site) (s z : Thread) (h : ℕ) (y : ℕ → ℕ) : Prop where
  safe : z.fault = false
  line : z.pc = c.pc
  word : z.regs (c.word 3) = some (h % 2^32)
  exts : ∀ i < 8, z.regs (ext c i) = some (y i % 2^32)
  count : z.regs c.count = some 229
  frame : ∀ r, Kept c r → z.regs r = s.regs r

/-- Functional correctness of the entry block. It reads the wide register
`h` and the denominator registers `y`, writes no memory and reaches the
remainder shift with the loop counter 229. -/
theorem run_enter (code : Code c C) (hc : (P.env t).code = C) (safe : s.fault = false)
    (line : s.pc = enter c) (top : s.regs (wide c) = some h)
    (dens : ∀ i < 8, s.regs (den c i) = some (y i)) :
    ∃ z, Lane P t R M N s z blank ∧ Entered c s z h y := by
  obtain ⟨u,run,val,done,frame⟩ :=
    widens (R := R) (M := M) (N := N) code hc safe line top dens 8 le_rfl
  have r := run.mov (r := c.count) ((code.enterGet (m := 9) (by decide)).trans rfl) 229 rfl
  have cw : c.word 3 ≠ c.count := by
    rw [word_three]
    unfold Site.count
    omega
  refine ⟨_,r.path,r.safe,r.line.trans (by have := code.entered; omega),?_,fun i hi => ?_,?_,
    fun r hr => ?_⟩
  · simp [TState.set,TState.adv,cw,val]
  · have ne : ext c i ≠ c.count := by
      unfold ext Site.count
      omega
    simp [TState.set,TState.adv,ne,done i hi]
  · simp [TState.set,TState.adv]
  · have ne : r ≠ c.count := by
      unfold Kept at hr
      unfold Site.count
      omega
    simp [TState.set,TState.adv,ne,frame r (by unfold Kept at hr; omega)]

/-- The entry block on words. Remainder word three and the denominator
words arrive unchanged, and the other seven remainder words keep their
registers. -/
theorem run_words {x d : ℕ} (code : Code c C) (hc : (P.env t).code = C)
    (safe : s.fault = false) (line : s.pc = enter c) (top : s.regs (wide c) = some h)
    (high : h % 2^32 = Fixed.word x 3)
    (words : ∀ i < 8, i ≠ 3 → s.regs (c.word i) = some (Fixed.word x i))
    (dens : ∀ i < 8, s.regs (den c i) = some (Fixed.word d i)) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = c.pc ∧
      (∀ i < 8, z.regs (c.word i) = some (Fixed.word x i)) ∧
      (∀ i < 8, z.regs (ext c i) = some (Fixed.word d i)) ∧
      z.regs c.count = some 229 ∧ ∀ r, Kept c r → z.regs r = s.regs r := by
  obtain ⟨z,path,e⟩ := run_enter (R := R) (M := M) (N := N) code hc safe line top dens
  refine ⟨z,path,e.safe,e.line,fun i hi => ?_,fun i hi => ?_,e.count,e.frame⟩
  · by_cases e3 : i = 3
    · subst i
      exact e.word.trans (congrArg some high)
    · exact (e.frame _ (Kept.word c hi e3)).trans (words i hi e3)
  · exact (e.exts i hi).trans (congrArg some (Nat.mod_eq_of_lt (Fixed.word_lt d i)))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Init
