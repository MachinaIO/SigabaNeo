import SigabaNeoStd.GPU.PTX.Block.Fields
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientShift

/-!
# The six-bit normalisation of the quotient denominator

Before the quotient loop the compiler shifts the 256-bit denominator left
by six bits. It unrolls six one-bit shifts of the upper seven words into
forty-two cells of three instructions, stores each word of the last round
to its local slot and shifts the lowest word once. The three compiled
copies differ only by a register offset, so one proof covers every site
that carries a code certificate.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Normalize
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Shift (Run)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- A compiled copy starts at `pc`. Register `ptr` addresses the local
remainder array, as in `Shift.Site`. The denominator registers lie up to
seventy-five places below it. -/
structure Site where
  pc : ℕ
  ptr : ℕ
  le : 75 ≤ ptr

namespace Site

def base (c : Site) : ℕ := c.ptr-75

def offset (i : ℕ) : ℕ := [0,17,37,56,62,68,73,74].getD i 0

/-- The register that holds denominator word `i` on entry. Word seven is
the upper half of a 64-bit register. -/
def word (c : Site) (i : ℕ) : ℕ := c.base + offset i

/-- The register that addresses the local denominator array. -/
def slot (c : Site) : ℕ := c.base+76

/-- The 32-bit copy of word seven. -/
def cut (c : Site) : ℕ := c.base+151

/-- The two temporaries and the result of cell `q`. -/
def tmp (c : Site) (q : ℕ) : ℕ := c.base+152+3*q
def aux (c : Site) (q : ℕ) : ℕ := c.base+153+3*q
def res (c : Site) (q : ℕ) : ℕ := c.base+154+3*q

/-- The register of the shifted lowest word. -/
def last (c : Site) : ℕ := c.base+278

/-- The source of the left shift in the first round. -/
def src (c : Site) (q : ℕ) : ℕ := if q = 0 then c.cut else c.word (7-q)

/-- The register that holds word `i` of the shifted denominator on exit. -/
def out (c : Site) (i : ℕ) : ℕ := if i = 0 then c.last else c.res (42-i)

def stop (c : Site) := c.pc+136

/-- The registers that the block leaves unchanged. -/
def Kept (c : Site) (r : ℕ) : Prop := r < c.cut ∨ c.last < r

end Site

/-- Cell `q` shifts word `7 - q % 7` in round `q / 7 + 1`. The first round
joins two shifted words. Each later round inserts one more input bit below
the previous result. -/
def cell (c : Site) (q : ℕ) : List PInstr :=
  if q < 7 then
    [(none,.alu (.shl 32) (c.tmp q) [.reg (c.src q),.imm 1]),
     (none,.alu (.shr 32 false) (c.aux q) [.reg (c.word (6-q)),.imm 31]),
     (none,.alu (.or 32) (c.res q) [.reg (c.aux q),.reg (c.tmp q)])]
  else
    [(none,.alu (.shr 32 false) (c.tmp q) [.reg (c.word (6-q%7)),.imm (31-q/7)]),
     (none,.alu (.and 32) (c.aux q) [.reg (c.tmp q),.imm 1]),
     (none,.alu (.bfi 32) (c.res q) [.reg (c.res (q-7)),.reg (c.aux q),.imm 1,.imm 31])]

/-- A cell of the last round followed by the store of its word. -/
def final (c : Site) (m : ℕ) : List PInstr :=
  cell c (35+m) ++
    [(none,.st .weak (.sp .local) 4 (.disp c.slot 64 ((4*(7-m) : ℕ) : ℤ)) [.reg (c.res (35+m))])]

def program (c : Site) : List PInstr :=
  (none,.alu (.cvt 32 64 false) c.cut [.reg (c.word 7)]) ::
    ((List.range 35).flatMap (cell c) ++ (List.range 7).flatMap (final c) ++
      [(none,.alu (.shl 32) c.last [.reg (c.word 0),.imm 6]),
       (none,.st .weak (.sp .local) 4 (.disp c.slot 64 ((4*0 : ℕ) : ℤ)) [.reg c.last])])

/-- The 136 instructions of a site, with every operand and width. -/
def Code (c : Site) (C : List PInstr) : Prop := (C.drop c.pc).take 136 = program c

variable {c : Site} {C : List PInstr} {i j k m q : ℕ}

theorem Code.get (h : Code c C) (hm : m < 136) : C[c.pc+m]? = (program c)[m]? := by
  rw [← h,List.getElem?_take_of_lt hm,List.getElem?_drop]

theorem Code.cell (h : Code c C) (hq : q < 35) (hi : i < 3) :
    C[c.pc+(1+3*q)+i]? = (cell c q)[i]? := by
  rw [Nat.add_assoc,h.get (by omega)]
  interval_cases q <;> interval_cases i <;> rfl

theorem Code.final (h : Code c C) (hm : m < 7) (hi : i < 4) :
    C[c.pc+(106+4*m)+i]? = (final c m)[i]? := by
  rw [Nat.add_assoc,h.get (by omega)]
  interval_cases m <;> interval_cases i <;> rfl

/-! ## Registers -/

theorem offset_le : ∀ i < 8, Site.offset i ≤ 74 := by decide

theorem Site.slot_eq (c : Site) : c.slot = c.ptr+1 := by
  have := c.le
  unfold Site.slot Site.base
  omega

theorem Site.Kept.word (c : Site) (hi : i < 8) : c.Kept (c.word i) := by
  have := offset_le i hi
  unfold Site.Kept Site.word Site.cut
  omega

theorem Site.Kept.slot (c : Site) : c.Kept c.slot := by
  unfold Site.Kept Site.slot Site.cut
  omega

/-- A register outside the three that cell `q` writes. -/
def Off (c : Site) (q r : ℕ) : Prop := r ≠ c.tmp q ∧ r ≠ c.aux q ∧ r ≠ c.res q

theorem Off.kept {r : ℕ} (hq : q < 42) (hr : c.Kept r) : Off c q r := by
  unfold Site.Kept Site.cut Site.last at hr
  unfold Off Site.tmp Site.aux Site.res
  omega

theorem Off.cut : Off c q c.cut := by
  unfold Off Site.tmp Site.aux Site.res Site.cut
  omega

theorem Off.res (ne : k ≠ q) : Off c q (c.res k) := by
  unfold Off Site.tmp Site.aux Site.res
  omega

theorem tmp_ne_aux : c.tmp q ≠ c.aux q := by
  unfold Site.tmp Site.aux
  omega

/-! ## Word arithmetic -/

/-- One more doubling of the denominator, word by word. -/
theorem value (d : ℕ) (hj : j ≤ 5) (hm : m < 7) :
    Fixed.word (2^(j+1)*d) (7-m) =
      (2*Fixed.word (2^j*d) (7-m) + Fixed.word d (6-m) / 2^(31-j) % 2) % 2^32 := by
  unfold Fixed.word
  interval_cases j <;> interval_cases m <;> omega

theorem alu_join {a w : ℕ} (hw : w < 2^32) :
    (AluOp.or 32).apply [(AluOp.shr 32 false).apply [w,31],(AluOp.shl 32).apply [a,1]] =
      (2*a + w / 2^31 % 2) % 2^32 := by
  have carry : w / 2^31 < 2^1 := by omega
  have left : a <<< 1 % 2^32 = 2^1 * (a % 2^31) := by
    rw [Nat.shiftLeft_eq]
    omega
  change ((w % 2^32) >>> 31 ||| a <<< 1 % 2^32) % 2^32 = _
  rw [Nat.mod_eq_of_lt hw,Nat.shiftRight_eq_div_pow,left,Nat.lor_comm,
    ← Nat.two_pow_add_eq_or_of_lt carry]
  omega

theorem alu_insert {a w n : ℕ} (hw : w < 2^32) (hn : n ≤ 31) :
    (AluOp.bfi 32).apply [a,(AluOp.and 32).apply [(AluOp.shr 32 false).apply [w,n],1],1,31] =
      (2*a + w / 2^n % 2) % 2^32 := by
  have bit : (AluOp.and 32).apply [(AluOp.shr 32 false).apply [w,n],1] = w / 2^n % 2 := by
    change ((w % 2^32) >>> Nat.min (n % 2^32) 32 &&& 1) % 2^32 = _
    have small : Nat.min n 32 = n := by
      change (if n ≤ 32 then n else 32) = n
      rw [ite_eq_left (by omega)]
    rw [Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt (by omega : n < 2^32),small,
      Nat.shiftRight_eq_div_pow,Nat.and_one_is_mod]
    omega
  rw [bit]
  have e : 2*a + w / 2^n % 2 = joinBits 1 a (w / 2^n % 2) := by
    unfold joinBits
    omega
  rw [e]
  refine restoreBits _ _ 32 fun i hi => ?_
  rw [joinBits_test]
  by_cases h : i < 1
  · have : i = 0 := by omega
    subst i
    simp
  · have : (1 % 256 ≤ i ∧ i < 1 % 256 + 31 % 256) := by omega
    simp [this,h]

theorem first (d : ℕ) (hq : q < 7) :
    (AluOp.or 32).apply [(AluOp.shr 32 false).apply [Fixed.word d (6-q),31],
      (AluOp.shl 32).apply [Fixed.word d (7-q),1]] =
      Fixed.word (2^(q/7+1)*d) (7-q%7) := by
  rw [alu_join (Fixed.word_lt _ _),show q/7 = 0 by omega,
    show q%7 = q by omega,value d (j := 0) (by decide) hq]
  simp

theorem next (d : ℕ) (h7 : 7 ≤ q) (hq : q < 42) :
    (AluOp.bfi 32).apply [Fixed.word (2^((q-7)/7+1)*d) (7-(q-7)%7),
      (AluOp.and 32).apply [(AluOp.shr 32 false).apply [Fixed.word d (6-q%7),31-q/7],1],1,31] =
      Fixed.word (2^(q/7+1)*d) (7-q%7) := by
  obtain ⟨j,m,hj,hm,rfl⟩ : ∃ j m, j ≤ 4 ∧ m < 7 ∧ q = 7*(j+1)+m :=
    ⟨q/7-1,q%7,by omega,by omega,by omega⟩
  rw [alu_insert (Fixed.word_lt _ _) (by omega),show (7*(j+1)+m-7)/7+1 = j+1 by omega,
    show (7*(j+1)+m-7)%7 = m by omega,show (7*(j+1)+m)/7 = j+1 by omega,
    show (7*(j+1)+m)%7 = m by omega,value d (j := j+1) (by omega) hm]

theorem bottom (d : ℕ) : (AluOp.shl 32).apply [Fixed.word d 0,6] = Fixed.word (64*d) 0 := by
  change Fixed.word d 0 <<< 6 % 2^32 = _
  rw [Nat.shiftLeft_eq]
  unfold Fixed.word
  omega

theorem sixth (d : ℕ) (hm : m < 7) :
    Fixed.word (2^((35+m)/7+1)*d) (7-(35+m)%7) = Fixed.word (64*d) (7-m) := by
  rw [show (35+m)/7 = 5 by omega,show (35+m)%7 = m by omega]
  rfl

/-! ## One cell -/

variable {T : Type} {P : Machine T} {t : T} {M N : Mem} {s z : Thread} {p : ℕ}
  {U : WriteSet} {d h l : ℕ}

/-- The registers after the first `n` cells. -/
structure Regs (c : Site) (d : ℕ) (s : Thread) (n : ℕ) (z : Thread) : Prop where
  cut : z.regs c.cut = some (Fixed.word d 7)
  vals : ∀ k < n, z.regs (c.res k) = some (Fixed.word (2^(k/7+1)*d) (7-k%7))
  frame : ∀ r, c.Kept r → z.regs r = s.regs r

theorem cell_regs {r a b v : ℕ} (hr : Off c q r) :
    ((((z.set (c.tmp q) a).adv.set (c.aux q) b).adv.set (c.res q) v).adv).regs r = z.regs r := by
  simp [TState.set,TState.adv,hr.1,hr.2.1,hr.2.2]

theorem cell_done {a b v : ℕ} (g : Regs c d s q z) (hq : q < 42)
    (hv : v = Fixed.word (2^(q/7+1)*d) (7-q%7)) :
    Regs c d s (q+1) (((z.set (c.tmp q) a).adv.set (c.aux q) b).adv.set (c.res q) v).adv := by
  refine ⟨(cell_regs Off.cut).trans g.cut,fun k hk => ?_,
    fun r hr => (cell_regs (Off.kept hq hr)).trans (g.frame r hr)⟩
  by_cases e : k = q
  · subst k
    simp [TState.set,TState.adv,hv]
  · exact (cell_regs (Off.res e)).trans (g.vals k (by omega))

theorem cell_step (run : Run P t M N C s p z U) (code : ∀ i < 3, C[p+i]? = (cell c q)[i]?)
    (hq : q < 42) (words : ∀ i < 7, s.regs (c.word i) = some (Fixed.word d i))
    (g : Regs c d s q z) :
    ∃ y, Run P t M N C s (p+3) y U ∧ Regs c d s (q+1) y := by
  have w : ∀ i < 7, z.regs (c.word i) = some (Fixed.word d i) := fun i hi =>
    (g.frame _ (Site.Kept.word c (by omega))).trans (words i hi)
  have wt : ∀ i < 8, c.word i ≠ c.tmp q := fun i hi =>
    (Off.kept hq (Site.Kept.word c hi)).1
  by_cases lo : q < 7
  · have e : cell c q = _ := ite_eq_left lo
    have a : z.regs (c.src q) = some (Fixed.word d (7-q)) := by
      unfold Site.src
      split
      · subst q
        exact g.cut
      · exact w _ (by omega)
    have r₁ := run.alu (r := c.tmp q) ((code 0 (by decide)).trans (by rw [e]; rfl))
      [Fixed.word d (7-q),1] _ rfl (by simp [TState.val,a]) rfl rfl
    have r₂ := r₁.alu (r := c.aux q) ((code 1 (by decide)).trans (by rw [e]; rfl))
      [Fixed.word d (6-q),31] _ rfl
      (by simp [TState.val,TState.set,TState.adv,wt (6-q) (by omega),w (6-q) (by omega)]) rfl rfl
    have r₃ := r₂.alu (r := c.res q) ((code 2 (by decide)).trans (by rw [e]; rfl))
      [(AluOp.shr 32 false).apply [Fixed.word d (6-q),31],
        (AluOp.shl 32).apply [Fixed.word d (7-q),1]] _ rfl
      (by simp [TState.val,TState.set,TState.adv,tmp_ne_aux]) rfl (first d lo)
    exact ⟨_,r₃,cell_done g hq rfl⟩
  · have e : cell c q = _ := ite_eq_right lo
    have prev := g.vals (q-7) (by omega)
    have off : Off c q (c.res (q-7)) := Off.res (by omega)
    have r₁ := run.alu (r := c.tmp q) ((code 0 (by decide)).trans (by rw [e]; rfl))
      [Fixed.word d (6-q%7),31-q/7] _ rfl (by simp [TState.val,w (6-q%7) (by omega)]) rfl rfl
    have r₂ := r₁.alu (r := c.aux q) ((code 1 (by decide)).trans (by rw [e]; rfl))
      [(AluOp.shr 32 false).apply [Fixed.word d (6-q%7),31-q/7],1] _ rfl
      (by simp [TState.val,TState.set,TState.adv]) rfl rfl
    have r₃ := r₂.alu (r := c.res q) ((code 2 (by decide)).trans (by rw [e]; rfl))
      [Fixed.word (2^((q-7)/7+1)*d) (7-(q-7)%7),
        (AluOp.and 32).apply [(AluOp.shr 32 false).apply [Fixed.word d (6-q%7),31-q/7],1],1,31] _ rfl
      (by simp [TState.val,TState.set,TState.adv,off.1,off.2.1,prev]) rfl
      (next d (by omega) hq)
    exact ⟨_,r₃,cell_done g hq rfl⟩

/-! ## The first five rounds -/

theorem rounds (code : Code c C) (hc : (P.env t).code = C) (safe : s.fault = false)
    (line : s.pc = c.pc) (words : ∀ i < 7, s.regs (c.word i) = some (Fixed.word d i))
    (top : s.regs (c.word 7) = some h) (high : h % 2^32 = Fixed.word d 7) :
    ∀ n ≤ 35, ∃ z, Run P t M N C s (c.pc+(1+3*n)) z blank ∧ Regs c d s n z := by
  intro n
  induction n with
  | zero =>
    intro _
    have r := (Run.start (M := M) (N := N) hc safe line).alu
      ((code.get (m := 0) (by decide)).trans rfl) [h] (Fixed.word d 7) rfl
      (by simp [TState.val,top]) rfl
      (by
        change h % 2^64 % 2^32 = _
        rw [← high]
        omega)
    refine ⟨_,r,?_,fun k hk => by omega,fun r hr => ?_⟩
    · simp [TState.set,TState.adv]
    · have ne : r ≠ c.cut := by
        unfold Site.Kept Site.last Site.cut at *
        omega
      simp [TState.set,TState.adv,ne]
  | succ n ih =>
    intro hn
    obtain ⟨z,run,g⟩ := ih (by omega)
    obtain ⟨y,run',g'⟩ := cell_step run (fun i hi => code.cell (by omega) hi) (by omega) words g
    exact ⟨y,run'.move (by omega),g'⟩

/-! ## The last round -/

variable {W : ℕ → WriteSet}

theorem stored (code : Code c C) (hc : (P.env t).code = C) (safe : s.fault = false)
    (line : s.pc = c.pc) (ptr : s.regs c.slot = some l) (room : l+32 ≤ 2^64)
    (words : ∀ i < 7, s.regs (c.word i) = some (Fixed.word d i))
    (top : s.regs (c.word 7) = some h) (high : h % 2^32 = Fixed.word d 7)
    (stores : ∀ i < 8, Store (P.env t) N (.sp .local) 4 (l+4*i) (Fixed.word (64*d) i) (W i)) :
    ∀ m ≤ 7, ∃ z, Run P t M N C s (c.pc+(106+4*m)) z (fun a => ∃ i, 7-m < i ∧ i < 8 ∧ W i a) ∧
      Regs c d s (35+m) z := by
  intro m
  induction m with
  | zero =>
    intro _
    obtain ⟨z,run,g⟩ := rounds (M := M) (N := N) code hc safe line words top high 35 le_rfl
    refine ⟨z,run.cast fun a => ⟨False.elim,?_⟩,g⟩
    rintro ⟨i,lo,hi,-⟩
    omega
  | succ m ih =>
    intro hm
    obtain ⟨z,run,g⟩ := ih (by omega)
    obtain ⟨y,run',g'⟩ := cell_step run
      (fun i hi => (code.final (m := m) (by omega) (i := i) (by omega)).trans
        (List.getElem?_append_left (by
          unfold cell
          split <;> simp <;> omega)))
      (by omega) words g
    have hp : y.regs c.slot = some l := (g'.frame _ (Site.Kept.slot c)).trans ptr
    have v := (g'.vals (35+m) (by omega)).trans (congrArg some (sixth d (by omega : m < 7)))
    have st := run'.store (addr := l+4*(7-m)) (v := Fixed.word (64*d) (7-m))
      ((code.final (m := m) (by omega) (i := 3) (by decide)).trans (by
        unfold final cell
        split <;> rfl))
      (by
        change Option.map _ _ = _
        rw [hp]
        exact congrArg some (Shift.address room (by omega)))
      (by simpa [TState.val] using v)
      (stores (7-m) (by omega))
    refine ⟨_,(st.move (by omega)).cast fun a => ?_,?_⟩
    · constructor
      · rintro (⟨i,lo,hi,hw⟩|hw)
        · exact ⟨i,by omega,hi,hw⟩
        · exact ⟨7-m,by omega,by omega,hw⟩
      · rintro ⟨i,lo,hi,hw⟩
        by_cases e : i = 7-m
        · subst i
          exact .inr hw
        · exact .inl ⟨i,by omega,hi,hw⟩
    · exact ⟨g'.cut,g'.vals,g'.frame⟩

/-- Functional correctness of one compiled copy. On entry the registers
`c.word i` hold the words of `d`, the highest as the low half of a wider
value. On exit the registers `c.out i` hold the words of `64 * d`, each is
stored to its local slot, and every register outside the range from
`c.cut` to `c.last` keeps its value. -/
theorem run {R : Loc → Prop} (code : Code c C) (hc : (P.env t).code = C)
    (safe : s.fault = false) (line : s.pc = c.pc)
    (ptr : s.regs c.slot = some l) (room : l+32 ≤ 2^64)
    (words : ∀ i < 7, s.regs (c.word i) = some (Fixed.word d i))
    (top : s.regs (c.word 7) = some h) (high : h % 2^32 = Fixed.word d 7)
    (stores : ∀ i < 8, Store (P.env t) N (.sp .local) 4 (l+4*i) (Fixed.word (64*d) i) (W i)) :
    ∃ z, Lane P t R M N s z (fun a => ∃ i < 8, W i a) ∧ z.fault = false ∧ z.pc = c.stop ∧
      (∀ i < 8, z.regs (c.out i) = some (Fixed.word (64*d) i)) ∧
      ∀ r, c.Kept r → z.regs r = s.regs r := by
  obtain ⟨y,run,g⟩ := stored (M := M) code hc safe line ptr room words top high stores 7 le_rfl
  have hp : y.regs c.slot = some l := (g.frame _ (Site.Kept.slot c)).trans ptr
  have w₀ : y.regs (c.word 0) = some (Fixed.word d 0) :=
    (g.frame _ (Site.Kept.word c (by decide))).trans (words 0 (by decide))
  have sl : c.slot ≠ c.last := by
    unfold Site.slot Site.last
    omega
  have r₁ := run.alu ((code.get (m := 134) (by decide)).trans rfl) [Fixed.word d 0,6] _ rfl
    (by simp [TState.val,w₀]) rfl (bottom d)
  have r₂ := r₁.store ((code.get (m := 135) (by decide)).trans rfl)
    (addr := l+4*0) (v := Fixed.word (64*d) 0)
    (by
      change Option.map _ _ = _
      rw [show TState.regs _ c.slot = some l by simp [TState.set,TState.adv,sl,hp]]
      exact congrArg some (Shift.address room (by decide)))
    (by simp [TState.val,TState.set,TState.adv])
    (stores 0 (by decide))
  have r₃ := r₂.cast (U := fun a => ∃ i < 8, W i a) fun a => by
    constructor
    · rintro (⟨i,-,hi,hw⟩|hw)
      · exact ⟨i,hi,hw⟩
      · exact ⟨0,by decide,hw⟩
    · rintro ⟨i,hi,hw⟩
      by_cases e : i = 0
      · subst i
        exact .inr hw
      · exact .inl ⟨i,by omega,hi,hw⟩
  refine ⟨_,Spec.inputs r₃.path fun _ b => b.elim,r₃.safe,r₃.line,?_,?_⟩
  · intro i hi
    by_cases e : i = 0
    · subst i
      simp [Site.out,TState.set,TState.adv]
    · have ne : c.res (42-i) ≠ c.last := by
        unfold Site.res Site.last
        omega
      have v := g.vals (42-i) (by omega)
      rw [show 42-i = 35+(7-i) by omega,sixth d (by omega),show 7-(7-i) = i by omega] at v
      rw [show 42-i = 35+(7-i) by omega] at ne
      simp [Site.out,e,TState.set,TState.adv,show 42-i = 35+(7-i) by omega,ne,v]
  · intro r hr
    have ne : r ≠ c.last := by
      unfold Site.Kept Site.cut Site.last at *
      omega
    simp [TState.set,TState.adv,ne,g.frame r hr]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Normalize
