import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarArithmetic
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientGate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientRoundStep

/-!
# The stores of the numerator and the entry of the quotient

The scalar sampler squares its numerator and multiplies its two factors in
registers. Eight stores then write the square to the numerator of the local
frame, and the entry of the quotient follows: it clears the local quotient,
stores the denominator shifted left by six bits and compares the numerator
with it.

This file proves the eight stores and joins them with `Quotient.Gate.run`.
The block starts at the exit of `Scalar.Arithmetic` and ends at the first
instruction of the remainder shift or of the saturated exit. It writes
exactly the numerator, the denominator and the quotient of the frame of its
own thread, which then hold `x`, `64 * d` and zero. Every register below
`c.low` keeps its value, including the twenty-four coin bytes.

The three compiled copies differ only by their offsets, so one proof covers
every site that carries a code certificate.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Numerator
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Quotient.Shift (Run)
open Scalar.Depot

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-! ## Sites and programs -/

/-- Store `i` writes the register of square word `i` to word `i` of the
array that pointer zero addresses. -/
def put (c : Arithmetic.Site) (i : ℕ) : PInstr :=
  (none,.st .weak (.sp .local) 4 (.disp (c.ptr 0) 64 ((4*i : ℕ) : ℤ)) [.reg (c.num i)])

def program (c : Arithmetic.Site) : List PInstr :=
  [put c 0,put c 1,put c 2,put c 3,put c 4,put c 5,put c 6,put c 7]

/-- A compiled copy: the site of the product and the square, whose exit is
the first store, and the comparison of the entry of the quotient. -/
structure Site where
  arith : Arithmetic.Site
  lex : Lex.Site

namespace Site

/-- The first store of the numerator. -/
def pc (c : Site) : ℕ := c.arith.stop

/-- The entry of the quotient that follows the stores. -/
def gate (c : Site) : Quotient.Gate.Site := ⟨c.arith.shift,c.arith.normalize,c.lex⟩

/-- The first instruction of the remainder shift. -/
def ready (c : Site) : ℕ := c.gate.ready

/-- The first instruction of the saturated exit. -/
def full (c : Site) : ℕ := c.gate.full

/-- The registers below this one keep their values. -/
def low (c : Site) : ℕ := c.gate.low

end Site

/-- The eight stores of a site, with every operand and width, and the code
of the entry of the quotient. -/
structure Code (c : Site) (C : List PInstr) : Prop where
  stores : (C.drop c.pc).take 8 = program c.arith
  quotient : Quotient.Gate.Code c.gate C

variable {c : Site} {C : List PInstr} {i j m : ℕ}

theorem Code.get (h : Code c C) (hm : m < 8) : C[c.pc+m]? = (program c.arith)[m]? := by
  rw [← h.stores,List.getElem?_take_of_lt hm,List.getElem?_drop]

theorem Code.put (h : Code c C) (hi : i < 8) : C[c.pc+i]? = some (put c.arith i) := by
  rw [h.get hi]
  interval_cases i <;> rfl

/-- The stores end where the entry of the quotient starts. -/
theorem Site.next (c : Site) : c.pc+8 = c.gate.pc := by
  change c.arith.pc+153+8 = c.arith.pc+330-169
  omega

theorem Site.low_eq (c : Site) : c.low = c.arith.base+168 := rfl

/-! ## The eight stores -/

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem} {s s₀ z : Thread}
  {W : ℕ → WriteSet} {l : ℕ} {y : ℕ → ℕ}

theorem puts (code : Code c C) (hc : (P.env t).code = C) (safe : s.fault = false)
    (line : s.pc = c.pc) (ptr : s.regs (c.arith.ptr 0) = some l) (room : l+32 ≤ 2^64)
    (words : ∀ i < 8, s.regs (c.arith.num i) = some (y i))
    (mem : ∀ i < 8, Store (P.env t) N (.sp .local) 4 (l+4*i) (y i) (W i)) :
    ∀ k ≤ 8, ∃ z, Run P t M N C s (c.pc+k) z (fun a => ∃ i < k, W i a) ∧
      z.regs = s.regs := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨s,(Run.start (M := M) (N := N) hc safe line).cast fun a => ⟨False.elim,?_⟩,rfl⟩
    rintro ⟨i,hi,-⟩
    omega
  | succ k ih =>
    intro hk
    obtain ⟨z,run,regs⟩ := ih (by omega)
    have hp : z.regs (c.arith.ptr 0) = some l := (congrFun regs _).trans ptr
    have hv : z.regs (c.arith.num k) = some (y k) := (congrFun regs _).trans (words k (by omega))
    have st := run.store (code.put (i := k) (by omega)) (addr := l+4*k) (v := y k)
      (by
        change Option.map _ _ = _
        rw [hp]
        exact congrArg some (Quotient.Shift.address room (by omega)))
      (by simp [TState.val,hv])
      (mem k (by omega))
    refine ⟨_,(st.move (by omega)).cast fun a => ?_,regs⟩
    constructor
    · rintro (⟨i,hi,hw⟩|hw)
      · exact ⟨i,by omega,hw⟩
      · exact ⟨k,by omega,hw⟩
    · rintro ⟨i,hi,hw⟩
      by_cases e : i = k
      · subst i
        exact .inr hw
      · exact .inl ⟨i,by omega,hw⟩

/-- Functional correctness of the eight stores. They write the registers
`y` to the array at `l`, read no memory, change no register and reach the
entry of the quotient. -/
theorem run_stores (code : Code c C) (hc : (P.env t).code = C) (safe : s.fault = false)
    (line : s.pc = c.pc) (ptr : s.regs (c.arith.ptr 0) = some l) (room : l+32 ≤ 2^64)
    (words : ∀ i < 8, s.regs (c.arith.num i) = some (y i))
    (mem : ∀ i < 8, Store (P.env t) N (.sp .local) 4 (l+4*i) (y i) (W i)) :
    ∃ z, Lane P t blank M N s z (fun a => ∃ i < 8, W i a) ∧ z.fault = false ∧
      z.pc = c.gate.pc ∧ z.regs = s.regs := by
  obtain ⟨z,run,regs⟩ := puts (M := M) code hc safe line ptr room words mem 8 le_rfl
  exact ⟨z,run.path,run.safe,run.line.trans c.next,regs⟩

/-! ## The state after the entry -/

variable {x d : ℕ}

theorem done_safe (h : Quotient.Gate.Done c.gate s z x d) : z.fault = false := by
  unfold Quotient.Gate.Done at h
  split at h
  · exact h.safe
  · exact h.safe

/-- The entry reaches the remainder shift exactly when `x < 64 * d`. -/
theorem done_line (h : Quotient.Gate.Done c.gate s z x d) :
    z.pc = if x < 64*d then c.ready else c.full := by
  unfold Quotient.Gate.Done at h
  by_cases lt : x < 64*d
  · rw [ite_eq_left lt] at h ⊢
    exact h.line
  · rw [ite_eq_right lt] at h ⊢
    exact h.line

/-- Every register below `c.low` keeps the value it has at the first store. -/
theorem done_frame (h : Quotient.Gate.Done c.gate s z x d) :
    ∀ r < c.low, z.regs r = s.regs r := by
  unfold Quotient.Gate.Done at h
  split at h
  · exact h.frame
  · exact h.frame

theorem done_ready (h : Quotient.Gate.Done c.gate s z x d) (lt : x < 64*d) :
    Quotient.Gate.Ready c.gate s z x d := by
  unfold Quotient.Gate.Done at h
  rwa [ite_eq_left lt] at h

theorem done_full (h : Quotient.Gate.Done c.gate s z x d) (ge : ¬x < 64*d) :
    Quotient.Gate.Full c.gate s z d := by
  unfold Quotient.Gate.Done at h
  rwa [ite_eq_right ge] at h

/-- The entry keeps its registers from a state with the same registers. -/
theorem rebase {b : Thread} (regs : b.regs = s.regs) (h : Quotient.Gate.Done c.gate b z x d) :
    Quotient.Gate.Done c.gate s z x d := by
  unfold Quotient.Gate.Done at h ⊢
  by_cases lt : x < 64*d
  · rw [ite_eq_left lt] at h ⊢
    exact ⟨h.safe,h.line,h.words,h.exts,h.dens,h.count,h.zero,
      fun r hr => (h.frame r hr).trans (congrFun regs r)⟩
  · rw [ite_eq_right lt] at h ⊢
    exact ⟨h.safe,h.line,h.dens,h.zero,fun r hr => (h.frame r hr).trans (congrFun regs r)⟩

/-! ## The bytes that the block writes -/

variable {lanes gx gy gz : ℕ} {args : List ℕ} {heap : List Alloc} {k : KDecoded}
  {f : Depot.Frame} {u : Lanes lanes gx gy gz} {a : Loc}

/-- The bytes that the block writes: the numerator, the quotient and the
denominator of the frame of thread `u`. -/
def written (f : Depot.Frame) (u : Lanes lanes gx gy gz) : Loc → Prop :=
  fun a => region f u numWord 8 a ∨ Quotient.Gate.written f u a

/-- The write set is the first twenty-four words of the frame. -/
theorem written_iff : written f u a ↔ region f u numWord 24 a := by
  constructor
  · rintro (⟨i,hi,h⟩|⟨i,hi,h⟩|⟨i,hi,h⟩)
    · exact ⟨i,by omega,h⟩
    · refine ⟨16+i,by omega,?_⟩
      rwa [show numWord+(16+i) = quoWord+i by unfold quoWord numWord; omega]
    · refine ⟨8+i,by omega,?_⟩
      rwa [show numWord+(8+i) = denWord+i by unfold denWord numWord; omega]
  · rintro ⟨i,hi,h⟩
    by_cases h₁ : i < 8
    · exact .inl ⟨i,h₁,h⟩
    · by_cases h₂ : i < 16
      · refine .inr (.inr ⟨i-8,by omega,?_⟩)
        rwa [show denWord+(i-8) = numWord+i by unfold denWord numWord; omega]
      · refine .inr (.inl ⟨i-16,by omega,?_⟩)
        rwa [show quoWord+(i-16) = numWord+i by unfold quoWord numWord; omega]

/-- The block writes inside the frame of its own thread. -/
theorem written.whole (h : written f u a) : whole f u a :=
  (written_iff.mp h).whole (by decide)

/-- The block writes neither the threshold nor the coin, in any thread. -/
theorem written.apart {v : Lanes lanes gx gy gz} {b n : ℕ} (h : written f u a)
    (far : cutWord ≤ b) : ¬region f v b n a :=
  (written_iff.mp h).apart (.inl far)

/-! ## The memory after the block -/

open Classical in
/-- The memory `M` with the numerator `x`, the denominator `64 * d` and the
zero quotient in the frame of thread `u`. -/
noncomputable def after (f : Depot.Frame) (u : Lanes lanes gx gy gz) (x d : ℕ) (M : Mem) : Mem :=
  fun a =>
    if region f u numWord 8 a then image f numWord 8 (fun _ _ => x) M a
    else if region f u denWord 8 a then image f denWord 8 (fun _ _ => 64*d) M a
    else if region f u quoWord 8 a then image f quoWord 8 (fun _ _ => 0) M a
    else M a

theorem after_num (f : Depot.Frame) (u : Lanes lanes gx gy gz) (x d : ℕ) (M : Mem) :
    Holds f u numWord 8 x (after f u x d M) :=
  (holds f u numWord 8 (fun _ _ => x) M).same fun _ hl => ite_eq_left hl

theorem after_den (f : Depot.Frame) (u : Lanes lanes gx gy gz) (x d : ℕ) (M : Mem) :
    Holds f u denWord 8 (64*d) (after f u x d M) :=
  (holds f u denWord 8 (fun _ _ => 64*d) M).same fun _ hl =>
    (ite_eq_right fun n => n.apart (t := u) (.inl (by decide)) hl).trans (ite_eq_left hl)

theorem after_quo (f : Depot.Frame) (u : Lanes lanes gx gy gz) (x d : ℕ) (M : Mem) :
    Holds f u quoWord 8 0 (after f u x d M) :=
  (holds f u quoWord 8 (fun _ _ => 0) M).same fun _ hl =>
    (ite_eq_right fun n => n.apart (t := u) (.inl (by decide)) hl).trans
      ((ite_eq_right fun n => n.apart (t := u) (.inl (by decide)) hl).trans (ite_eq_left hl))

/-- Outside the write set the memory after the block is the memory before it. -/
theorem after_other (h : ¬written f u a) : after f u x d M a = M a :=
  (ite_eq_right fun n => h (.inl n)).trans
    ((ite_eq_right fun n => h (.inr (.inr n))).trans (ite_eq_right fun n => h (.inr (.inl n))))

/-- The threshold and the coin survive, in every thread. -/
theorem after_keep {v : Lanes lanes gx gy gz} {b n w : ℕ} (h : Holds f v b n w M)
    (far : cutWord ≤ b) : Holds f v b n w (after f u x d M) :=
  h.same fun _ hl => after_other fun e => e.apart far hl

/-- The arrays of another frame survive. -/
theorem after_frame {g : Depot.Frame} {v : Lanes lanes gx gy gz} {b n w : ℕ}
    (h : Holds g v b n w M) (ne : f.name ≠ g.name) : Holds g v b n w (after f u x d M) :=
  h.same fun _ hl => after_other fun e => (written_iff.mp e).frame ne hl

/-! ## The stores and the entry -/

variable {s₀ : Thread}

/-- The address registers at the first store. -/
theorem pointer (hf : f.In k) (start : Arithmetic.Exit c.arith s₀ s f.base x d) (hj : j < 5) :
    s.regs (c.arith.ptr j) = some (f.base + Arithmetic.Site.frame j) :=
  start.ptr (by have := hf.room; omega) hj

/-- Functional correctness of the stores of the numerator and the entry of
the quotient in the local frame `f` of thread `u`, over any final memory.
The block starts at the exit of the product and the square, where the
registers hold the numerator `x` and the denominator `d`. The final memory
`N` holds `x`, `64 * d` and zero in the numerator, the denominator and the
quotient. The block writes exactly these twenty-four words and reads the
numerator and the denominator. It reaches the remainder shift when
`x < 64 * d` and the saturated exit otherwise, and keeps every register
below `c.low`. -/
theorem run (code : Code c C) (hf : f.In k)
    (hc : (((shape lanes gx gy gz args heap).prog k).env u).code = C)
    (start : Arithmetic.Exit c.arith s₀ s f.base x d)
    (hx : x < 2^256) (hd : d < 2^249)
    (numerator : Holds f u numWord 8 x N)
    (denominator : Holds f u denWord 8 (64*d) N)
    (quotient : Holds f u quoWord 8 0 N)
    (hR : ∀ l, region f u numWord 8 l ∨ region f u denWord 8 l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog k) u R M N s z (written f u) ∧
      Quotient.Gate.Done c.gate s z x d := by
  classical
  have room := hf.room
  have ptr₀ : s.regs (c.arith.ptr 0) = some f.base := pointer hf start (by decide)
  have ptr₁ : s.regs (c.arith.ptr 1) = some (f.base+32) := pointer hf start (by decide)
  have ptr₂ : s.regs (c.arith.ptr 2) = some (f.base+64) := pointer hf start (by decide)
  -- The stores.
  obtain ⟨b,p₁,sb,lb,rb⟩ := run_stores (M := M) (N := N)
    (W := fun i => field f u (numWord+i)) code hc start.safe start.line ptr₀ (by omega)
    start.num
    (fun i hi => numerator.store hf (by decide) hi (Nat.mod_eq_of_lt (Fixed.word_lt _ _)))
  have reg : ∀ r, b.regs r = s.regs r := congrFun rb
  -- The memory between the stores and the entry.
  let K : Mem := fun a => if region f u numWord 8 a then N a else M a
  have numK : Holds f u numWord 8 x K := numerator.same fun _ hl => ite_eq_left hl
  obtain ⟨w,hw,third⟩ := start.wide
  obtain ⟨e,he,high⟩ := start.top
  -- The entry.
  obtain ⟨z,p₂,done⟩ := Quotient.Gate.run (M := K) (N := N) (R := R) (x := x) (d := d)
    (h := w) (e := e) code.quotient hf hc sb lb
    ((reg _).trans ptr₀) ((reg _).trans ptr₁) ((reg _).trans ptr₂) hx hd
    (fun i hi ne => by
      rw [reg]
      change s.regs (c.arith.shift.word i) = _
      rw [← c.arith.num_eq hi ne]
      exact start.num i hi)
    ((reg _).trans hw) third
    (fun i hi => by
      rw [reg]
      change s.regs (c.arith.normalize.word i) = _
      rw [← c.arith.den_eq (by omega)]
      exact start.den i (by omega))
    (by
      rw [reg]
      change s.regs (c.arith.normalize.word 7) = _
      rw [← c.arith.den_eq (by decide)]
      exact he)
    high numK denominator quotient hR
  have both := Quotient.Round.link p₁ p₂ (fun _ _ nw => ite_eq_right nw)
    (fun _ _ hw => ite_eq_left hw) (fun _ _ _ => rfl)
  exact ⟨z,Spec.inputs both fun _ h => h.elim False.elim id,rebase rb done⟩

/-- The block from any memory `M` to the memory `after f u x d M`, which
differs from `M` exactly on the write set by `after_other`. -/
theorem run_after (code : Code c C) (hf : f.In k)
    (hc : (((shape lanes gx gy gz args heap).prog k).env u).code = C)
    (start : Arithmetic.Exit c.arith s₀ s f.base x d)
    (hx : x < 2^256) (hd : d < 2^249)
    (hR : ∀ l, region f u numWord 8 l ∨ region f u denWord 8 l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog k) u R M (after f u x d M) s z
        (written f u) ∧
      Quotient.Gate.Done c.gate s z x d :=
  run code hf hc start hx hd (after_num f u x d M) (after_den f u x d M) (after_quo f u x d M)
    hR

/-! ## The product, the square, the stores and the entry -/

theorem square_lt {l h : ℕ} (hl : l < 2^64) (hh : h < 2^64) :
    (l + 2^64 * h) * (l + 2^64 * h) < 2^256 := by
  have b : l + 2^64 * h < 2^128 := by omega
  calc (l + 2^64 * h) * (l + 2^64 * h) < 2^128 * 2^128 := Nat.mul_lt_mul'' b b
    _ = 2^256 := by norm_num

/-- The block from the first instruction of the product. The numerator is
the square of `l + 2^64 * h`, and the denominator is the product of the two
factors, which must lie below `2^249`. The state `b` at the first store
separates the registers that the arithmetic keeps from those that the entry
keeps. -/
theorem run_entry {l h xl xh yl yh : ℕ} (product : Arithmetic.Code c.arith C)
    (code : Code c C) (hf : f.In k)
    (hc : (((shape lanes gx gy gz args heap).prog k).env u).code = C)
    (safe : s.fault = false) (line : s.pc = c.arith.pc)
    (e : Arithmetic.Entry c.arith s f.base l h xl xh yl yh)
    (hd : (xl + 2^64 * xh) * (yl + 2^64 * yh) < 2^249)
    (hR : ∀ l, region f u numWord 8 l ∨ region f u denWord 8 l → R l) :
    ∃ b z, Lane ((shape lanes gx gy gz args heap).prog k) u R M
        (after f u ((l + 2^64 * h) * (l + 2^64 * h)) ((xl + 2^64 * xh) * (yl + 2^64 * yh)) M)
        s z (written f u) ∧
      Arithmetic.Exit c.arith s b f.base ((l + 2^64 * h) * (l + 2^64 * h))
        ((xl + 2^64 * xh) * (yl + 2^64 * yh)) ∧
      Quotient.Gate.Done c.gate b z ((l + 2^64 * h) * (l + 2^64 * h))
        ((xl + 2^64 * xh) * (yl + 2^64 * yh)) := by
  obtain ⟨b,first,exit⟩ := Arithmetic.run (R := R) (M := M)
    (N := after f u ((l + 2^64 * h) * (l + 2^64 * h)) ((xl + 2^64 * xh) * (yl + 2^64 * yh)) M)
    product hc safe line e
  obtain ⟨z,second,done⟩ := run_after (R := R) (M := M) code hf hc exit (square_lt e.hl e.hh)
    hd hR
  exact ⟨b,z,first.before second,exit,done⟩

/-! ## The interface of the quotient loop and of the saturated exit -/

/-- The block keeps every register below the base of the arithmetic, from
the first instruction of the product. -/
theorem below (start : Arithmetic.Exit c.arith s₀ s f.base x d)
    (done : Quotient.Gate.Done c.gate s z x d) :
    ∀ r < c.arith.base+15, z.regs r = s₀.regs r := fun r hr =>
  (done_frame done r (by rw [c.low_eq]; omega)).trans (start.kept r (.inl hr))

/-- The twenty-four coin bytes that the exits pack keep the values they have
at the first store. -/
theorem byte_kept (done : Quotient.Gate.Done c.gate s z x d) (hj : j < 24) :
    z.regs (Quotient.Exit.byte c.gate.shift j) = s.regs (Quotient.Exit.byte c.gate.shift j) :=
  done_frame done _ (by
    rw [c.low_eq]
    change c.arith.base+93-125+j < _
    omega)

/-- The coin bytes also keep the values they have before the product, when
they lie below the registers of the arithmetic. -/
theorem byte_below (start : Arithmetic.Exit c.arith s₀ s f.base x d)
    (done : Quotient.Gate.Done c.gate s z x d) (base : 32 ≤ c.arith.base) (hj : j < 24) :
    z.regs (Quotient.Exit.byte c.gate.shift j) = s₀.regs (Quotient.Exit.byte c.gate.shift j) :=
  below start done _ (by
    change c.arith.base+93-125+j < c.arith.base+15
    omega)

/-- The address registers of the three arrays after the entry. -/
theorem pointers (hf : f.In k) (start : Arithmetic.Exit c.arith s₀ s f.base x d)
    (done : Quotient.Gate.Done c.gate s z x d) :
    z.regs c.gate.num = some f.base ∧ z.regs c.gate.den = some (f.base+32) ∧
      z.regs c.gate.quo = some (f.base+64) := by
  have low := done_frame done
  have lt : ∀ j < 3, c.arith.ptr j < c.low := fun j hj => by
    rw [c.low_eq]
    change c.arith.base+93+j < _
    omega
  exact ⟨(low _ (lt 0 (by decide))).trans (pointer hf start (j := 0) (by decide)),
    (low _ (lt 1 (by decide))).trans (pointer hf start (j := 1) (by decide)),
    (low _ (lt 2 (by decide))).trans (pointer hf start (j := 2) (by decide))⟩

/-- When the quotient does not saturate, the block ends in the entry state
of the first iteration of the quotient loop, with bit index 229, remainder
`x` and denominator `64 * d`. `Quotient.Round.step` continues from it with
the zero quotient. -/
theorem loop_entry (hf : f.In k) (start : Arithmetic.Exit c.arith s₀ s f.base x d)
    (done : Quotient.Gate.Done c.gate s z x d) (lt : x < 64*d) :
    Quotient.Round.Entry c.gate.shift f z 229 x (64*d) := by
  have r := done_ready done lt
  obtain ⟨num,den,quo⟩ := pointers hf start done
  exact ⟨r.safe,r.line,num,den,quo,r.count,r.words,r.exts⟩

/-- The hypotheses of the quotient loop on its operands. -/
theorem loop_bounds (hd : d < 2^249) : 229 < 256 ∧ 64*d < 2^256 ∧ 0 % 2^(229+1) = 0 :=
  ⟨by decide,by omega,Nat.zero_mod _⟩

/-- When the quotient saturates, the block ends at the saturated exit with
the address of the quotient in the register that the exit reads. -/
theorem saturated (hf : f.In k) (start : Arithmetic.Exit c.arith s₀ s f.base x d)
    (done : Quotient.Gate.Done c.gate s z x d) (ge : ¬x < 64*d) :
    z.fault = false ∧ z.pc = Quotient.Exit.saturated c.gate.shift ∧
      z.regs (Quotient.Exit.ptr c.gate.shift) = some (f.base+64) := by
  have r := done_full done ge
  exact ⟨r.safe,r.line,(pointers hf start done).2.2⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Numerator
