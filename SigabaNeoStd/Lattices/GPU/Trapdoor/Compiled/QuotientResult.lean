import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientGateSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientLoop
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffCall

/-!
# The quotient of the scalar sampler, from its entry to the cutoff call

The entry of the division leaves in one of two states. When the numerator
`x` is below the shifted denominator `64 * d`, the 230 iterations of the
quotient loop follow and the normal exit loads the quotient from the local
frame. Otherwise the saturated exit stores 64 to the top word of the local
quotient. Both paths pack the three tie coins from their bytes and meet at
the first instruction of the cutoff call.

This file joins the two paths. From either state of `Gate.Done` the thread
reaches the cutoff call with the words of `Fixed.quotient x d` in the word
registers and in the local quotient, the three coins in the coin registers,
and every register below `c.low` that holds no remainder word unchanged.
These registers include the three array addresses, the coin bytes, the
bucket and everything below them.

`written` is the exact set of bytes that the paths write, and `after` is the
memory that they leave. The two differ from the memory before exactly on
`written`, which lies inside the numerator and the quotient of the frame of
the thread. The three compiled copies differ only by their offsets, so one
proof covers every site that carries a code certificate.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Result
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec Scalar.Depot

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 512

variable {lanes gx gy gz : ℕ} {args : List ℕ} {heap : List Alloc} {k : KDecoded}
  {f : Scalar.Depot.Frame} {u : Lanes lanes gx gy gz} {c : Gate.Site} {C : List PInstr}
  {R : Loc → Prop} {M N : Mem} {l : Loc} {s a z : Thread} {x d q r i bucket : ℕ} {X : ℕ → ℕ}

/-! ## The code -/

/-- The code of the quotient loop and of the two exits of the site `c`. The
coin bytes lie below the address of the numerator. -/
structure Code (c : Gate.Site) (C : List PInstr) : Prop where
  round : Round.Code c.shift C
  exit : Exit.Code c.shift C
  deep : 125 ≤ c.shift.ptr

/-! ## The arithmetic of the division -/

/-- Six shifts of a denominator below `2^249` multiply it by 64. -/
theorem shifted (hd : d < 2^249) : (Fixed.shl 8)^[6] d = 64*d := by
  simp only [Function.iterate_succ,Function.iterate_zero,Function.comp,Fixed.shl,id]
  norm_num
  omega

/-- Below the shifted denominator the quotient is the result of the 230 iterations. -/
theorem quotient_lt (hd : d < 2^249) (lt : x < 64*d) :
    Fixed.quotient x d = Fixed.divide (64*d) 230 x 0 := by
  rw [Fixed.quotient,shifted hd,ite_eq_right (Nat.not_le.mpr lt)]

/-- From the shifted denominator on the quotient saturates. -/
theorem quotient_ge (hd : d < 2^249) (ge : ¬x < 64*d) : Fixed.quotient x d = 2^230 := by
  rw [Fixed.quotient,shifted hd,ite_eq_left (Nat.le_of_not_lt ge)]
  norm_num

/-- The local numerator after the division: the remainder of the loop, or
the numerator itself when the quotient saturates. -/
def remainder (x d : ℕ) : ℕ := if x < 64*d then Loop.left (64*d) 229 x else x

theorem remainder_lt (lt : x < 64*d) : remainder x d = Loop.left (64*d) 229 x := ite_eq_left lt

theorem remainder_ge (ge : ¬x < 64*d) : remainder x d = x := ite_eq_right ge

/-! ## The bytes that the division writes after its entry -/

/-- The bytes that the paths from the entry to the cutoff call write in the
frame of thread `u`. The loop writes the numerator and the quotient words of
the bits that it sets. The saturated exit writes the top word of the
quotient. -/
def written (f : Scalar.Depot.Frame) (u : Lanes lanes gx gy gz) (x d : ℕ) : Loc → Prop :=
  fun l => if x < 64*d then Loop.wrote f u (64*d) 229 x l else field f u (quoWord+7) l

theorem written_lt (lt : x < 64*d) : written f u x d = Loop.wrote f u (64*d) 229 x :=
  funext fun _ => ite_eq_left lt

theorem written_ge (ge : ¬x < 64*d) : written f u x d = field f u (quoWord+7) :=
  funext fun _ => ite_eq_right ge

/-- The paths write inside the numerator and the quotient of their own thread. -/
theorem written.bound (h : written f u x d l) :
    region f u numWord 8 l ∨ region f u quoWord 8 l := by
  by_cases lt : x < 64*d
  · rw [written_lt lt] at h
    exact h.bound (by decide)
  · rw [written_ge lt] at h
    exact .inr (h.region (by decide))

/-- The saturated path does not write the numerator. -/
theorem written.quo (ge : ¬x < 64*d) (h : written f u x d l) : region f u quoWord 8 l := by
  rw [written_ge ge] at h
  exact h.region (by decide)

/-- The paths write inside the frame of their own thread. -/
theorem written.whole (h : written f u x d l) : whole f u l :=
  h.bound.elim (fun n => n.whole (by decide)) (fun n => n.whole (by decide))

/-- The paths write neither the denominator, the threshold nor the coin of any thread. -/
theorem written.apart {v : Lanes lanes gx gy gz} {b n : ℕ} (h : written f u x d l)
    (far : (numWord+8 ≤ b ∧ b+n ≤ quoWord) ∨ cutWord ≤ b) : ¬region f v b n l := by
  unfold numWord quoWord cutWord at far
  rcases h.bound with p | p
  · exact p.apart (by unfold numWord; omega)
  · exact p.apart (by unfold quoWord; omega)

/-! ## The memory at the cutoff call -/

/-- The memory `M` with the remainder and the quotient of `x` by `d` in the
frame of thread `u`. -/
noncomputable def after (f : Scalar.Depot.Frame) (u : Lanes lanes gx gy gz) (x d : ℕ)
    (M : Mem) : Mem :=
  Round.next f u (remainder x d) (Fixed.quotient x d) M

/-- The memory at the cutoff call holds the remainder in the numerator. -/
theorem after_num (f : Scalar.Depot.Frame) (u : Lanes lanes gx gy gz) (x d : ℕ) (M : Mem) :
    Holds f u numWord 8 (remainder x d) (after f u x d M) :=
  Round.next_num f u _ _ M

/-- The memory at the cutoff call holds the quotient. -/
theorem after_quo (f : Scalar.Depot.Frame) (u : Lanes lanes gx gy gz) (x d : ℕ) (M : Mem) :
    Holds f u quoWord 8 (Fixed.quotient x d) (after f u x d M) :=
  Round.next_quo f u _ _ M

/-- Outside the numerator and the quotient of thread `u` nothing changes. -/
theorem after_other (hn : ¬region f u numWord 8 l) (hq : ¬region f u quoWord 8 l) :
    after f u x d M l = M l :=
  Round.next_other hn hq

/-- The denominator, the threshold and the coin survive. -/
theorem after_keep {b n v : ℕ} (h : Holds f u b n v M)
    (far : (numWord+8 ≤ b ∧ b+n ≤ quoWord) ∨ cutWord ≤ b) :
    Holds f u b n v (after f u x d M) :=
  Round.next_keep h far

/-- The words of the zero quotient that the saturation changes. -/
theorem saturated_word (hi : i < 8) (ne : Fixed.word (2^230) i ≠ Fixed.word 0 i) : i = 7 := by
  by_contra h
  rw [Exit.word_saturated hi,ite_eq_right h] at ne
  exact ne (by simp [Fixed.word])

/-- The memory at the cutoff call differs from the memory after the entry
exactly on the bytes that the paths write. The memory after the entry holds
the numerator `x` and the zero quotient. -/
theorem after_frame (hd : d < 2^249) (numerator : Holds f u numWord 8 x M)
    (quotient : Holds f u quoWord 8 0 M) (hl : ¬written f u x d l) :
    after f u x d M l = M l := by
  unfold after
  by_cases lt : x < 64*d
  · rw [written_lt lt] at hl
    rw [remainder_lt lt,quotient_lt hd lt]
    exact Loop.frame (i := 229) (Nat.zero_mod _) quotient hl
  · rw [written_ge lt] at hl
    rw [remainder_ge lt,quotient_ge hd lt]
    by_cases hn : region f u numWord 8 l
    · exact Loop.agree numerator (Round.next_num f u x _ M) hn
    · exact Round.next_frame quotient hn fun j hj ne e => hl (saturated_word hj ne ▸ e)

/-- A memory that holds the remainder and the quotient is the memory at the
cutoff call on the bytes that the paths write. The remainder is needed only
when the loop runs. -/
theorem after_final
    (numerator : x < 64*d → Holds f u numWord 8 (Loop.left (64*d) 229 x) N)
    (result : Holds f u quoWord 8 (Fixed.quotient x d) N) (hl : written f u x d l) :
    N l = after f u x d M l := by
  by_cases lt : x < 64*d
  · exact hl.bound.elim
      (Loop.agree (after_num f u x d M) (remainder_lt lt ▸ numerator lt))
      (Loop.agree (after_quo f u x d M) result)
  · exact Loop.agree (after_quo f u x d M) result (hl.quo lt)

/-! ## The state at the cutoff call -/

/-- The registers at the first instruction of the cutoff call, relative to
the state `s` before the entry of the division. The word registers hold the
quotient `q` and the coin registers hold the three coins. Every register
below `c.low` that holds no remainder word keeps its value. -/
structure Out (c : Gate.Site) (s z : Thread) (q : ℕ) (X : ℕ → ℕ) : Prop where
  safe : z.fault = false
  line : z.pc = Exit.stop c.shift
  words : ∀ i < 8, z.regs (Exit.word c.shift i) = some (Fixed.word q i)
  coins : ∀ n < 3, z.regs (Exit.coin c.shift n) = some (X n)
  frame : ∀ r < c.low, (∀ j < 8, r ≠ c.shift.word j) → z.regs r = s.regs r

/-- Every register below the first remainder word keeps its value. -/
theorem Out.low (h : Out c s z q X) (hr : r < c.shift.ptr+7) : z.regs r = s.regs r :=
  h.frame r (by unfold Gate.Site.low; omega) fun j hj => by
    have := Shift.offset_range j hj
    unfold Shift.Site.word
    omega

/-- The three array addresses keep their values. -/
theorem Out.num (h : Out c s z q X) : z.regs c.num = s.regs c.num :=
  h.low (by unfold Gate.Site.num; omega)

theorem Out.den (h : Out c s z q X) : z.regs c.den = s.regs c.den :=
  h.low (by unfold Gate.Site.den; omega)

theorem Out.quo (h : Out c s z q X) : z.regs c.quo = s.regs c.quo :=
  h.low (by unfold Gate.Site.quo; omega)

/-- The coin bytes keep their values. -/
theorem Out.byte {j : ℕ} (h : Out c s z q X) (code : Code c C) (hj : j < 24) :
    z.regs (Exit.byte c.shift j) = s.regs (Exit.byte c.shift j) :=
  h.low (by have := code.deep; unfold Exit.byte; omega)

/-- The final state is the input of the cutoff call that starts at the end
of the exits, reads the word registers and takes its bucket from a register
below the first remainder word. -/
theorem Out.input {g : Cutoff.Call} {b : ℕ} (h : Out c s z q X)
    (first : g.first = Exit.stop c.shift) (src : ∀ i < 8, g.src i = Exit.word c.shift i)
    (key : g.bucket = some b) (below : b < c.shift.ptr+7) (hb : s.regs b = some bucket) :
    g.Input z q bucket := by
  refine ⟨h.safe,h.line.trans first.symm,fun i hi => ?_,?_⟩
  · rw [src i hi]
    exact h.words i hi
  · rw [key]
    exact (h.low below).trans hb

/-! ## From the entry to the cutoff call -/

/-- Functional correctness of the division after its entry, in the local
frame `f` of thread `u`. The state `a` is either state that the entry leaves
from the state `s`. The memory `M` holds the shifted denominator `64 * d`
and the zero quotient. The thread runs the 230 iterations of the loop and
the normal exit when `x < 64 * d`, and the saturated exit otherwise. It
reaches the cutoff call in the memory `after f u x d M` with the words of
`Fixed.quotient x d` in the word registers. It reads inside any set `R`
that contains the three local arrays and writes exactly `written f u x d`. -/
theorem run (code : Code c C) (hf : f.In k)
    (hc : (((shape lanes gx gy gz args heap).prog k).env u).code = C)
    (hd : d < 2^249) (done : Gate.Done c s a x d)
    (num : s.regs c.num = some f.base) (den : s.regs c.den = some (f.base+32))
    (quo : s.regs c.quo = some (f.base+64))
    (bytes : ∀ n < 3, ∀ j < 8,
      s.regs (Exit.byte c.shift (8*n+j)) = some (bits (X n) (8*j) 8))
    (hX : ∀ n < 3, X n < 2^64)
    (denominator : Holds f u denWord 8 (64*d) M)
    (quotient : Holds f u quoWord 8 0 M)
    (hR : ∀ l, region f u numWord 8 l ∨ region f u denWord 8 l ∨
      region f u quoWord 8 l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog k) u R M (after f u x d M) a z
        (written f u x d) ∧
      Out c s z (Fixed.quotient x d) X := by
  have room := hf.room
  have deep := code.deep
  have low : ∀ r, r < c.shift.ptr+75 → r < c.low := fun _ h => h
  unfold Gate.Done at done
  by_cases lt : x < 64*d
  · rw [ite_eq_left lt] at done
    have start : Round.Entry c.shift f a 229 x (64*d) :=
      ⟨done.safe,done.line,(done.frame _ (low _ (by omega))).trans num,
        (done.frame _ (low _ (by omega))).trans den,(done.frame _ (low _ (by omega))).trans quo,
        done.count,done.words,done.exts⟩
    obtain ⟨b,first,out⟩ := Loop.run (args := args) (heap := heap) (M := M) code.round hf hc
      (i := 229) (by decide) (show 64*d < 2^256 by omega) (Nat.zero_mod _) start denominator
      quotient hR
    have same : Round.next f u (Loop.left (64*d) 229 x) (Fixed.divide (64*d) (229+1) x 0) M =
        after f u x d M := by
      rw [after,remainder_lt lt,quotient_lt hd lt]
    have old : ∀ l, ¬Loop.wrote f u (64*d) 229 x l →
        Round.next f u (Loop.left (64*d) 229 x) (Fixed.divide (64*d) (229+1) x 0) M l = M l :=
      fun _ n => Loop.frame (Nat.zero_mod _) quotient n
    rw [same] at first old
    have kept : ∀ j < 24, b.regs (Exit.byte c.shift j) = s.regs (Exit.byte c.shift j) :=
      fun j hj => (out.frame _ (.low (by unfold Exit.byte; omega))).trans
        (done.frame _ (Gate.byte_low c hj))
    obtain ⟨z,last,fin⟩ := Exit.run_normal (R := R) (M := after f u x d M)
      (N := after f u x d M) (l := f.base+64) (q := Fixed.quotient x d) (x := X) code.exit hc
      out.safe out.line (out.quo.trans start.quo) (by omega)
      (fun i hi => (after_quo f u x d M).load hf (by decide) (fun l h => hR l (.inr (.inr h))) hi)
      (fun n hn j hj => (kept _ (by omega)).trans (bytes n hn j hj)) hX
    have all := Round.chain first last (fun l _ n => old l n) (fun _ _ _ => rfl)
    refine ⟨z,Sub.writes all fun l => ?_,fin.safe,fin.line,fin.words,fin.coins,
      fun r hr ne => ?_⟩
    · rw [written_lt lt]
      exact ⟨fun e => e.elim id False.elim,.inl⟩
    · exact (fin.frame r (.inl (by unfold Gate.Site.low at hr; omega))).trans
        ((out.frame r ⟨by unfold Gate.Site.low at hr; unfold Shift.Site.count; omega,ne⟩).trans
          (done.frame r hr))
  · rw [ite_eq_right lt] at done
    have sat := quotient_ge hd lt
    obtain ⟨z,path,fin⟩ := Exit.run_saturated (R := R) (M := M) (N := after f u x d M)
      (W := field f u (quoWord+7)) (l := f.base+64) (x := X) code.exit hc done.safe done.line
      (done.ptr.trans quo) (by omega)
      ((after_quo f u x d M).store hf (by decide) (i := 7) (by decide)
        (by rw [sat,Exit.word_saturated (by decide)]; rfl))
      (fun n hn j hj => (done.byte (by omega)).trans (bytes n hn j hj)) hX
    refine ⟨z,written_ge (f := f) (u := u) lt ▸ path,fin.safe,fin.line,
      fun i hi => sat ▸ fin.words i hi,fin.coins,fun r hr _ => ?_⟩
    exact (fin.frame r (.inl (by unfold Gate.Site.low at hr; omega))).trans (done.frame r hr)

/-- The division after its entry, into any memory `N` that holds the
quotient and, when the loop runs, the remainder. -/
theorem run_arrays (code : Code c C) (hf : f.In k)
    (hc : (((shape lanes gx gy gz args heap).prog k).env u).code = C)
    (hd : d < 2^249) (done : Gate.Done c s a x d)
    (num : s.regs c.num = some f.base) (den : s.regs c.den = some (f.base+32))
    (quo : s.regs c.quo = some (f.base+64))
    (bytes : ∀ n < 3, ∀ j < 8,
      s.regs (Exit.byte c.shift (8*n+j)) = some (bits (X n) (8*j) 8))
    (hX : ∀ n < 3, X n < 2^64)
    (denominator : Holds f u denWord 8 (64*d) M)
    (quotient : Holds f u quoWord 8 0 M)
    (numerator : x < 64*d → Holds f u numWord 8 (Loop.left (64*d) 229 x) N)
    (result : Holds f u quoWord 8 (Fixed.quotient x d) N)
    (hR : ∀ l, region f u numWord 8 l ∨ region f u denWord 8 l ∨
      region f u quoWord 8 l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog k) u R M N a z (written f u x d) ∧
      Out c s z (Fixed.quotient x d) X := by
  obtain ⟨z,path,out⟩ := run (args := args) (heap := heap) code hf hc hd done num den quo bytes
    hX denominator quotient hR
  exact ⟨z,path.toSpec rfl rfl (fun _ _ => rfl) fun _ hl => after_final numerator result hl,
    out⟩

/-! ## The whole division -/

open Classical in
/-- The memory `M` with the shifted denominator `64 * d` and the zero
quotient in the frame of thread `u`, as the entry of the division leaves it. -/
noncomputable def entered (f : Scalar.Depot.Frame) (u : Lanes lanes gx gy gz) (d : ℕ)
    (M : Mem) : Mem := fun l =>
  if region f u denWord 8 l then image f denWord 8 (fun _ _ => 64*d) M l
  else if region f u quoWord 8 l then image f quoWord 8 (fun _ _ => 0) M l
  else M l

theorem entered_den (f : Scalar.Depot.Frame) (u : Lanes lanes gx gy gz) (d : ℕ) (M : Mem) :
    Holds f u denWord 8 (64*d) (entered f u d M) :=
  (holds f u denWord 8 (fun _ _ => 64*d) M).same fun _ hl => ite_eq_left hl

theorem entered_quo (f : Scalar.Depot.Frame) (u : Lanes lanes gx gy gz) (d : ℕ) (M : Mem) :
    Holds f u quoWord 8 0 (entered f u d M) :=
  (holds f u quoWord 8 (fun _ _ => 0) M).same fun _ hl =>
    (ite_eq_right fun n => n.apart (t := u) (.inl (by decide)) hl).trans (ite_eq_left hl)

/-- The entry changes the memory exactly on the bytes that it writes. -/
theorem entered_other (hw : ¬Gate.written f u l) : entered f u d M l = M l :=
  (ite_eq_right fun n => hw (.inr n)).trans (ite_eq_right fun n => hw (.inl n))

/-- The numerator, the threshold and the coin survive the entry. -/
theorem entered_keep {b n v : ℕ} (h : Holds f u b n v M) (far : b+n ≤ denWord ∨ cutWord ≤ b) :
    Holds f u b n v (entered f u d M) :=
  h.same fun _ hl => entered_other fun w => w.apart (v := u) far hl

/-- The memory `M` after the whole division of `x` by `d` in the frame of
thread `u`: the remainder in the numerator, the shifted denominator and the
quotient. -/
noncomputable def final (f : Scalar.Depot.Frame) (u : Lanes lanes gx gy gz) (x d : ℕ)
    (M : Mem) : Mem :=
  after f u x d (entered f u d M)

theorem final_num (f : Scalar.Depot.Frame) (u : Lanes lanes gx gy gz) (x d : ℕ) (M : Mem) :
    Holds f u numWord 8 (remainder x d) (final f u x d M) :=
  after_num f u x d _

theorem final_den (f : Scalar.Depot.Frame) (u : Lanes lanes gx gy gz) (x d : ℕ) (M : Mem) :
    Holds f u denWord 8 (64*d) (final f u x d M) :=
  after_keep (entered_den f u d M) (.inl ⟨by decide,by decide⟩)

theorem final_quo (f : Scalar.Depot.Frame) (u : Lanes lanes gx gy gz) (x d : ℕ) (M : Mem) :
    Holds f u quoWord 8 (Fixed.quotient x d) (final f u x d M) :=
  after_quo f u x d _

/-- The threshold and the coin survive the whole division. -/
theorem final_keep {b n v : ℕ} (h : Holds f u b n v M) (far : cutWord ≤ b) :
    Holds f u b n v (final f u x d M) :=
  after_keep (entered_keep h (.inr far)) (.inr far)

/-- The bytes that the whole division writes in the frame of thread `u`. -/
def touched (f : Scalar.Depot.Frame) (u : Lanes lanes gx gy gz) (x d : ℕ) : Loc → Prop :=
  fun l => Gate.written f u l ∨ written f u x d l

/-- The whole division writes inside the three arrays of its own thread. -/
theorem touched.bound (h : touched f u x d l) :
    region f u numWord 8 l ∨ region f u denWord 8 l ∨ region f u quoWord 8 l :=
  h.elim (fun g => g.elim (fun e => .inr (.inr e)) (fun e => .inr (.inl e)))
    (fun g => g.bound.imp_right .inr)

/-- The whole division writes inside the frame of its own thread. -/
theorem touched.whole (h : touched f u x d l) : whole f u l :=
  h.elim (fun g => g.whole) (fun g => g.whole)

/-- The whole division writes neither the threshold nor the coin of any thread. -/
theorem touched.apart {v : Lanes lanes gx gy gz} {b n : ℕ} (h : touched f u x d l)
    (far : cutWord ≤ b) : ¬region f v b n l :=
  h.elim (fun g => g.apart (.inr far)) (fun g => g.apart (.inr far))

/-- The whole division changes the memory exactly on the bytes that it
writes. The memory before it holds the numerator `x`. -/
theorem final_frame (hd : d < 2^249) (numerator : Holds f u numWord 8 x M)
    (hl : ¬touched f u x d l) : final f u x d M l = M l :=
  (after_frame hd (entered_keep numerator (.inl (by decide))) (entered_quo f u d M)
    fun w => hl (.inr w)).trans (entered_other fun w => hl (.inl w))

variable {v e l₀ : ℕ}

/-- Functional correctness of the whole division in the local frame `f` of
thread `u`, from the first clearing store to the cutoff call. The registers
hold the numerator `x` and the denominator `d`, each with one word as the
low half of a wider value, and the memory `M` holds the numerator. The
thread reaches the cutoff call in the memory `final f u x d M` with the
words of `Fixed.quotient x d` in the word registers and the three coins in
the coin registers. It reads inside any set `R` that contains the three
local arrays and writes exactly `touched f u x d`. -/
theorem divide (gate : Gate.Code c C) (code : Code c C) (hf : f.In k)
    (hc : (((shape lanes gx gy gz args heap).prog k).env u).code = C)
    (safe : s.fault = false) (line : s.pc = c.pc)
    (num : s.regs c.num = some f.base) (den : s.regs c.den = some (f.base+32))
    (quo : s.regs c.quo = some (f.base+64))
    (hx : x < 2^256) (hd : d < 2^249)
    (words : ∀ i < 8, i ≠ 3 → s.regs (c.shift.word i) = some (Fixed.word x i))
    (wide : s.regs (Init.wide c.shift) = some v) (third : v % 2^32 = Fixed.word x 3)
    (dens : ∀ i < 7, s.regs (c.norm.word i) = some (Fixed.word d i))
    (top : s.regs (c.norm.word 7) = some e) (high : e % 2^32 = Fixed.word d 7)
    (bytes : ∀ n < 3, ∀ j < 8,
      s.regs (Exit.byte c.shift (8*n+j)) = some (bits (X n) (8*j) 8))
    (hX : ∀ n < 3, X n < 2^64)
    (numerator : Holds f u numWord 8 x M)
    (hR : ∀ l, region f u numWord 8 l ∨ region f u denWord 8 l ∨
      region f u quoWord 8 l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog k) u R M (final f u x d M) s z
        (touched f u x d) ∧
      Out c s z (Fixed.quotient x d) X := by
  obtain ⟨a,first,done⟩ := Gate.run (args := args) (heap := heap) (R := R)
    (N := entered f u d M) gate hf hc safe line num den quo hx hd words wide third dens top high
    numerator (entered_den f u d M) (entered_quo f u d M)
    (fun l g => hR l (g.imp_right .inl))
  obtain ⟨z,rest,out⟩ := run (args := args) (heap := heap) code hf hc hd done num den quo bytes
    hX (entered_den f u d M) (entered_quo f u d M) hR
  exact ⟨z,Round.chain first rest (fun _ _ n => entered_other n)
    (fun _ _ n => after_frame hd (entered_keep numerator (.inl (by decide)))
      (entered_quo f u d M) n),out⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Result
