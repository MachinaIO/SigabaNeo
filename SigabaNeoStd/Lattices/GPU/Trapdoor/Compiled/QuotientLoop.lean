import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientRoundStep

/-!
# The quotient loop of the scalar sampler

The loop runs the iteration of `Round.step` from bit index `i` down to zero.
Its entry holds the remainder `x` in the word registers, the denominator `d`
in the local frame and in the denominator registers, and the quotient `q`,
which has no bit at or below `i`, in the local frame. It leaves with the
quotient `Fixed.divide d (i+1) x q` in the local frame and the remainder
`left d i x` in the numerator and in the word registers.

The loop writes the numerator and the quotient words of the bits that it
sets. `wrote` is this set, and it lies inside the numerator and the quotient
of the frame. The proof is one induction on the bit index over `Round.step`,
so it covers every site that carries a code certificate.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Loop
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec Scalar.Depot Round

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {lanes gx gy gz : ℕ} {args : List ℕ} {heap : List Alloc} {k : KDecoded}
  {f : Scalar.Depot.Frame} {u : Lanes lanes gx gy gz} {c : Shift.Site} {C : List PInstr}
  {R : Loc → Prop} {M N : Mem} {l : Loc} {i j d x q : ℕ}

/-! ## The arithmetic of the loop -/

/-- The remainder after the iterations of the bits `i` down to zero. -/
def left (d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => rem d x
  | i+1, x => left d i (rem d x)

theorem left_zero (d x : ℕ) : left d 0 x = rem d x := rfl

theorem left_succ (d i x : ℕ) : left d (i+1) x = left d i (rem d x) := rfl

/-- The last iteration returns its accumulated quotient. -/
theorem divide_one (d x q : ℕ) : Fixed.divide d 1 x q = acc d 0 x q :=
  divide_succ d 0 x q

/-! ## The bytes that the loop writes -/

/-- The bytes that the iterations of the bits `i` down to zero write in the
frame of thread `u`: the numerator, and the quotient word of every bit that
an iteration sets. -/
def wrote (f : Scalar.Depot.Frame) (u : Lanes lanes gx gy gz) (d : ℕ) :
    ℕ → ℕ → Loc → Prop
  | 0, x, l => written f u d 0 x l
  | i+1, x, l => written f u d (i+1) x l ∨ wrote f u d i (rem d x) l

/-- Every iteration writes the numerator. -/
theorem wrote.num (h : region f u numWord 8 l) : wrote f u d i x l := by
  induction i generalizing x with
  | zero => exact .inl h
  | succ i _ => exact .inl (.inl h)

/-- The loop writes inside the numerator and the quotient of its own thread. -/
theorem wrote.bound (hi : i < 256) (h : wrote f u d i x l) :
    region f u numWord 8 l ∨ region f u quoWord 8 l := by
  have one : ∀ {i x}, i < 256 → written f u d i x l →
      region f u numWord 8 l ∨ region f u quoWord 8 l := fun hi h =>
    h.imp id fun e => e.2.region (by omega)
  induction i generalizing x with
  | zero => exact one hi h
  | succ i ih => exact h.elim (one hi) (ih (by omega))

/-- The loop writes inside the frame of its own thread. -/
theorem wrote.whole (hi : i < 256) (h : wrote f u d i x l) : whole f u l :=
  (h.bound hi).elim (fun n => n.whole (by decide)) (fun n => n.whole (by decide))

/-- The loop writes neither the denominator, the threshold nor the coin of any thread. -/
theorem wrote.apart {v : Lanes lanes gx gy gz} {b n : ℕ} (hi : i < 256)
    (h : wrote f u d i x l) (far : (numWord+8 ≤ b ∧ b+n ≤ quoWord) ∨ cutWord ≤ b) :
    ¬region f v b n l := by
  unfold numWord quoWord cutWord at far
  rcases h.bound hi with p | p
  · exact p.apart (by unfold numWord; omega)
  · exact p.apart (by unfold quoWord; omega)

/-- An iteration writes every quotient word that it changes. -/
theorem written_word (hq : q % 2^(i+1) = 0)
    (ne : Fixed.word (acc d i x q) j ≠ Fixed.word q j) (e : field f u (quoWord+j) l) :
    written f u d i x l := by
  by_cases h : d ≤ Fixed.shl 8 x
  · by_cases w : j = i/32
    · exact .inr ⟨h,w ▸ e⟩
    · exact (ne (acc_word d x hq w)).elim
  · exact (ne (by rw [acc_keep h])).elim

/-- The loop writes every quotient word that it changes. -/
theorem wrote_word (hq : q % 2^(i+1) = 0)
    (ne : Fixed.word (Fixed.divide d (i+1) x q) j ≠ Fixed.word q j)
    (e : field f u (quoWord+j) l) : wrote f u d i x l := by
  induction i generalizing x q with
  | zero => exact written_word hq (divide_one d x q ▸ ne) e
  | succ i ih =>
    by_cases w : Fixed.word (acc d (i+1) x q) j = Fixed.word q j
    · exact .inr (ih (acc_free d x hq) (by rwa [← divide_succ,w]))
    · exact .inl (written_word hq w e)

/-! ## The memory after the loop -/

/-- An array is the same in two memories that hold the same value. -/
theorem agree {a n v : ℕ} (h : Holds f u a n v M) (g : Holds f u a n v N)
    (hl : region f u a n l) : N l = M l := by
  obtain ⟨j,hj,m,hm,rfl⟩ := hl
  exact (g j hj m hm).trans (h j hj m hm).symm

/-- A later numerator and quotient replace the earlier ones. -/
theorem next_next (f : Scalar.Depot.Frame) (u : Lanes lanes gx gy gz) (x q y p : ℕ) (M : Mem) :
    next f u y p (next f u x q M) = next f u y p M := by
  funext l
  by_cases hn : region f u numWord 8 l
  · exact agree (next_num f u y p M) (next_num f u y p _) hn
  · by_cases hw : region f u quoWord 8 l
    · exact agree (next_quo f u y p M) (next_quo f u y p _) hw
    · exact (next_other hn hw).trans ((next_other hn hw).trans (next_other hn hw).symm)

/-- The memory after the loop differs from the memory before it exactly on
the bytes that the loop writes. -/
theorem frame (hq : q % 2^(i+1) = 0) (quotient : Holds f u quoWord 8 q M)
    (hl : ¬wrote f u d i x l) :
    next f u (left d i x) (Fixed.divide d (i+1) x q) M l = M l :=
  next_frame quotient (fun n => hl (.num n)) fun _ _ ne e => hl (wrote_word hq ne e)

/-- A memory that holds the remainder and the quotient is the memory after
the loop on the bytes that the loop writes. -/
theorem final (hi : i < 256) (numerator : Holds f u numWord 8 (left d i x) N)
    (quotient : Holds f u quoWord 8 (Fixed.divide d (i+1) x q) N)
    (hl : wrote f u d i x l) :
    N l = next f u (left d i x) (Fixed.divide d (i+1) x q) M l :=
  (hl.bound hi).elim (agree (next_num f u _ _ M) numerator)
    (agree (next_quo f u _ _ M) quotient)

/-! ## The loop -/

/-- The registers after the loop, which leaves the remainder `x`. The bit
index has wrapped below zero. -/
structure Out (c : Shift.Site) (s z : Thread) (x : ℕ) : Prop where
  safe : z.fault = false
  line : z.pc = exit c
  count : z.regs c.count = some 4294967295
  words : ∀ j < 8, z.regs (c.word j) = some (Fixed.word x j)
  frame : ∀ r, Kept c r → z.regs r = s.regs r

/-- The loop keeps the three array addresses and the denominator words. -/
theorem Out.num {s z : Thread} {y : ℕ} (h : Out c s z y) : z.regs c.ptr = s.regs c.ptr :=
  h.frame _ (.num c)

theorem Out.den {s z : Thread} {y : ℕ} (h : Out c s z y) :
    z.regs (c.ptr+1) = s.regs (c.ptr+1) :=
  h.frame _ (.den c)

theorem Out.quo {s z : Thread} {y : ℕ} (h : Out c s z y) :
    z.regs (c.ptr+2) = s.regs (c.ptr+2) :=
  h.frame _ (.quo c)

theorem Out.dens {s z : Thread} {y : ℕ} (h : Out c s z y) (hj : j < 8) :
    z.regs (Round.den c j) = s.regs (Round.den c j) :=
  h.frame _ (.word c hj)

/-- Functional correctness of the quotient loop in the local frame `f` of
thread `u`, from bit index `i` with remainder `x`, denominator `d` and
quotient `q`. The initial memory `M` holds the denominator and the quotient.
The loop runs to its exit, where the memory holds the remainder `left d i x`
and the quotient `Fixed.divide d (i+1) x q`. It reads inside any set `R` that
contains the three local arrays, writes exactly `wrote f u d i x` and keeps
every register in `Kept c`. -/
theorem run {s : Thread} (code : Code c C) (hf : f.In k)
    (hc : (((shape lanes gx gy gz args heap).prog k).env u).code = C)
    (hi : i < 256) (hd : d < 2^256) (hq : q % 2^(i+1) = 0)
    (start : Entry c f s i x d)
    (denominator : Holds f u denWord 8 d M)
    (quotient : Holds f u quoWord 8 q M)
    (hR : ∀ l, region f u numWord 8 l ∨ region f u denWord 8 l ∨
      region f u quoWord 8 l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog k) u R M
        (next f u (left d i x) (Fixed.divide d (i+1) x q) M) s z (wrote f u d i x) ∧
      Out c s z (left d i x) := by
  induction i generalizing x q M s with
  | zero =>
    obtain ⟨z,path,done⟩ := step (args := args) (heap := heap) (M := M) code hf hc hi hd hq
      start denominator quotient hR
    rw [divide_one]
    exact ⟨z,path,done.safe,done.leave,done.count,done.words,done.frame⟩
  | succ i ih =>
    obtain ⟨a,first,done⟩ := step (args := args) (heap := heap) (M := M) code hf hc hi hd hq
      start denominator quotient hR
    have again : Entry c f a i (rem d x) d := done.entry start (Nat.succ_pos i) hi
    obtain ⟨z,rest,out⟩ := ih (by omega) (acc_free d x hq) again
      (next_keep denominator (a := denWord) (n := 8) (.inl ⟨by decide,by decide⟩))
      (next_quo f u _ _ M)
    rw [next_next,← divide_succ] at rest
    refine ⟨z,chain first rest (fun _ _ n => step_frame hq quotient n) fun _ _ n => ?_,
      out.safe,out.line,out.count,out.words,fun r hr => (out.frame r hr).trans (done.frame r hr)⟩
    rw [← next_next f u (rem d x) (acc d (i+1) x q),divide_succ]
    exact frame (acc_free d x hq) (next_quo f u _ _ M) n

/-- The loop into any memory `N` that holds the remainder and the quotient. -/
theorem run_arrays {s : Thread} (code : Code c C) (hf : f.In k)
    (hc : (((shape lanes gx gy gz args heap).prog k).env u).code = C)
    (hi : i < 256) (hd : d < 2^256) (hq : q % 2^(i+1) = 0)
    (start : Entry c f s i x d)
    (denominator : Holds f u denWord 8 d M)
    (quotient : Holds f u quoWord 8 q M)
    (numerator : Holds f u numWord 8 (left d i x) N)
    (result : Holds f u quoWord 8 (Fixed.divide d (i+1) x q) N)
    (hR : ∀ l, region f u numWord 8 l ∨ region f u denWord 8 l ∨
      region f u quoWord 8 l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog k) u R M N s z (wrote f u d i x) ∧
      Out c s z (left d i x) := by
  obtain ⟨z,path,out⟩ := run (args := args) (heap := heap) code hf hc hi hd hq start
    denominator quotient hR
  exact ⟨z,path.toSpec rfl rfl (fun _ _ => rfl) fun _ hl => final hi numerator result hl,out⟩

/-- The loop from the zero quotient, as the entry of the division leaves it. -/
theorem run_zero {s : Thread} (code : Code c C) (hf : f.In k)
    (hc : (((shape lanes gx gy gz args heap).prog k).env u).code = C)
    (hi : i < 256) (hd : d < 2^256)
    (start : Entry c f s i x d)
    (denominator : Holds f u denWord 8 d M)
    (quotient : Holds f u quoWord 8 0 M)
    (numerator : Holds f u numWord 8 (left d i x) N)
    (result : Holds f u quoWord 8 (Fixed.divide d (i+1) x 0) N)
    (hR : ∀ l, region f u numWord 8 l ∨ region f u denWord 8 l ∨
      region f u quoWord 8 l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog k) u R M N s z (wrote f u d i x) ∧
      Out c s z (left d i x) :=
  run_arrays code hf hc hi hd (Nat.zero_mod _) start denominator quotient numerator result hR

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Loop
