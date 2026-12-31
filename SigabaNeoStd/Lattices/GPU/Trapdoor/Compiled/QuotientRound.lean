import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientShift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordOrder
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientSubRun
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientBitNext
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarDepot

/-!
# One iteration of the quotient loop of the scalar sampler

An iteration is four blocks. The first one shifts the remainder left by one
bit and stores it. The second one compares the stored remainder with the
denominator, word by word from the local arrays. When the remainder is not
smaller, the third one subtracts the denominator and stores the difference,
and the fourth one sets the current bit of the local quotient. The last three
instructions decrement the bit index and return to the shift while the index
is positive.

This file composes the four blocks. The comparison reads the remainder that
the shift stores, and the subtraction overwrites it, so the composition
passes through the memory between the shift and the comparison. The three
compiled copies differ only by their offsets, so one proof covers every site
that carries a code certificate.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Round
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 512

/-! ## The four blocks of a site -/

/-- The comparison of the shifted remainder with the denominator. -/
def lex (c : Shift.Site) : Lex.Site := ⟨c.pc+31,c.ptr+239,8,true,c.pc+46,c.ptr,c.ptr+1⟩

/-- The subtraction of the denominator. -/
def sub (c : Shift.Site) : Sub.Site := ⟨c.pc+48,c.ptr,c.word,c.ptr+215,c.ptr+251⟩

/-- The update of the quotient and of the bit index. -/
def bit (c : Shift.Site) : Bit.Site := ⟨c.pc+94,c.copy,c.count,c.ptr+2,c.ptr+281,c.pc⟩

/-- The first instruction after the loop. -/
def exit (c : Shift.Site) : ℕ := (bit c).exit

/-- The register that holds the zero-extended word `j` of the denominator. -/
def den (c : Shift.Site) (j : ℕ) : ℕ := c.ptr+215+j

/-- The code of the four blocks of the site whose shift is `c`. The comparison
leaves for the decrement of the bit index when the remainder is smaller. -/
structure Code (c : Shift.Site) (C : List PInstr) : Prop where
  shift : Shift.Code c C
  divide : Lex.Divide (lex c) C (bit c).join
  sub : Sub.Code (sub c) C
  bit : Bit.Code (bit c) C

/-- The registers that an iteration keeps: every register below the bit index
that holds no remainder word. They include the three array addresses, the
denominator words and every register below the address of the numerator. -/
def Kept (c : Shift.Site) (r : ℕ) : Prop := r < c.count ∧ ∀ j < 8, r ≠ c.word j

variable {c : Shift.Site} {C : List PInstr} {i j r : ℕ}

theorem exit_eq (c : Shift.Site) : exit c = c.pc+109 := rfl

theorem sub_word (c : Shift.Site) (j : ℕ) : (sub c).x j = c.word j := rfl

/-- A certificate of a subtraction depends only on the eight word registers of its site. -/
theorem subCode {a b : Sub.Site} (h : Sub.Code a C) (pc : a.pc = b.pc) (base : a.base = b.base)
    (den : a.den = b.den) (temp : a.temp = b.temp) (x : ∀ i < 8, a.x i = b.x i) :
    Sub.Code b C := by
  have x₀ := x 0 (by decide)
  have next : ∀ k < 7, a.x (k+1) = b.x (k+1) := fun k hk => x (k+1) (by omega)
  refine ⟨fun i hi => ?_,fun i hi j hj => ?_,fun i hi j hj => ?_,fun i hi => ?_,?_,?_,?_,?_,?_,
    ?_,fun k hk => ?_,fun k hk => ?_,fun k hk => ?_,fun k hk => ?_,fun k hk => ?_,
    fun k hk => ?_⟩
  · rw [← x i hi,← temp]
    exact h.low i hi
  · rw [← x i hi,← x j hj]
    exact h.inj i hi j hj
  · rw [← x i hi,← den]
    exact h.apart i hi j hj
  · rw [← x i hi,← base]
    exact h.free i hi
  · rw [← base,← temp]
    exact h.base
  · rw [← den,← temp]
    exact h.den
  · rw [← pc,← temp,← x₀]
    exact h.widen0
  · rw [← pc,← temp,← den]
    exact h.sub0
  · rw [← pc,← temp,← x₀]
    exact h.narrow0
  · rw [← pc,← base,← x₀]
    exact h.store0
  · rw [← pc,← temp,← next k hk]
    exact h.widen k hk
  · rw [← pc,← temp,← den]
    exact h.sub k hk
  · rw [← pc,← temp]
    exact h.sign k hk
  · rw [← pc,← temp]
    exact h.add k hk
  · rw [← pc,← temp,← next k hk]
    exact h.narrow k hk
  · rw [← pc,← base,← next k hk]
    exact h.store k hk

theorem Kept.shift (h : Kept c r) : c.Kept r :=
  ⟨h.2,.inl (by have := h.1; unfold Shift.Site.count Shift.Site.copy at *; omega)⟩

/-- A register below the first remainder word is kept. -/
theorem Kept.low (h : r < c.ptr+7) : Kept c r :=
  ⟨by unfold Shift.Site.count; omega,fun j hj => by
    have := Shift.offset_range j hj
    unfold Shift.Site.word
    omega⟩

/-- The addresses of the numerator, the denominator and the quotient are kept. -/
theorem Kept.num (c : Shift.Site) : Kept c c.ptr := .low (by omega)
theorem Kept.den (c : Shift.Site) : Kept c (c.ptr+1) := .low (by omega)
theorem Kept.quo (c : Shift.Site) : Kept c (c.ptr+2) := .low (by omega)

/-- The denominator words are kept. -/
theorem Kept.word (c : Shift.Site) (hj : j < 8) : Kept c (Round.den c j) :=
  ⟨by unfold Round.den Shift.Site.count; omega,fun k hk => by
    have := Shift.offset_range k hk
    unfold Round.den Shift.Site.word
    omega⟩

/-! ## The arithmetic of an iteration -/

/-- The remainder after an iteration with denominator `d` and remainder `x`. -/
def rem (d x : ℕ) : ℕ :=
  if d ≤ Fixed.shl 8 x then Fixed.sub 8 (Fixed.shl 8 x) d else Fixed.shl 8 x

/-- The quotient after the iteration of bit `i`. -/
def acc (d i x q : ℕ) : ℕ := if d ≤ Fixed.shl 8 x then q ||| 2^i else q

variable {d x q : ℕ}

/-- An iteration is one unfolding of `Fixed.divide`. -/
theorem divide_succ (d i x q : ℕ) :
    Fixed.divide d (i+1) x q = Fixed.divide d i (rem d x) (acc d i x q) := by
  unfold rem acc
  rw [Fixed.divide]
  split <;> rfl

theorem shl_lt (x : ℕ) : Fixed.shl 8 x < 2^256 := Nat.mod_lt _ (by positivity)

theorem rem_sub (h : d ≤ Fixed.shl 8 x) : rem d x = Fixed.shl 8 x - d := by
  have := shl_lt x
  rw [rem,ite_eq_left h]
  change (Fixed.shl 8 x + 2^256 - d) % 2^256 = _
  omega

theorem rem_keep (h : ¬d ≤ Fixed.shl 8 x) : rem d x = Fixed.shl 8 x := ite_eq_right h

theorem acc_set (h : d ≤ Fixed.shl 8 x) (hq : q % 2^(i+1) = 0) : acc d i x q = q+2^i := by
  rw [acc,ite_eq_left h,Bit.add_eq_or hq]

theorem acc_keep (h : ¬d ≤ Fixed.shl 8 x) : acc d i x q = q := ite_eq_right h

/-- The quotient has no bit below the one that the iteration decides. -/
theorem acc_free (d x : ℕ) (hq : q % 2^(i+1) = 0) : acc d i x q % 2^i = 0 := by
  have low : 2^i ∣ q := (pow_dvd_pow 2 (Nat.le_succ i)).trans (Nat.dvd_of_mod_eq_zero hq)
  by_cases h : d ≤ Fixed.shl 8 x
  · rw [acc_set h hq]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add low (dvd_refl _))
  · rw [acc_keep h]
    exact Nat.mod_eq_zero_of_dvd low

/-- The invariant of the quotient at the next bit index. -/
theorem acc_next (d x : ℕ) (pos : 0 < i) (hq : q % 2^(i+1) = 0) :
    acc d i x q % 2^(i-1+1) = 0 := by
  rw [Nat.sub_add_cancel pos]
  exact acc_free d x hq

/-- Only the word of bit `i` of the quotient changes. -/
theorem acc_word (d x : ℕ) (hq : q % 2^(i+1) = 0) (ne : j ≠ i/32) :
    Fixed.word (acc d i x q) j = Fixed.word q j := by
  by_cases h : d ≤ Fixed.shl 8 x
  · rw [acc_set h hq,Bit.word_keep hq ne]
  · rw [acc_keep h]

/-! ## Reading and overwriting what an earlier block wrote -/

variable {T : Type} {P : Machine T} {t : T} {R S W U : Loc → Prop} {M N K K' : Mem}
  {s z a : Thread}

/-- Two blocks over different memories. The first block leaves the bytes `W`
as in `K`. The second block starts from the memory `K'`, which holds the
bytes of `K` where the first block wrote and the initial bytes elsewhere, and
may overwrite what the first block wrote. -/
theorem link (h : Lane P t R M K s a W) (k : Lane P t S K' N a z U)
    (old : ∀ l, S l → ¬W l → K' l = M l) (new : ∀ l, S l → W l → K' l = K l)
    (final : ∀ l, W l → ¬U l → N l = K l) :
    Lane P t (fun l => R l ∨ S l) M N s z (fun l => W l ∨ U l) := by
  classical
  let mid : State T := ⟨fun _ => a,fun l => if W l then K l else M l⟩
  have one : Spec P (· = t) 0 R W ⟨fun _ => s,M⟩ mid :=
    h.toSpec rfl rfl (fun _ _ => rfl) (fun _ hw => ite_eq_left hw)
  have two : Spec P (· = t) 0 S U mid ⟨fun _ => z,N⟩ :=
    k.toSpec rfl rfl (fun l hs => by
      by_cases hw : W l
      · exact (ite_eq_left hw).trans (new l hs hw).symm
      · exact (ite_eq_right hw).trans (old l hs hw).symm) (fun _ _ => rfl)
  exact one.seq two (fun _ _ hn => (ite_eq_right hn).symm)
    (fun l hw hu => (ite_eq_left hw).trans (final l hw hu).symm)

/-- Two blocks with one read set, the second starting from the final memory `K`
of the first. The first block changes `M` only where it writes. -/
theorem chain (h : Lane P t R M K s a W) (k : Lane P t R K N a z U)
    (old : ∀ l, R l → ¬W l → K l = M l) (final : ∀ l, W l → ¬U l → N l = K l) :
    Lane P t R M N s z (fun l => W l ∨ U l) :=
  Spec.inputs (link h k old (fun _ _ _ => rfl) final) fun _ e => e.elim id id

/-! ## The registers of an iteration -/

open Scalar.Depot

variable {lanes gx gy gz : ℕ} {args : List ℕ} {heap : List Alloc} {k : KDecoded}
  {f : Scalar.Depot.Frame} {u : Lanes lanes gx gy gz}

/-- The registers at the first instruction of the remainder shift, with bit
index `i`, remainder `x` and denominator `d`. The address registers hold the
three arrays of the frame `f`. -/
structure Entry (c : Shift.Site) (f : Scalar.Depot.Frame) (s : Thread) (i x d : ℕ) : Prop where
  safe : s.fault = false
  line : s.pc = c.pc
  num : s.regs c.ptr = some f.base
  den : s.regs (c.ptr+1) = some (f.base+32)
  quo : s.regs (c.ptr+2) = some (f.base+64)
  count : s.regs c.count = some i
  words : ∀ j < 8, s.regs (c.word j) = some (Fixed.word x j)
  dens : ∀ j < 8, s.regs (Round.den c j) = some (Fixed.word d j)

/-- The registers after the iteration of bit `i`, which leaves the remainder
`x`. The loop returns to the shift while the index is positive. At index zero
the decrement wraps and the loop is left. -/
structure Done (c : Shift.Site) (s z : Thread) (i x : ℕ) : Prop where
  safe : z.fault = false
  line : z.pc = if 0 < i then c.pc else exit c
  count : z.regs c.count = some ((i+4294967295)%2^32)
  words : ∀ j < 8, z.regs (c.word j) = some (Fixed.word x j)
  frame : ∀ r, Kept c r → z.regs r = s.regs r

/-- While the index is positive the iteration reaches the next entry. -/
theorem Done.entry {y : ℕ} (h : Done c s z i y) (start : Entry c f s i x d) (pos : 0 < i)
    (hi : i < 256) : Entry c f z (i-1) y d :=
  ⟨h.safe,h.line.trans (ite_eq_left pos),(h.frame _ (.num c)).trans start.num,
    (h.frame _ (.den c)).trans start.den,(h.frame _ (.quo c)).trans start.quo,
    h.count.trans (congrArg some (Bit.pred pos hi)),h.words,
    fun j hj => (h.frame _ (.word c hj)).trans (start.dens j hj)⟩

/-- At index zero the iteration leaves the loop. -/
theorem Done.leave {y : ℕ} (h : Done c s z 0 y) : z.pc = exit c := h.line.trans (ite_eq_right (by decide))

/-! ## The iteration over the local frame -/

/-- The bytes that the iteration of bit `i` writes in the frame of thread `u`:
the numerator, and the quotient word of bit `i` exactly when the bit is set. -/
def written (f : Scalar.Depot.Frame) (u : Lanes lanes gx gy gz) (d i x : ℕ) : Loc → Prop :=
  fun l => region f u numWord 8 l ∨ (d ≤ Fixed.shl 8 x ∧ field f u (quoWord+i/32) l)

/-- The iteration writes inside the frame of its own thread. -/
theorem written.whole {l : Loc} (hi : i < 256) (hl : written f u d i x l) : whole f u l :=
  hl.elim (fun n => n.whole (by decide))
    (fun n => n.2.whole (by unfold quoWord Scalar.Depot.words; omega))

/-- The iteration writes neither the denominator, the threshold nor the coin. -/
theorem written.apart {l : Loc} {v : Lanes lanes gx gy gz} {b n : ℕ} (hi : i < 256)
    (hl : written f u d i x l) (far : (numWord+8 ≤ b ∧ b+n ≤ quoWord) ∨ cutWord ≤ b) :
    ¬region f v b n l := by
  unfold numWord quoWord cutWord at far
  rcases hl with p | ⟨-,p⟩
  · exact p.apart (by unfold numWord; omega)
  · exact (p.region (a := quoWord) (k := 8) (by omega)).apart (by unfold quoWord; omega)

/-- Functional correctness of one iteration of the quotient loop in the local
frame `f` of thread `u`, for bit index `i`, remainder `x`, denominator `d` and
quotient `q`. The initial memory `M` holds the denominator and the quotient
word of bit `i`. The final memory `N` holds the new remainder in the
numerator and, when the bit is set, the new quotient word. Every other byte
of both memories is arbitrary. The block writes exactly `written f u d i x`
and keeps every register in `Kept c`. -/
theorem run {s : Thread} (code : Code c C) (hf : f.In k)
    (hc : (((shape lanes gx gy gz args heap).prog k).env u).code = C)
    (hi : i < 256) (hd : d < 2^256) (hq : q % 2^(i+1) = 0)
    (start : Entry c f s i x d)
    (denominator : Holds f u denWord 8 d M)
    (quotient : Word f u (quoWord+i/32) (Fixed.word q (i/32)) M)
    (numerator : Holds f u numWord 8 (rem d x) N)
    (updated : d ≤ Fixed.shl 8 x →
      Word f u (quoWord+i/32) (Fixed.word (acc d i x q) (i/32)) N)
    (hR : ∀ l, region f u numWord 8 l ∨ region f u denWord 8 l ∨
      field f u (quoWord+i/32) l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog k) u R M N s z (written f u d i x) ∧
      Done c s z i (rem d x) := by
  classical
  have room := hf.room
  have slot : i/32 < 8 := by omega
  -- The memory between the shift and the comparison.
  let K : Mem := fun l =>
    if region f u numWord 8 l then image f numWord 8 (fun _ _ => Fixed.shl 8 x) M l else M l
  have numK : Holds f u numWord 8 (Fixed.shl 8 x) K :=
    (holds f u numWord 8 (fun _ _ => Fixed.shl 8 x) M).same fun _ hl => ite_eq_left hl
  have denK : Holds f u denWord 8 d K := denominator.same fun _ hl =>
    ite_eq_right fun n => n.apart (t := u) (.inl (by decide)) hl
  have quoK : Word f u (quoWord+i/32) (Fixed.word q (i/32)) K := quotient.same fun _ hl =>
    ite_eq_right fun n => n.apart (t := u) (b := quoWord) (k' := 8) (.inl (by decide))
      (hl.region slot)
  -- The shift.
  obtain ⟨a,p₁,sa,la,wa,ca,fa⟩ := Shift.run (R := blank) (M := M) (N := K)
    (W := fun j => field f u (numWord+j)) code.shift hc start.safe start.line start.num
    (by omega) start.count start.words
    (fun j hj => numK.store hf (by decide) hj (Nat.mod_eq_of_lt (Fixed.word_lt _ _)))
  have keepA : ∀ r, Kept c r → a.regs r = s.regs r := fun r hr => fa r hr.shift
  have wordLt : ∀ j < 8, c.word j < c.ptr+223 := fun j hj => (Shift.word_range hj).2
  have denLt : ∀ j < 8, c.ptr+215+j < c.ptr+239 := fun j hj => by omega
  -- The comparison.
  obtain ⟨b,pre,fb⟩ := code.divide.run (R := R) (M := K) (N := N) (s := a) hc
    (ratio (lex c) rfl hf numK denK fun l hl => hR l (hl.elim .inl fun e => .inr (.inl e)))
    (shl_lt x) hd sa la ((keepA _ (.num c)).trans start.num)
    ((keepA _ (.den c)).trans start.den)
  have keepB : ∀ r, r < c.ptr+239 → b.regs r = a.regs r := fun r hr => fb r hr
  have copyEq : c.copy = c.ptr+224 := rfl
  have copyB : b.regs c.copy = some i := (keepB c.copy (by rw [copyEq]; omega)).trans ca
  have init : ∀ l, R l → ¬region f u numWord 8 l → K l = M l := fun _ _ n => ite_eq_right n
  by_cases h : d ≤ Fixed.shl 8 x
  · -- The subtraction.
    have numN : Holds f u numWord 8 (Fixed.shl 8 x - d) N := rem_sub h ▸ numerator
    have begin : Sub.Start (sub c) b (Fixed.shl 8 x) d f.base :=
      ⟨pre.safe,pre.line.trans (ite_eq_right (Nat.not_lt.mpr h)),
        fun j hj => (keepB (c.word j) (by have := wordLt j hj; omega)).trans (wa j hj),
        fun j hj => (keepB _ (denLt j hj)).trans
          ((keepA _ (.word c hj)).trans (start.dens j hj)),
        (keepB c.ptr (by omega)).trans ((keepA _ (.num c)).trans start.num),by omega⟩
    obtain ⟨g,p₃,sg,lg,wg,fg⟩ := Sub.run (R := R) (M := K) (N := N)
      (W := fun j => field f u (numWord+j)) code.sub hc h begin
      (fun j hj => numN.store hf (by decide) hj (Nat.mod_eq_of_lt (Fixed.word_lt _ _)))
    have keepG : ∀ r, r < c.ptr+251 → (∀ j < 8, r ≠ c.word j) → g.regs r = b.regs r :=
      fun r hr ne => fg r (.inl hr) ne
    have offWord : ∀ r, c.ptr+223 ≤ r → ∀ j < 8, r ≠ c.word j := fun r hr j hj => by
      have := wordLt j hj
      omega
    -- The update of the quotient.
    have load := get (args := args) (heap := heap) (R := field f u (quoWord+i/32)) hf
      (a := quoWord+i/32)
      (by unfold quoWord Scalar.Depot.words; omega) (fun _ e => e) (Fixed.word_lt _ _) quoK
    have store := put (args := args) (heap := heap) (w := Fixed.word (q+2^i) (i/32)) hf
      (a := quoWord+i/32) (N := N)
      (t := u) (by unfold quoWord Scalar.Depot.words; omega)
      (by
        rw [Nat.mod_eq_of_lt (Fixed.word_lt _ _),← acc_set h hq]
        exact updated h)
    have address : f.base+4*(quoWord+i/32) = f.base+64+4*(i/32) := by
      unfold quoWord
      omega
    rw [address] at load store
    have copyG : g.regs c.copy = some i :=
      (keepG c.copy (by rw [copyEq]; omega) (offWord _ (by rw [copyEq]; omega))).trans copyB
    obtain ⟨e,p₄,se,le,fe⟩ := Bit.set (c := bit c) code.bit hc hi hq (by omega) load store sg lg
      copyG
      ((keepG _ (by omega) (Kept.quo c).2).trans ((keepB _ (by omega)).trans
        ((keepA _ (.quo c)).trans start.quo)))
    have keepE : ∀ r, r < c.ptr+281 → e.regs r = g.regs r := fun r hr => fe r (.inl hr)
    -- The decrement of the bit index.
    obtain ⟨z,p₅,nz,fz⟩ := Bit.next (R := blank) (M := K) (N := N) code.bit hc hi se le
      ((keepE c.copy (by rw [copyEq]; omega)).trans copyG)
    have keepZ : ∀ r, r < c.ptr+223 → z.regs r = e.regs r := fun r hr =>
      fz r (show r ≠ c.ptr+223 by omega) (show r ≠ c.ptr+281+11 by omega)
    have tail := (pre.path.before p₃).follow
      (p₄.follow p₅.path (fun _ e => e.elim) (fun _ _ e => e.elim))
      (fun l e => hR l (.inr (.inr e)))
      (fun l n e => region.apart (t := u) (b := quoWord) (k' := 8)
        (show region f u numWord 8 l from n) (.inl (by decide)) (e.region slot))
    have all := link p₁ tail init (fun _ _ _ => rfl) (fun _ n e => (e (.inl n)).elim)
    refine ⟨z,Sub.writes (Spec.inputs all fun _ e => e.elim False.elim id) fun l => ?_,
      p₅.safe,p₅.line,nz,fun j hj => ?_,fun r hr => ?_⟩
    · constructor
      · rintro (n|n|n|n)
        · exact .inl n
        · exact .inl n
        · exact .inr ⟨h,n⟩
        · exact n.elim
      · rintro (n|⟨-,n⟩)
        · exact .inl n
        · exact .inr (.inr (.inl n))
    · have lt := wordLt j hj
      rw [rem_sub h,keepZ _ lt,keepE _ (by omega)]
      exact wg j hj
    · have lt : r < c.ptr+223 := hr.1
      rw [keepZ _ lt,keepE _ (by omega),keepG _ (by omega) hr.2,keepB _ (by omega)]
      exact keepA r hr
  · -- The decrement of the bit index, with the remainder kept.
    have numN : Holds f u numWord 8 (Fixed.shl 8 x) N := rem_keep h ▸ numerator
    obtain ⟨z,p₅,nz,fz⟩ := Bit.next (c := bit c) (R := R) (M := K) (N := N) code.bit hc hi
      pre.safe (pre.line.trans (ite_eq_left (Nat.lt_of_not_le h))) copyB
    have keepZ : ∀ r, r < c.ptr+223 → z.regs r = b.regs r := fun r hr =>
      fz r (show r ≠ c.ptr+223 by omega) (show r ≠ c.ptr+281+11 by omega)
    have all := link p₁ (pre.path.before p₅.path) init (fun _ _ _ => rfl) (by
      rintro l ⟨j,hj,m,hm,rfl⟩ -
      exact (numN j hj m hm).trans (numK j hj m hm).symm)
    refine ⟨z,Sub.writes (Spec.inputs all fun _ e => e.elim False.elim id) fun l => ?_,
      p₅.safe,p₅.line,nz,fun j hj => ?_,fun r hr => ?_⟩
    · constructor
      · rintro (n|n)
        · exact .inl n
        · exact n.elim
      · rintro (n|⟨n,-⟩)
        · exact .inl n
        · exact (h n).elim
    · have lt := wordLt j hj
      rw [rem_keep h,keepZ _ lt,keepB _ (by omega)]
      exact wa j hj
    · have lt : r < c.ptr+223 := hr.1
      rw [keepZ _ lt,keepB _ (by omega)]
      exact keepA r hr

/-- The iteration over memories that hold the whole quotient. -/
theorem run_arrays {s : Thread} (code : Code c C) (hf : f.In k)
    (hc : (((shape lanes gx gy gz args heap).prog k).env u).code = C)
    (hi : i < 256) (hd : d < 2^256) (hq : q % 2^(i+1) = 0)
    (start : Entry c f s i x d)
    (denominator : Holds f u denWord 8 d M)
    (quotient : Holds f u quoWord 8 q M)
    (numerator : Holds f u numWord 8 (rem d x) N)
    (updated : Holds f u quoWord 8 (acc d i x q) N)
    (hR : ∀ l, region f u numWord 8 l ∨ region f u denWord 8 l ∨
      region f u quoWord 8 l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog k) u R M N s z (written f u d i x) ∧
      Done c s z i (rem d x) :=
  run code hf hc hi hd hq start denominator (quotient (i/32) (by omega)) numerator
    (fun _ => updated (i/32) (by omega))
    (fun l hl => hR l (hl.imp_right fun e => e.imp_right fun w => w.region (by omega)))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Round
