import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientInit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientExit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarDepot

/-!
# The entry of the quotient of the scalar sampler

The division of the scalar sampler starts with four blocks. The first one
clears the local quotient. The second one shifts the denominator left by six
bits and stores it. The third one compares the numerator with the shifted
denominator, word by word from the local arrays. When the numerator is
smaller, the fourth one widens the denominator words and sets the loop
counter, and the remainder shift follows. Otherwise the quotient saturates
and the saturated exit follows.

This file composes the four blocks. The comparison reads the denominator
that the second block stores, so the composition passes through the memory
between the stores and the comparison. The three compiled copies differ only
by their offsets, so one proof covers every site that carries a code
certificate.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Gate
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- The blocks of one compiled copy: the remainder shift, whose site also
places the two initialisations and the exit, the normalisation and the
comparison. -/
structure Site where
  shift : Shift.Site
  norm : Normalize.Site
  lex : Lex.Site

namespace Site

/-- The first instruction of the entry, which is the first clearing store. -/
def pc (c : Site) : ℕ := Init.clear c.shift

/-- The first instruction of the remainder shift. -/
def ready (c : Site) : ℕ := c.shift.pc

/-- The first instruction of the saturated exit. -/
def full (c : Site) : ℕ := Exit.saturated c.shift

/-- The registers that address the local numerator, denominator and quotient. -/
def num (c : Site) : ℕ := c.shift.ptr
def den (c : Site) : ℕ := c.shift.ptr+1
def quo (c : Site) : ℕ := c.shift.ptr+2

/-- The registers below this one keep their values. -/
def low (c : Site) : ℕ := c.shift.ptr+75

end Site

/-- The code of the four blocks and the agreement of their sites. Each block
ends where the next one starts, and the comparison leaves for the entry block
or for the saturated exit. -/
structure Code (c : Site) (C : List PInstr) : Prop where
  init : Init.Code c.shift C
  norm : Normalize.Code c.norm C
  gate : Lex.Gate c.lex C
  ptr : c.norm.ptr = c.shift.ptr
  first : Init.cleared c.shift = c.norm.pc
  second : c.norm.stop = c.lex.pc
  third : c.lex.stop+11 = Init.enter c.shift
  last : c.lex.equal = c.full
  size : c.lex.size = 8
  base : c.lex.base = c.shift.ptr+204
  left : c.lex.left = c.num
  right : c.lex.right = c.den

/-- The registers at the first instruction of the remainder shift. The word
registers hold the numerator `x`. The denominator registers and their
extensions hold `64 * d`. -/
structure Ready (c : Site) (s z : Thread) (x d : ℕ) : Prop where
  safe : z.fault = false
  line : z.pc = c.ready
  words : ∀ i < 8, z.regs (c.shift.word i) = some (Fixed.word x i)
  exts : ∀ i < 8, z.regs (Init.ext c.shift i) = some (Fixed.word (64*d) i)
  dens : ∀ i < 8, z.regs (Init.den c.shift i) = some (Fixed.word (64*d) i)
  count : z.regs c.shift.count = some 229
  zero : z.regs (Init.zero c.shift) = some 0
  frame : ∀ r < c.low, z.regs r = s.regs r

/-- The registers at the first instruction of the saturated exit. -/
structure Full (c : Site) (s z : Thread) (d : ℕ) : Prop where
  safe : z.fault = false
  line : z.pc = c.full
  dens : ∀ i < 8, z.regs (Init.den c.shift i) = some (Fixed.word (64*d) i)
  zero : z.regs (Init.zero c.shift) = some 0
  frame : ∀ r < c.low, z.regs r = s.regs r

/-- The state after the entry. The quotient does not saturate exactly when
`x < 64 * d`. -/
def Done (c : Site) (s z : Thread) (x d : ℕ) : Prop :=
  if x < 64*d then Ready c s z x d else Full c s z d

variable {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop} {M N K : Mem}
  {s z a : Thread} {c : Site} {C : List PInstr} {i : ℕ}

/-! ## Reading what an earlier block wrote -/

/-- A block that only writes, followed by a block that only reads. The second
block starts from the memory `K`, which holds the final bytes where the first
block wrote and the initial bytes elsewhere. -/
theorem relay (h : Lane P t blank M N s a W) (k : Lane P t R K N a z blank)
    (old : ∀ l, R l → ¬W l → K l = M l) (new : ∀ l, R l → W l → K l = N l) :
    Lane P t R M N s z W := by
  classical
  let mid : State T := ⟨fun _ => a,fun l => if W l then N l else M l⟩
  have one : Spec P (· = t) 0 blank W ⟨fun _ => s,M⟩ mid :=
    h.toSpec rfl rfl (fun _ _ => rfl) (fun _ hw => ite_eq_left hw)
  have two : Spec P (· = t) 0 R blank mid ⟨fun _ => z,N⟩ :=
    k.toSpec rfl rfl (fun l hr => by
      by_cases hw : W l
      · exact (ite_eq_left hw).trans (new l hr hw).symm
      · exact (ite_eq_right hw).trans (old l hr hw).symm) (fun _ _ => rfl)
  have both := (one.seq two (fun _ _ hn => (ite_eq_right hn).symm)
    (fun _ hw _ => ite_eq_left hw)).inputs (S := R) (fun _ hr => hr.elim False.elim id)
  have e : (fun l => W l ∨ blank l) = W :=
    funext fun l => propext ⟨fun h => h.elim id False.elim,.inl⟩
  rw [e] at both
  exact both

/-! ## Registers -/

theorem Code.slot (code : Code c C) : c.norm.slot = c.den := by
  rw [Normalize.Site.slot_eq,code.ptr]
  rfl

/-- The denominator registers lie below the address of the numerator. -/
theorem Code.below (code : Code c C) (hi : i < 8) : c.norm.word i < c.shift.ptr := by
  have := Normalize.offset_le i hi
  have := c.norm.le
  have := code.ptr
  unfold Normalize.Site.word Normalize.Site.base
  omega

/-- The normalisation keeps every register below `c.low` and the cleared one. -/
theorem Code.kept (code : Code c C) {r : ℕ} (hr : r ≤ c.low) : c.norm.Kept r := by
  have := c.norm.le
  have := code.ptr
  unfold Site.low at hr
  unfold Normalize.Site.Kept Normalize.Site.cut Normalize.Site.base
  omega

/-- Seven numerator words lie below `c.low`. -/
theorem word_low (c : Site) (hi : i < 8) (ne : i ≠ 3) : c.shift.word i < c.low := by
  unfold Site.low Shift.Site.word
  interval_cases i <;> simp [Shift.Site.offset] at ne ⊢

/-! ## The first three blocks -/

variable {x d h e l₀ l₁ l₂ : ℕ} {Q D : ℕ → Loc → Prop}

/-- The registers after the comparison. -/
structure Compared (c : Site) (s z : Thread) (d : ℕ) : Prop where
  dens : ∀ i < 8, z.regs (Init.den c.shift i) = some (Fixed.word (64*d) i)
  zero : z.regs (Init.zero c.shift) = some 0
  frame : ∀ r < c.low, z.regs r = s.regs r

/-- The clearing block, the normalisation and the comparison. The comparison
reads the arrays from the memory `K` between the stores and itself. -/
theorem compare (code : Code c C) (hc : (P.env t).code = C) (safe : s.fault = false)
    (line : s.pc = c.pc)
    (num : s.regs c.num = some l₀) (den : s.regs c.den = some l₁)
    (quo : s.regs c.quo = some l₂) (room₁ : l₁+32 ≤ 2^64) (room₂ : l₂+32 ≤ 2^64)
    (hx : x < 2^256) (hd : d < 2^249)
    (dens : ∀ i < 7, s.regs (c.norm.word i) = some (Fixed.word d i))
    (top : s.regs (c.norm.word 7) = some e) (high : e % 2^32 = Fixed.word d 7)
    (zeros : ∀ i < 8, Store (P.env t) N (.sp .local) 4 (l₂+4*i) (Fixed.word 0 i) (Q i))
    (shifted : ∀ i < 8, Store (P.env t) N (.sp .local) 4 (l₁+4*i) (Fixed.word (64*d) i) (D i))
    (arrays : Lex.Arrays c.lex (P.env t) R K x (64*d) l₀ l₁) :
    ∃ b g, Lane P t blank M N s b (fun l => (∃ i < 8, Q i l) ∨ ∃ i < 8, D i l) ∧
      Lane P t R K N b g blank ∧ g.fault = false ∧
      g.pc = (if x < 64*d then Init.enter c.shift else c.full) ∧ Compared c s g d := by
  obtain ⟨a,p₁,sa,la,za,fa⟩ := Init.run_clear (R := blank) (M := M) (N := N) code.init hc safe
    line quo room₂ zeros
  have lowS : ∀ r, r < c.low → a.regs r = s.regs r := fun r hr =>
    fa r (by unfold Site.low at hr; unfold Init.zero; omega)
  have wordS : ∀ i < 8, a.regs (c.norm.word i) = s.regs (c.norm.word i) := fun i hi =>
    lowS _ (by have := code.below hi; unfold Site.low; omega)
  obtain ⟨b,p₂,sb,lb,outs,fb⟩ := Normalize.run (R := blank) (M := M) (N := N) code.norm hc sa
    (la.trans code.first)
    (by rw [code.slot]; exact (lowS _ (by unfold Site.den Site.low; omega)).trans den)
    room₁ (fun i hi => (wordS i (by omega)).trans (dens i hi))
    ((wordS 7 (by decide)).trans top) high shifted
  have lowB : ∀ r, r < c.low → b.regs r = s.regs r := fun r hr =>
    (fb r (code.kept hr.le)).trans (lowS r hr)
  obtain ⟨g,pre,fg⟩ := code.gate.run (R := R) (M := K) (N := N) (s := b) hc arrays
    (by rw [code.size]; exact hx)
    (by rw [code.size]; exact show 64*d < 2^256 by omega)
    sb (lb.trans code.second)
    (by rw [code.left]; exact (lowB _ (by unfold Site.num Site.low; omega)).trans num)
    (by rw [code.right]; exact (lowB _ (by unfold Site.den Site.low; omega)).trans den)
  have lowG : ∀ r, r < c.shift.ptr+204 → g.regs r = b.regs r := fun r hr =>
    fg r (by rw [code.base]; exact hr)
  refine ⟨b,g,p₁.append p₂ (fun _ _ hb => hb),pre.path,pre.safe,?_,fun i hi => ?_,?_,
    fun r hr => ?_⟩
  · rw [pre.line,code.third,code.last]
  · have dl := Init.den_lt (c := c.shift) hi
    rw [lowG _ (by omega),Init.den_eq c.norm code.ptr hi]
    exact outs i hi
  · exact ((lowG _ (by unfold Init.zero; omega)).trans
      (fb _ (code.kept (r := Init.zero c.shift) (Nat.le_refl _)))).trans za
  · rw [lowG _ (by unfold Site.low at hr; omega)]
    exact lowB r hr

/-! ## The entry -/

/-- Functional correctness of the entry of the quotient, over any memory
model. The registers hold the numerator `x` and the denominator `d`, each
with one word as the low half of a wider value. The block stores the zero
quotient and the denominator `64 * d`, reads both operands of the comparison
from the memory `K` and reaches the remainder shift when `x < 64 * d` and the
saturated exit otherwise. -/
theorem run_stores (code : Code c C) (hc : (P.env t).code = C) (safe : s.fault = false)
    (line : s.pc = c.pc)
    (num : s.regs c.num = some l₀) (den : s.regs c.den = some l₁)
    (quo : s.regs c.quo = some l₂) (room₁ : l₁+32 ≤ 2^64) (room₂ : l₂+32 ≤ 2^64)
    (hx : x < 2^256) (hd : d < 2^249)
    (words : ∀ i < 8, i ≠ 3 → s.regs (c.shift.word i) = some (Fixed.word x i))
    (wide : s.regs (Init.wide c.shift) = some h) (third : h % 2^32 = Fixed.word x 3)
    (dens : ∀ i < 7, s.regs (c.norm.word i) = some (Fixed.word d i))
    (top : s.regs (c.norm.word 7) = some e) (high : e % 2^32 = Fixed.word d 7)
    (zeros : ∀ i < 8, Store (P.env t) N (.sp .local) 4 (l₂+4*i) (Fixed.word 0 i) (Q i))
    (shifted : ∀ i < 8, Store (P.env t) N (.sp .local) 4 (l₁+4*i) (Fixed.word (64*d) i) (D i))
    (arrays : Lex.Arrays c.lex (P.env t) R K x (64*d) l₀ l₁)
    (old : ∀ l, R l → ¬((∃ i < 8, Q i l) ∨ ∃ i < 8, D i l) → K l = M l)
    (new : ∀ l, R l → ((∃ i < 8, Q i l) ∨ ∃ i < 8, D i l) → K l = N l) :
    ∃ z, Lane P t R M N s z (fun l => (∃ i < 8, Q i l) ∨ ∃ i < 8, D i l) ∧
      Done c s z x d := by
  obtain ⟨b,g,stores,reads,sg,lg,cmp⟩ := compare (M := M) code hc safe line num den quo room₁
    room₂ hx hd dens top high zeros shifted arrays
  unfold Done
  split
  · rename_i lt
    rw [ite_eq_left lt] at lg
    have lowG : ∀ r, r < c.low → g.regs r = s.regs r := cmp.frame
    obtain ⟨z,path,sz,lz,ws,es,cnt,fz⟩ := Init.run_words (R := R) (M := K) (N := N) (x := x)
      (d := 64*d) code.init hc sg lg
      ((lowG _ (by unfold Init.wide Site.low; omega)).trans wide) third
      (fun i hi ne => (lowG _ (word_low c hi ne)).trans (words i hi ne)) cmp.dens
    have keep : ∀ r, r < c.shift.ptr+204 → z.regs r = g.regs r := fun r hr =>
      fz r (.inl (by omega))
    refine ⟨z,relay stores (reads.before path) old new,sz,lz,ws,es,fun i hi => ?_,cnt,?_,
      fun r hr => ?_⟩
    · have dl := Init.den_lt (c := c.shift) hi
      exact (keep _ (by omega)).trans (cmp.dens i hi)
    · exact (keep _ (by unfold Init.zero; omega)).trans cmp.zero
    · exact (keep _ (by unfold Site.low at hr; omega)).trans (cmp.frame r hr)
  · rename_i ge
    rw [ite_eq_right ge] at lg
    exact ⟨g,relay stores reads old new,sg,lg,cmp.dens,cmp.zero,cmp.frame⟩

/-! ## The entry over the local frame -/

open Scalar.Depot

variable {lanes gx gy gz : ℕ} {args : List ℕ} {heap : List Alloc} {k : KDecoded}
  {f : Scalar.Depot.Frame} {u : Lanes lanes gx gy gz}

/-- The bytes that the entry writes: the quotient and the denominator of the
frame of thread `u`. -/
def written (f : Scalar.Depot.Frame) (u : Lanes lanes gx gy gz) : Loc → Prop :=
  fun l => region f u quoWord 8 l ∨ region f u denWord 8 l

/-- The entry writes inside the frame of its own thread. -/
theorem written.whole {l : Loc} (hl : written f u l) : whole f u l :=
  hl.elim (fun q => q.whole (by decide)) (fun q => q.whole (by decide))

/-- The entry does not write the numerator, the threshold or the coin. -/
theorem written.apart {l : Loc} {v : Lanes lanes gx gy gz} {a n : ℕ} (hl : written f u l)
    (far : a+n ≤ denWord ∨ cutWord ≤ a) : ¬region f v a n l := by
  unfold denWord cutWord at far
  rcases hl with q | q
  · exact q.apart (by unfold quoWord; omega)
  · exact q.apart (by unfold denWord; omega)

/-- Functional correctness of the entry of the quotient in the local frame
`f` of thread `u`. The address registers hold the three arrays of the frame.
The initial memory `M` holds the numerator `x`. The final memory `N` holds
the denominator `64 * d` and the zero quotient. The block writes exactly
these sixteen words and reads the numerator and the denominator. It reaches
the remainder shift when `x < 64 * d` and the saturated exit otherwise, and
keeps every register below `c.low`. -/
theorem run {s : Thread} (code : Code c C) (hf : f.In k)
    (hc : (((shape lanes gx gy gz args heap).prog k).env u).code = C)
    (safe : s.fault = false) (line : s.pc = c.pc)
    (num : s.regs c.num = some f.base) (den : s.regs c.den = some (f.base+32))
    (quo : s.regs c.quo = some (f.base+64))
    (hx : x < 2^256) (hd : d < 2^249)
    (words : ∀ i < 8, i ≠ 3 → s.regs (c.shift.word i) = some (Fixed.word x i))
    (wide : s.regs (Init.wide c.shift) = some h) (third : h % 2^32 = Fixed.word x 3)
    (dens : ∀ i < 7, s.regs (c.norm.word i) = some (Fixed.word d i))
    (top : s.regs (c.norm.word 7) = some e) (high : e % 2^32 = Fixed.word d 7)
    (numerator : Holds f u numWord 8 x M)
    (denominator : Holds f u denWord 8 (64*d) N)
    (quotient : Holds f u quoWord 8 0 N)
    (hR : ∀ l, region f u numWord 8 l ∨ region f u denWord 8 l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog k) u R M N s z (written f u) ∧
      Done c s z x d := by
  classical
  have room := hf.room
  let K : Mem := fun l => if written f u l then N l else M l
  have numK : Holds f u numWord 8 x K := numerator.same fun l hl =>
    ite_eq_right fun w => w.apart (v := u) (.inl (by decide)) hl
  have denK : Holds f u denWord 8 (64*d) K := denominator.same fun l hl => ite_eq_left (.inr hl)
  exact run_stores (M := M) (K := K) (Q := fun i => field f u (quoWord+i))
    (D := fun i => field f u (denWord+i)) code hc safe line num den quo (by omega) (by omega)
    hx hd words wide third dens top high
    (fun i hi => quotient.store hf (by decide) hi (Nat.mod_eq_of_lt (Fixed.word_lt _ _)))
    (fun i hi => denominator.store hf (by decide) hi (Nat.mod_eq_of_lt (Fixed.word_lt _ _)))
    (ratio c.lex code.size hf numK denK hR)
    (fun _ _ nw => ite_eq_right nw) (fun _ _ w => ite_eq_left w)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Gate
