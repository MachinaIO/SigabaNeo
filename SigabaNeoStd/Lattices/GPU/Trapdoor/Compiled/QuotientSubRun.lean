import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientSub
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffPack
import SigabaNeoStd.GPU.PTX.Block.Prefix

/-!
# One proof for the compiled remainder subtractions of the quotient loops

A site is forty-six instructions. Word 0 is widened, subtracted, narrowed and stored. Each
later word also adds the sign of the accumulator below it. The eight stores go to the local
array at `base`, and the narrowed words stay in the registers `x 0` to `x 7`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Sub
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 2250000

/-- `x i` holds word `i` of the remainder, `den+i` the zero-extended word `i` of the
denominator, and `temp` is the first of thirty scratch registers. -/
structure Site where
  pc : ℕ
  base : ℕ
  x : ℕ → ℕ
  den : ℕ
  temp : ℕ

structure Code (c : Site) (C : List PInstr) : Prop where
  low : ∀ i < 8, c.x i < c.temp
  inj : ∀ i < 8, ∀ j < 8, c.x i = c.x j → i = j
  apart : ∀ i < 8, ∀ j < 8, c.x i ≠ c.den+j
  free : ∀ i < 8, c.x i ≠ c.base
  base : c.base < c.temp
  den : c.den+8 ≤ c.temp
  widen0 : C[c.pc]? = some (none,.alu (.cvt 64 32 false) c.temp [.reg (c.x 0)])
  sub0 : C[c.pc+1]? = some (none,.alu (.sub 64) (c.temp+1) [.reg c.temp,.reg c.den])
  narrow0 : C[c.pc+2]? = some (none,.alu (.cvt 32 64 false) (c.x 0) [.reg (c.temp+1)])
  store0 : C[c.pc+3]? =
    some (none,.st .weak (.sp .local) 4 (.disp c.base 64 0) [.reg (c.x 0)])
  widen : ∀ k < 7, C[c.pc+4+6*k]? =
    some (none,.alu (.cvt 64 32 false) (c.temp+2+4*k) [.reg (c.x (k+1))])
  sub : ∀ k < 7, C[c.pc+4+6*k+1]? =
    some (none,.alu (.sub 64) (c.temp+2+4*k+1) [.reg (c.temp+2+4*k),.reg (c.den+(k+1))])
  sign : ∀ k < 7, C[c.pc+4+6*k+1+1]? =
    some (none,.alu (.shr 64 true) (c.temp+2+4*k+2) [.reg (c.temp+1+4*k),.imm 63])
  add : ∀ k < 7, C[c.pc+4+6*k+1+1+1]? =
    some (none,.alu (.add 64) (c.temp+2+4*k+3) [.reg (c.temp+2+4*k+1),.reg (c.temp+2+4*k+2)])
  narrow : ∀ k < 7, C[c.pc+4+6*k+1+1+1+1]? =
    some (none,.alu (.cvt 32 64 false) (c.x (k+1)) [.reg (c.temp+2+4*k+3)])
  store : ∀ k < 7, C[c.pc+4+6*k+1+1+1+1+1]? =
    some (none,.st .weak (.sp .local) 4 (.disp c.base 64 ((4*(k+1) : ℕ) : ℤ))
      [.reg (c.x (k+1))])

/-- The registers outside the scratch window, apart from the first `k` remainder words. -/
def Frame (c : Site) (k : ℕ) (s z : Thread) : Prop :=
  ∀ r, (r < c.temp ∨ c.temp+30 ≤ r) → (∀ i < k, r ≠ c.x i) → z.regs r = s.regs r

structure Start (c : Site) (s : Thread) (x y b : ℕ) : Prop where
  safe : s.fault = false
  line : s.pc = c.pc
  left : ∀ i < 8, s.regs (c.x i) = some (Fixed.word x i)
  right : ∀ i < 8, s.regs (c.den+i) = some (Fixed.word y i)
  base : s.regs c.base = some b
  fits : b+32 ≤ 2^64

/-- The state after word `j` has been stored. -/
structure Done (c : Site) (s z : Thread) (x y j : ℕ) : Prop where
  safe : z.fault = false
  line : z.pc = c.pc+4+6*j
  words : ∀ i < j+1, z.regs (c.x i) = some (Fixed.word (x-y) i)
  top : z.regs (c.temp+1+4*j) = some (acc x y j)
  frame : Frame c (j+1) s z

def Written (W : ℕ → Loc → Prop) (k : ℕ) : Loc → Prop := fun l => ∃ i < k, W i l

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem}
  {s a : Thread} {c : Site} {C : List PInstr} {x y b j : ℕ} {W : ℕ → Loc → Prop}

theorem writes {U V : Loc → Prop} {z : Thread} (h : Lane P t R M N s z U)
    (e : ∀ l, U l ↔ V l) : Lane P t R M N s z V := by
  have : U = V := funext fun l => propext (e l)
  exact this ▸ h

theorem address (h : b+32 ≤ 2^64) (hk : j < 8) :
    Lachesis.ofInt 64 ((b : ℤ) + ((4*j : ℕ) : ℤ)) = b+4*j := by
  unfold Lachesis.ofInt
  omega

theorem first (code : Code c C) (hc : (P.env t).code = C) (hxy : y ≤ x)
    (h : Start c s x y b)
    (store : Store (P.env t) N (.sp .local) 4 b (Fixed.word (x-y) 0) (W 0)) :
    ∃ z, Lane P t R M N s z (Written W 1) ∧ Done c s z x y 0 := by
  have lo := code.low 0 (by decide)
  have fr := code.free 0 (by decide)
  have ap := code.apart 0 (by decide) 0 (by decide)
  have dn := code.den
  have bs := code.base
  have r0 : s.regs c.den = some (Fixed.word y 0) := h.right 0 (by decide)
  have h₀ := Prefix.start (R := blank) (M := M) (N := N) hc h.safe h.line
  have h₁ := h₀.alu code.widen0 [Fixed.word x 0] (Fixed.word x 0) rfl
    (by simp [TState.val,h.left 0 (by decide)]) rfl (Cutoff.cvt_u64_u32 (word_lt _ _))
  have h₂ := h₁.alu code.sub0 [Fixed.word x 0,Fixed.word y 0] (acc x y 0) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.den ≠ c.temp by omega,r0]) rfl
    (Cutoff.sub_nat (by have := word_lt x 0; omega) (by have := word_lt y 0; omega))
  have h₃ := h₂.alu code.narrow0 [acc x y 0] (Fixed.word (x-y) 0) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl
    ((Cutoff.cvt_apply _).trans (acc_low hxy 0))
  have st := Lane.store (R := blank) (M := M) (N := N) (W := W 0) h₃.safe
    (h₃.next code.store0) (addr := b) (v := Fixed.word (x-y) 0)
    (by
      have e := address (b := b) (j := 0) h.fits (by decide)
      simp only [TState.val,TState.set,TState.adv,Ne.symm fr,
        show c.base ≠ c.temp+1 by omega,show c.base ≠ c.temp by omega,ite_false,h.base]
      simpa using e)
    (by simp [TState.val,TState.set,TState.adv]) store
  refine ⟨_,writes ((Lane.nil s).follow (h₃.path.before st) (fun _ h => h.elim)
    (fun _ _ h => h)) ?_,h₃.safe,?_,?_,?_,?_⟩
  · intro l
    constructor
    · rintro (h|h)
      · exact h.elim
      · exact ⟨0,by decide,h⟩
    · rintro ⟨i,hi,h⟩
      obtain rfl : i = 0 := by omega
      exact .inr h
  · change _+1 = _
    rw [h₃.line]
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp [TState.set,TState.adv]
  · simp [TState.set,TState.adv,show c.temp+1 ≠ c.x 0 by omega]
  · intro r hr ne
    have := ne 0 (by decide)
    simp [TState.set,TState.adv,this,show r ≠ c.temp+1 by omega,show r ≠ c.temp by omega]

theorem next (code : Code c C) (hc : (P.env t).code = C) (hxy : y ≤ x)
    (h : Start c s x y b) (hj : j < 7)
    (store : Store (P.env t) N (.sp .local) 4 (b+4*(j+1)) (Fixed.word (x-y) (j+1)) (W (j+1)))
    (lane : Lane P t R M N s a (Written W (j+1))) (d : Done c s a x y j) :
    ∃ z, Lane P t R M N s z (Written W (j+2)) ∧ Done c s z x y (j+1) := by
  have lo := code.low (j+1) (by omega)
  have fr := code.free (j+1) (by omega)
  have dn := code.den
  have bs := code.base
  have rx : a.regs (c.x (j+1)) = some (Fixed.word x (j+1)) :=
    (d.frame _ (.inl lo) (fun i hi e => by
      have := code.inj _ (by omega) _ (by omega) e
      omega)).trans (h.left (j+1) (by omega))
  have ry : a.regs (c.den+(j+1)) = some (Fixed.word y (j+1)) :=
    (d.frame (c.den+(j+1)) (.inl (by omega))
      (fun i hi e => code.apart i (by omega) (j+1) (by omega) e.symm)).trans
      (h.right (j+1) (show j+1 < 8 by omega))
  have rb : a.regs c.base = some b :=
    (d.frame c.base (.inl bs) (fun i hi e => code.free i (by omega) e.symm)).trans h.base
  have h₀ := Prefix.start (R := blank) (M := M) (N := N) hc d.safe d.line
  have h₁ := h₀.alu (code.widen j hj) [Fixed.word x (j+1)] (Fixed.word x (j+1)) rfl
    (by simp [TState.val,rx]) rfl (Cutoff.cvt_u64_u32 (word_lt _ _))
  have h₂ := h₁.alu (code.sub j hj) [Fixed.word x (j+1),Fixed.word y (j+1)]
    (diff x y (j+1)) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.den+(j+1) ≠ c.temp+2+4*j by omega,ry])
    rfl
    (Cutoff.sub_nat (by have := word_lt x (j+1); omega) (by have := word_lt y (j+1); omega))
  have h₃ := h₂.alu (code.sign j hj) [acc x y j,63] (Cutoff.ext (acc x y j)) rfl
    (by simp [TState.val,TState.set,TState.adv,show c.temp+1+4*j ≠ c.temp+2+4*j+1 by omega,
      d.top]) rfl
    (Cutoff.shr_s64_63 _ (acc_lt x y j))
  have h₄ := h₃.alu (code.add j hj) [diff x y (j+1),Cutoff.ext (acc x y j)]
    (acc x y (j+1)) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl rfl
  have h₅ := h₄.alu (code.narrow j hj) [acc x y (j+1)] (Fixed.word (x-y) (j+1)) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl
    ((Cutoff.cvt_apply _).trans (acc_low hxy (j+1)))
  have st := Lane.store (R := blank) (M := M) (N := N) (W := W (j+1)) h₅.safe
    (h₅.next (code.store j hj)) (addr := b+4*(j+1)) (v := Fixed.word (x-y) (j+1))
    (by
      have e := address (b := b) (j := j+1) h.fits (by omega)
      simp only [TState.val,TState.set,TState.adv,Ne.symm fr,
        show c.base ≠ c.temp+2+4*j+3 by omega,show c.base ≠ c.temp+2+4*j+2 by omega,
        show c.base ≠ c.temp+2+4*j+1 by omega,show c.base ≠ c.temp+2+4*j by omega,
        ite_false,rb]
      simpa using e)
    (by simp [TState.val,TState.set,TState.adv]) store
  refine ⟨_,writes (lane.follow (h₅.path.before st) (fun _ h => h.elim)
    (fun _ _ h => h)) ?_,h₅.safe,?_,?_,?_,?_⟩
  · intro l
    constructor
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨j+1,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases e : i = j+1
      · exact .inr (e ▸ h)
      · exact .inl ⟨i,by omega,h⟩
  · change _+1 = _
    rw [h₅.line]
    omega
  · intro i hi
    by_cases e : i = j+1
    · subst e
      simp [TState.set,TState.adv]
    · have lt := code.low i (by omega)
      have ne : c.x i ≠ c.x (j+1) := fun q => e (code.inj _ (by omega) _ (by omega) q)
      simp [TState.set,TState.adv,ne,show c.x i ≠ c.temp+2+4*j+3 by omega,
        show c.x i ≠ c.temp+2+4*j+2 by omega,show c.x i ≠ c.temp+2+4*j+1 by omega,
        show c.x i ≠ c.temp+2+4*j by omega,d.words i (by omega)]
  · rw [show c.temp+1+4*(j+1) = c.temp+2+4*j+3 by omega]
    simp [TState.set,TState.adv,show c.temp+2+4*j+3 ≠ c.x (j+1) by omega]
  · intro r hr ne
    have := ne (j+1) (by omega)
    simp [TState.set,TState.adv,this,show r ≠ c.temp+2+4*j+3 by omega,
      show r ≠ c.temp+2+4*j+2 by omega,show r ≠ c.temp+2+4*j+1 by omega,
      show r ≠ c.temp+2+4*j by omega,d.frame r hr (fun i hi => ne i (by omega))]

/-- The eight stored words and the remainder registers hold `x - y`. Every register outside
the scratch window and the eight remainder words is unchanged. -/
theorem run (code : Code c C) (hc : (P.env t).code = C) (hxy : y ≤ x)
    (h : Start c s x y b)
    (stores : ∀ i < 8,
      Store (P.env t) N (.sp .local) 4 (b+4*i) (Fixed.word (x-y) i) (W i)) :
    ∃ z, Lane P t R M N s z (Written W 8) ∧ z.fault = false ∧ z.pc = c.pc+46 ∧
      (∀ i < 8, z.regs (c.x i) = some (Fixed.word (x-y) i)) ∧ Frame c 8 s z := by
  have loop : ∀ j < 8, ∃ z, Lane P t R M N s z (Written W (j+1)) ∧ Done c s z x y j := by
    intro j
    induction j with
    | zero => exact fun _ => first code hc hxy h (stores 0 (by decide))
    | succ j ih =>
      intro hj
      obtain ⟨a,lane,d⟩ := ih (by omega)
      exact next code hc hxy h (by omega) (stores (j+1) hj) lane d
  obtain ⟨z,lane,d⟩ := loop 7 (by decide)
  exact ⟨z,lane,d.safe,d.line,d.words,d.frame⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Sub
