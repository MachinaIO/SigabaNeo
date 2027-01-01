import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillInit

/-!
# Loading the saved bound and replacing the provisional local stores
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp

open DecisionFirst (Request stable stable_field stable_ext args_stable)
variable {σ : Shape} {base w : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request}
    {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

open DecisionFirst (externalByte word_small word_nat)
variable {X : ℕ}

open Bounds.Stack (field image left words)

/-- Registers once the saved bound `y` is loaded. -/
def readTail (σ : Shape) (base : ℕ) (work : Buffer) (X y : ℕ) :=
  (σ.reg 500,u (Fixed.word y 0))::
  (σ.reg 501,u (Fixed.word y 1))::
  (σ.reg 502,u (Fixed.word y 2))::
  (σ.reg 503,u (Fixed.word y 3))::
  (σ.reg 504,u (Fixed.word y 4))::
  (σ.reg 505,u (Fixed.word y 5))::
  (σ.reg 506,u (Fixed.word y 6))::
  (σ.reg 498,u (Fixed.word y 7))::waitingTail σ base work X

theorem other_left {l : Loc} (h : written other l) : left l := by
  obtain ⟨i,_,hi,e⟩ := (writes_other _).mp h
  exact ⟨i,hi,e⟩

theorem stack_intact (hm : Intact σ base w key draw work k heap M) (x y : ℕ) :
    Intact σ base w key draw work k heap (image x y M) := by
  intro l hl
  rw [Bounds.Stack.outside]
  · exact hm l hl
  · rintro (⟨_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩) <;> exact hl

/-- A glued pair stores the same operand word as an inserted pair. -/
theorem glue_word (base X : ℕ) :
    (Pair.cut (Pair.glue X 3) (Decision.shift base)).toNat % 2^32 =
      Fixed.word (operand base X) 1 := by
  rw [Pair.glue_eq]
  exact pair_word base X (i := 1) (by decide)

theorem Shape.Input.restore (h : σ.Input base w key draw work k heap f a)
    (hm : Intact σ base w key draw work k heap M)
    (hs : Abs s (σ.pc 543) (waitingTail σ base work X)) :
    let P := σ.machine base w key draw work k heap
    ∃ z, Lane P headLane stable M (image (operand base X) 0 N) s z (written other) ∧
      Abs z (σ.pc 558) (readTail σ base work X f.tail) := by
  intro P
  cases σ
  · have dev := Shape.binary.layout base w key draw work k heap
    have store (i : ℕ) (hi : i < 8) :
        Store (P.env headLane) (image (operand base X) 0 N) (.sp .local) 4
          (1572864+4*i) (u (Fixed.word X (i+2))).toNat (field i) := by
      apply Bounds.Stack.store Shape.binary base w key draw work k heap (by omega)
      rw [word_small,Bounds.Stack.words,ite_eq_left hi,operand_binary (h.binary rfl) X hi]
    exact block (R := stable) (M := M) (N := image (operand base X) 0 N)
      hs (dev.code headLane) (dev.window headLane) 15
      ((List.range 8).map fun i => u (Fixed.word f.tail i)) other
      (readTail .binary base work X f.tail) rfl
      (fun l e => left_free l (other_left e))
      ⟨h.boundWord hm 0 (by decide),store 1 (by decide),
        h.boundWord hm 1 (by decide),store 2 (by decide),
        h.boundWord hm 2 (by decide),store 3 (by decide),
        h.boundWord hm 3 (by decide),store 4 (by decide),
        h.boundWord hm 4 (by decide),store 5 (by decide),
        h.boundWord hm 5 (by decide),store 6 (by decide),
        h.boundWord hm 6 (by decide),store 7 (by decide),
        h.boundWord hm 7 (by decide),
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · have dev := Shape.split.layout base w key draw work k heap
    have fit := shift_fits base
    have store (i : ℕ) (hi : i < 8) {v : ℕ} (hv : v % 2^32 = Fixed.word (operand base X) i) :
        Store (P.env headLane) (image (operand base X) 0 N) (.sp .local) 4
          (1572864+4*i) v (field i) := by
      apply Bounds.Stack.store Shape.split base w key draw work k heap (by omega)
      rw [hv,Bounds.Stack.words,ite_eq_left hi]
    have put (i : ℕ) (hi : i < 8) := store i hi (pair_word base X hi)
    exact block (R := stable) (M := M) (N := image (operand base X) 0 N)
      hs (dev.code headLane) (dev.window headLane) 37
      ((List.range 8).map fun i => u (Fixed.word f.tail i)) other
      (readTail .split base work X f.tail) rfl
      (fun l e => left_free l (other_left e))
      ⟨h.boundWord hm 0 (by decide),
        Immediate.step (k := Decision.shift base) fit rfl rfl
        ⟨store 1 (by decide) (glue_word base X),h.boundWord hm 1 (by decide),
        Immediate.step (k := Decision.shift base) fit rfl rfl
        ⟨put 2 (by decide),h.boundWord hm 2 (by decide),
        Immediate.step (k := Decision.shift base) fit rfl rfl
        ⟨put 3 (by decide),h.boundWord hm 3 (by decide),
        Immediate.step (k := Decision.shift base) fit rfl rfl
        ⟨put 4 (by decide),h.boundWord hm 4 (by decide),
        Immediate.step (k := Decision.shift base) fit rfl rfl
        ⟨put 5 (by decide),h.boundWord hm 5 (by decide),
        Immediate.step (k := Decision.shift base) fit rfl rfl
        ⟨put 6 (by decide),h.boundWord hm 6 (by decide),
        Immediate.step (k := Decision.shift base) fit rfl rfl
        ⟨put 7 (by decide),h.boundWord hm 7 (by decide),
          rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem first_retained (base X : ℕ) (m : Mem) (l : Loc) (h : left l)
    (free : ¬ written other l) :
    image (firstWord base X) 0 m l = image (operand base X) 0 m l := by
  obtain ⟨i,hi,e⟩ := h
  have eq : i = 0 := by
    by_contra ne
    exact free ((writes_other _).mpr ⟨i,by omega,hi,e⟩)
  subst i
  obtain ⟨j,hj,rfl⟩ := e
  rw [Bounds.Stack.atByte (by decide) hj,Bounds.Stack.atByte (by decide) hj,first_word]
  rfl

theorem Shape.Input.readSaved (h : σ.Input base w key draw work k heap f a)
    (hm : Intact σ base w key draw work k heap M) (hs : Abs s (σ.pc 531) (arrived work X)) :
    let P := σ.machine base w key draw work k heap
    ∃ z, Lane P headLane stable M (image (operand base X) 0 M) s z left ∧
      Abs z (σ.pc 558) (readTail σ base work X f.tail) := by
  obtain ⟨u,p,hu⟩ := h.initStack hm hs
  obtain ⟨z,q,hz⟩ := h.restore (N := M) (stack_intact hm _ _) hu
  have r := Block.Spec.seq p q (fun l e _ => (hm l e).symm.trans (stack_intact hm _ _ l e))
    (first_retained base X M)
  rw [show (fun l => left l ∨ written other l) = left by
    funext l;exact propext ⟨fun e => e.elim id other_left,Or.inl⟩] at r
  exact ⟨z,r.inputs (fun _ e => e.elim id id),hz⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
