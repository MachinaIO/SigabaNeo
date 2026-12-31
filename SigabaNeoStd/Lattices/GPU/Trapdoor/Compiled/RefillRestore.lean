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
variable {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request}
    {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

open DecisionFirst (externalByte word_small word_nat)
variable {X : ℕ}

open Bounds.Stack (field image left words)

def readTail (work : Buffer) (X y : ℕ) :=
  (500,u (Fixed.word y 0))::
  (501,u (Fixed.word y 1))::
  (502,u (Fixed.word y 2))::
  (503,u (Fixed.word y 3))::
  (504,u (Fixed.word y 4))::
  (505,u (Fixed.word y 5))::
  (506,u (Fixed.word y 6))::
  (498,u (Fixed.word y 7))::waitingTail work X

theorem other_left {l : Loc} (h : written other l) : left l := by
  obtain ⟨i,_,hi,e⟩ := (writes_other _).mp h
  exact ⟨i,hi,e⟩

theorem stack_intact (hm : Intact key draw work k heap M) (x y : ℕ) :
    Intact key draw work k heap (image x y M) := by
  intro l hl
  rw [Bounds.Stack.outside]
  · exact hm l hl
  · rintro (⟨_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩) <;> exact hl

theorem Input.restore (h : Input key draw work k heap f a)
    (hm : Intact key draw work k heap M) (hs : Abs s 543 (waitingTail work X)) :
    let P := machine key draw work k heap
    ∃ z, Lane P headLane stable M (image (operand X) 0 N) s z (written other) ∧
      Abs z 558 (readTail work X f.tail) := by
  intro P
  have dev := layout key draw work k heap
  have store (i : ℕ) (hi : i < 8) :
      Store (P.env headLane) (image (operand X) 0 N) (.sp .local) 4
        (1572864+4*i) (u (Fixed.word X (i+2))).toNat (field i) := by
    apply Bounds.Stack.store key draw work k heap (by omega)
    rw [word_small,Bounds.Stack.words,ite_eq_left hi,operand_word X hi]
  exact block (R := stable) (M := M) (N := image (operand X) 0 N)
    hs (dev.code headLane) (dev.window headLane) 15
    ((List.range 8).map fun i => u (Fixed.word f.tail i)) other (readTail work X f.tail) rfl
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

theorem first_retained (X : ℕ) (m : Mem) (l : Loc) (h : left l) (free : ¬ written other l) :
    image (firstWord X) 0 m l = image (operand X) 0 m l := by
  obtain ⟨i,hi,e⟩ := h
  have eq : i = 0 := by
    by_contra ne
    exact free ((writes_other _).mpr ⟨i,by omega,hi,e⟩)
  subst i
  obtain ⟨j,hj,rfl⟩ := e
  rw [Bounds.Stack.atByte (by decide) hj,Bounds.Stack.atByte (by decide) hj]
  have eq₀ : words (firstWord X) 0 0 = words (operand X) 0 0 := by
    change firstWord X / 2^0 % 2^32 = Fixed.word (operand X) 0
    rw [operand_word X (by decide),pow_zero,Nat.div_one,Nat.mod_eq_of_lt (by
      unfold firstWord Fixed.word
      exact Nat.mod_lt _ (by decide))]
    rfl
  rw [eq₀]

theorem Input.readSaved (h : Input key draw work k heap f a)
    (hm : Intact key draw work k heap M) (hs : Abs s 531 (arrived work X)) :
    let P := machine key draw work k heap
    ∃ z, Lane P headLane stable M (image (operand X) 0 M) s z left ∧
      Abs z 558 (readTail work X f.tail) := by
  obtain ⟨u,p,hu⟩ := h.initStack hm hs
  obtain ⟨z,q,hz⟩ := h.restore (N := M) (stack_intact hm _ _) hu
  have r := Block.Spec.seq p q (fun l e _ => (hm l e).symm.trans (stack_intact hm _ _ l e))
    (first_retained X M)
  rw [show (fun l => left l ∨ written other l) = left by
    funext l;exact propext ⟨fun e => e.elim id other_left,Or.inl⟩] at r
  exact ⟨z,r.inputs (fun _ e => e.elim id id),hz⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
