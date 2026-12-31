import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillStrict

/-!
# The exact branch continues until a comparison or the last round decides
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

open PtxSym.Block.Choice
open Arrays (coinAddr lowAddr highAddr region coinWord lowWord highWord six)
variable {L U : ℕ} {v : ℕ → UInt64} {W : WriteSet} {H : Thread → Prop}

def extra (k x U : ℕ) (W : WriteSet) : WriteSet :=
  if x < Fixed.cutoff U 0 ∨ k = 224 then W else fun l => region highWord l ∨ W l

def checks (k x U : ℕ) (W : WriteSet) : WriteSet :=
  fun l => region lowWord l ∨ extra k x U W l

theorem afterLow
    (hm : Intact σ base w key draw work k heap M) (coin : Arrays.Holds coinWord a.coin.val M)
    (high : Arrays.Holds highWord (Fixed.cutoff L 0) N)
    (hs : Abs s (Compare.lowExit σ a.coin.val (Fixed.cutoff U 0) k)
      ((σ.reg 846,if a.coin.val < Fixed.cutoff U 0 then 1 else 0)::lowerInputs σ L v))
    (done : ∀ m z, Intact σ base w key draw work k heap m →
      Abs z (σ.pc 4066) (Save.joined σ (DecisionFirst.FP.code (strict k a.coin.val L U)) v) →
      Single (σ.machine base w key draw work k heap) headLane externalByte m N z H W) :
    Single (σ.machine base w key draw work k heap) headLane externalByte M N s H
      (extra k a.coin.val U W) := by
  shapes σ <;>
  · unfold extra
    unfold Compare.lowExit at hs
    by_cases test : a.coin.val < Fixed.cutoff U 0
    · rw [ite_eq_left (Or.inl test)]
      rw [ite_eq_left (Or.inl test),ite_eq_left test] at hs
      apply done M _ hm
      rw [strict,ite_eq_left test]
      exact hs.sub (Live.sub ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    by_cases cap : k = 224
    · rw [ite_eq_left (Or.inr cap)]
      rw [ite_eq_left (Or.inr cap),ite_eq_right test] at hs
      apply done M _ hm
      rw [strict,ite_eq_right test,ite_eq_left cap]
      exact hs.sub (Live.sub ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    have next : ¬(a.coin.val < Fixed.cutoff U 0 ∨ k = 224) := not_or.mpr ⟨test,cap⟩
    rw [ite_eq_right next]
    rw [ite_eq_right next,ite_eq_right test] at hs
    refine runLower (L := L) (v := v) hs ?_ (fun l e _ => array_agree high l e)
    intro z hz
    have saved := coin.six (b := highWord) (by decide) (Fixed.cutoff L 0)
    obtain ⟨b,p,hb⟩ := compareHigh (w := w) (key := key) (draw := draw) (work := work)
      (k := k) (heap := heap) (a := a) saved (Arrays.holds _ _ M) hz
    apply Single.before p
    apply done _ _ (hm.six _ _)
    rw [strict,ite_eq_right test,ite_eq_right cap]
    exact hb

theorem Shape.Input.exactBranch (h : σ.Input base w key draw work k heap f a)
    (hm : Intact σ base w key draw work k heap M) (coin : Arrays.Holds coinWord a.coin.val M)
    (low : Arrays.Holds lowWord (Fixed.cutoff (upper base X f a) 0) N)
    (high : Arrays.Holds highWord (Fixed.cutoff (lower base X) 0) N)
    (hs : Abs s (σ.pc 1122) (Refill.route σ base k X f a))
    (done : ∀ m z, Intact σ base w key draw work k heap m →
      Abs z (σ.pc 4066) (Save.joined σ
        (DecisionFirst.FP.code (strict k a.coin.val (lower base X) (upper base X f a)))
        (checkpoint σ base X (span f a))) →
      Single (σ.machine base w key draw work k heap) headLane externalByte m N z H W) :
    Single (σ.machine base w key draw work k heap) headLane externalByte M N s H
      (checks k a.coin.val (upper base X f a) W) := by
  refine runUpper hs ?_ (fun l e _ => array_agree low l e)
  intro b hb
  have saved := coin.six (b := lowWord) (by decide) (Fixed.cutoff (upper base X f a) 0)
  obtain ⟨z,p,hz⟩ := h.compareLow (U := upper base X f a) (hm.six _ _) saved (Arrays.holds _ _ M) hb
  exact Single.before p (afterLow (a := a) (U := upper base X f a) (hm.six _ _) saved high hz done)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
