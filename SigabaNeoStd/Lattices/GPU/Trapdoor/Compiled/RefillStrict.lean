import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillCalls
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillCompare

/-!
# Strict comparison, including equality and the last refill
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

/-- The second comparison only requests a new bound for a strict inequality. -/
def lastChoice (x L : ℕ) : Option Bool :=
  if x < Fixed.cutoff L 0 then none else some false

def strict (k x L U : ℕ) : Option Bool :=
  if x < Fixed.cutoff U 0 then some true
  else if k = 224 then some false else lastChoice x L

theorem Intact.six (hm : Intact σ base w key draw work k heap M) (a x : ℕ) :
    Intact σ base w key draw work k heap (six a x M) := by
  intro l e
  rw [Arrays.outside _ _ _ _ (fun p => region_free a l p e)]
  exact hm l e

theorem array_agree {i : ℕ} (h : Arrays.Holds i x N) (l : Loc)
    (e : region i l) : six i x M l = N l := by
  obtain ⟨a,ha,j,hj,rfl⟩ := e
  exact ((Arrays.holds i x M) a ha j hj).trans (h a ha j hj).symm

theorem pair_ext (i j : ℕ) (l : Loc) (e : region i l ∨ region j l) : externalByte l :=
  e.elim (region_ext i l) (region_ext j l)

theorem Shape.Input.compareLow (h : σ.Input base w key draw work k heap f a)
    (hm : Intact σ base w key draw work k heap M) (coin : Arrays.Holds coinWord a.coin.val M)
    (cut : Arrays.Holds lowWord (Fixed.cutoff U 0) M)
    (hs : Abs s (σ.pc 2578) (lowerInputs σ L v)) :
    let P := σ.machine base w key draw work k heap
    ∃ z, Lane P headLane externalByte M M s z blank ∧
      Abs z (Compare.lowExit σ a.coin.val (Fixed.cutoff U 0) k)
        ((σ.reg 846,if a.coin.val < Fixed.cutoff U 0 then 1 else 0)::lowerInputs σ L v) := by
  shapes σ <;>
  · have round := (h.roundLoad hm).transport stable_ext (fun _ _ => rfl)
    have hk := h.round
    rw [toNat_ofNat_lt (show k < 2^64 by omega)] at round
    have arr := Arrays.low σ base w key draw work k heap coin cut (pair_ext _ _)
    exact Compare.lowAbs (p := u coinAddr) (q := u lowAddr)
      (Save.code_eq σ base w key draw work k heap headLane) arr round a.coin.isLt
          (Cutoff.cutoff_lt _ _)
      rfl rfl rfl hs

theorem compareHigh (coin : Arrays.Holds coinWord a.coin.val M)
    (cut : Arrays.Holds highWord (Fixed.cutoff L 0) M)
    (hs : Abs s (σ.pc 4052) ((σ.reg 846,0)::addresses σ v)) :
    let P := σ.machine base w key draw work k heap
    ∃ z, Lane P headLane externalByte M M s z blank ∧
      Abs z (σ.pc 4066) (Save.joined σ (DecisionFirst.FP.code (lastChoice a.coin.val L)) v) := by
  shapes σ <;>
  · have arr := Arrays.high σ base w key draw work k heap coin cut (pair_ext _ _)
    obtain ⟨z,p,hz⟩ := Compare.highAbs (N := M) (p := u coinAddr) (q := u highAddr)
      (Save.code_eq σ base w key draw work k heap headLane) arr a.coin.isLt (Cutoff.cutoff_lt _ _)
      rfl rfl rfl hs
    refine ⟨z,p,?_⟩
    unfold lastChoice
    by_cases eq : a.coin.val = Fixed.cutoff L 0
    · rw [ite_eq_left eq] at hz
      rw [ite_eq_right (not_lt_of_ge (le_of_eq eq.symm))]
      exact hz.sub (Live.sub ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    rw [ite_eq_right eq] at hz
    by_cases lt : a.coin.val < Fixed.cutoff L 0
    · rw [ite_eq_left lt] at hz ⊢
      exact hz.sub (Live.sub ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    · rw [ite_eq_right lt] at hz ⊢
      exact hz.sub (Live.sub ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
