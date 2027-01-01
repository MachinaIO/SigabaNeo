import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillExact
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillBlock

/-!
# From the decision register to the visible result of a refill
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

variable {Y : ℕ} {result : Option Bool}

def outcome (base k X : ℕ) (f : Data) (a : Request) : Option Bool :=
  if quick base X f a = none then strict k a.coin.val (lower base X) (upper base X f a)
  else quick base X f a

def branchWrites (base k X : ℕ) (f : Data) (a : Request) (W : WriteSet) : WriteSet :=
  if quick base X f a = none then checks k a.coin.val (upper base X f a) W else W

def updated (base w : ℕ) (draw work : Buffer) (k X : ℕ) (f : Data) (a : Request) : WriteSet :=
  fun l => basics l ∨ branchWrites base k X f a
      (Save.writes base w draw work k (outcome base k X f a)) l

/-- The postcondition observes only bytes in the path's actual write set. -/
def report (base w : ℕ) (draw work : Buffer) (k X : ℕ) (f : Data) (a : Request) :=
  Arrays.image (lower base X) 256 a.coin.val (Fixed.cutoff (upper base X f a) 0)
    (Fixed.cutoff (lower base X) 0)
        (Save.totalMem base w draw work a X (span f a) (outcome base k X f a))

theorem writes_stable (l : Loc) (e : Save.writes base w draw work k result l) : stable l := by
  rcases e with e|⟨_,e⟩
  · exact stable_field _ e
  · obtain ⟨_,rfl⟩ := Save.saveWrites_heap e
    trivial

theorem report_heap (l : Loc) (e : stable l) :
    report base w draw work k X f a l = Save.totalMem base w draw work a X (span f a)
        (outcome base k X f a) l := by
  apply Arrays.image_outside
  rintro (u|u|u|u)
  · exact basics_free _ (.inl u) e
  all_goals exact region_free _ _ u e

theorem Shape.Input.close (h : σ.Input base w key draw work k heap f a)
    (hm : Intact σ base w key draw work k heap M)
    (hs : Abs s (σ.pc 4066) (Save.joined σ (DecisionFirst.FP.code (outcome base k X f a))
      (checkpoint σ base X (span f a)))) :
    let P := σ.machine base w key draw work k heap
    Single P headLane externalByte M (report base w draw work k X f a) s (finished P headLane)
      (Save.writes base w draw work k (outcome base k X f a)) := by
  have lim := h.round
  obtain ⟨z,p,hz⟩ := Save.totalExit (t := headLane) (a := a) h.ready hm.args
    (fun _ e => by omega) (fun _ => complete_words h.binary X (span f a)) hs
  have rd : ∀ l, Save.reads base w work k (outcome base k X f a) l → externalByte l := by
    rintro l (u|⟨_,e,_⟩)
    · exact stable_ext _ (args_stable _ u)
    · omega
  have q := Block.Spec.inputs p rd
  exact Single.plain (DecisionFirst.recast q
    (fun l e => (report_heap l (writes_stable l e)).symm)) hz

theorem Shape.Input.classify (h : σ.Input base w key draw work k heap f a)
    (hm : Intact σ base w key draw work k heap M) (coin : Arrays.Holds coinWord a.coin.val M)
    (hs : Abs s (if quick base X f a = none then (σ.pc 1122) else (σ.pc 4066))
        (Refill.route σ base k X f a)) :
    let P := σ.machine base w key draw work k heap
    Single P headLane externalByte M (report base w draw work k X f a) s (finished P headLane)
      (branchWrites base k X f a (Save.writes base w draw work k (outcome base k X f a))) := by
  intro P
  unfold branchWrites
  by_cases openCase : quick base X f a = none
  · rw [ite_eq_left openCase] at hs ⊢
    refine h.exactBranch hm coin (Arrays.image_low _ _ _ _ _ _)
      (Arrays.image_high _ _ _ _ _ _) hs ?_
    intro m z hi hz
    exact h.close hi (by rw [outcome,ite_eq_left openCase]; exact hz)
  · rw [ite_eq_right openCase] at hs ⊢
    exact h.close hm (by
      rw [outcome,ite_eq_right openCase]
      exact hs.sub (Live.sub (quick_done σ base k X f a)))

/-- The first two arrays and coin are the only bytes installed before the filter. -/
def initialArrays (base X : ℕ) (a : Request) (M : Mem) :=
  Bounds.Stack.image (lower base X) 256 (six coinWord a.coin.val M)

theorem arrays_same {l : Loc} (e : basics l) (lo hi : ℕ) :
    initialArrays base X a M l = Arrays.image (lower base X) 256 a.coin.val lo hi N l := by
  rcases e with (e|e)|⟨i,hi',j,hj,rfl⟩
  · exact Bounds.Stack.left_same _ _ _ _ _ _ e
  · exact Bounds.Stack.right_same _ _ _ _ _ _ e
  · exact ((Arrays.coin_image (lower base X) 256 a.word M).2 i hi' j hj).trans
      (Arrays.image_coin _ _ _ _ _ _ i hi' j hj).symm

theorem Shape.Input.decide (h : σ.Input base w key draw work k heap f a)
    (hm : Intact σ base w key draw work k heap M) (hU : upper base X f a < 2^232)
    (hs : Abs s (σ.pc 531) (arrived work X)) :
    let P := σ.machine base w key draw work k heap
    Single P headLane externalByte M (report base w draw work k X f a) s (finished P headLane)
      (updated base w draw work k X f a) := by
  obtain ⟨b,p,hb⟩ := h.route (N := M) hm hU hs
  let A := initialArrays base X a M
  have path : Lane (σ.machine base w key draw work k heap) headLane externalByte M A s b basics :=
    DecisionFirst.recast p (fun _ e => (arrays_same e _ _).symm)
  have hA : Intact σ base w key draw work k heap A := stack_intact (hm.six _ _) _ _
  have coin : Arrays.Holds coinWord a.coin.val A := (Arrays.coin_image _ _ a.word _).2
  refine Single.seq path (h.classify hA coin hb) ?_ (fun l e _ => arrays_same e _ _)
  intro l _ e
  unfold A initialArrays
  rw [Bounds.Stack.outside _ _ _ _ (fun b => e (.inl b)),
    Arrays.outside _ _ _ _ (fun b => e (.inr b))]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
