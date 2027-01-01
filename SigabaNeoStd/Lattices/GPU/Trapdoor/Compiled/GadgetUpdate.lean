import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDigitGuard
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetUpdateSubtract

/-!
# Loop increment and two-word updates of the signed accumulator
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Update
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 6500000

open Entry (Params Id machine coeff lane)
open SigabaNeo.Lattices.Trapdoor.MP12 Geometric
open LiftFix (lo hi Yields)
open Distance.Trace (block enter push)
open LoopState (early descending)

variable {p : Params} {t : Id p} {s : Thread} {R : WriteSet} {M N : Mem}
  {d : LoopState} {i k : ℕ} {v : ZMod 2013265921} {x j : ℤ}

def carry (t : Id p) (d : LoopState) (k : ℕ) : SymRegs :=
  (142,u k)::(116,u (lo d.x))::(127,u (hi d.x))::(120,u d.scale)::
    (121,u d.weight)::(125,u d.norm)::(138,u d.v.val)::Context.fixed t

/-- The state has been updated but the stage counter has not yet advanced. -/
def pending (t : Id p) (d : LoopState) (k : ℕ) :=
  (141,u (d.i-1))::carry t d k

theorem advance (pos : 0 < d.i) (le : d.i ≤ p.width) (hw : p.width ≤ 60)
    (hs : Abs s 2713 (pending t d k)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧
      Abs z (if d.i < p.width then 166 else 2716) (Context.loop t d k) := by
  let W := fun i => decide (i = 141 ∨ i = 2416)
  have kept : Abs s 2713 (carry t d k) := hs.sub (Live.sub (by live))
  have frame : ∀ a ∈ carry t d k, W a.1 = false := by
    simp [W,carry,Context.fixed,Context.complete,Context.destination,Entry.initial]
  have r := enter (P := machine p) (t := t) (R := R) (M := M) (N := N) W hs
    (ρ := [(141,d.i-1),(118,p.width)]) ⟨by omega,by omega,trivial⟩ (by live)
  have add : (AluOp.add 32).apply [d.i-1,1] = d.i := by simp only [AluOp.apply]; omega
  have gt : (AluOp.setp .gt 32 false).apply [p.width,(AluOp.add 32).apply [d.i-1,1]] =
      before d.i p.width := by rw [add,greater (by omega) (by omega)]
  have a := r.more (Entry.code t) 2 rfl (σ := [(141,d.i),(2416,before d.i p.width)])
    ⟨_,rfl,congrArg some add,congrArg some gt,trivial⟩
  by_cases next : d.i < p.width
  · have u := a.jump (Entry.code t) (p := 2416) (dest := 166) rfl
      (congrArg some (show before d.i p.width = 1 by simp [before,next]))
    obtain ⟨z,l,hz⟩ := u.leave ⟨by omega,pred_lt _ _,trivial⟩ kept frame
    exact ⟨z,l,by rw [ite_eq_left next]; exact hz.sub (Live.sub (by live))⟩
  · have u := a.fall (Entry.code t) (p := 2416) (dest := 166) rfl
      (congrArg some (show before d.i p.width = 0 by simp [before,next]))
    obtain ⟨z,l,hz⟩ := u.leave ⟨by omega,pred_lt _ _,trivial⟩ kept frame
    exact ⟨z,l,by rw [ite_eq_right next]; exact hz.sub (Live.sub (by live))⟩

def next (i : ℕ) := if i = 0 then 2716 else 166

theorem descend {pc : ℕ} (hw : p.width ≤ 60) (hi : i < p.width)
    (hs : Abs s pc (pending t (descending p i x v) k))
    (jump : (kernel p.base p.width).body[pc]? = some (none,.bra 2713)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧
      Abs z (next i) (Context.loop t (descending p i x v) k) := by
  obtain ⟨y,l,hy⟩ := branch (R := R) (M := M) (N := N) hs (Entry.code t) jump rfl
  obtain ⟨z,m,hz⟩ := advance (R := R) (M := M) (N := N)
    (show 0 < p.width-i by omega) (Nat.sub_le _ _) hw hy
  have e : (if (descending p i x v).i < p.width then 166 else 2716) = next i := by
    change (if p.width-i < p.width then 166 else 2716) = next i
    unfold next
    split_ifs <;> omega
  rw [e] at hz
  exact ⟨z,l.before m,hz⟩

/-- A term of the signed accumulator occupies two registers. -/
def pair (x : ℤ) : LiftFix.Words := [(116,lo x),(127,hi x)]

theorem lift (h : Config p) (hw : p.width ≤ 60) (hj : |j| ≤ (limit p.base : ℤ))
    (hs : Abs s 2658 (Context.done t (early p (extraCount p.base p.width) v) j k)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧
      Abs z (next (last p.base))
        (Context.loop t (descending p (last p.base) (Radix.liftTarget v j) v) k) := by
  have hv := v.val_lt
  have eq : Radix.liftTarget v j = j * 2013265921 + v.val := by
    rw [Radix.liftTarget]
    push_cast
    ring
  let W := fun i => decide (i = 116 ∨ i = 127 ∨ i = 145 ∨ 2371 ≤ i)
  let D := early p (extraCount p.base p.width) v
  let γ := (142,u k)::(120,u D.scale)::(121,u D.weight)::(125,u D.norm)::
    (138,u v.val)::(141,u D.i)::Context.fixed t
  have keep : Abs s 2658 γ := hs.sub (Live.sub (by live))
  have r := enter (P := machine p) (t := t) (R := R) (M := M) (N := N)
    (ρ := [(236,lo j),(138,v.val)]) W hs ⟨Hint.lo_lt _,by omega,trivial⟩ (by live)
  have prod : (AluOp.mulLo 64).apply [lo j,2013265921] = lo (j*2013265921) :=
    mul_low j 2013265921
  have upper : (AluOp.mulHi 64 true).apply [lo j,2013265921] = hi (j*2013265921) :=
    product_high (D := 2013265921) (Guard.signed hj) (by decide)
  have a := add_word (a := v.val) (j*2013265921) (by omega)
  rw [← eq] at a
  have b := r.more (Entry.code t) 14 rfl (σ := pair (Radix.liftTarget v j)) (by
    refine Yields.alu (ws := [v.val]) (v := v.val) rfl rfl rfl (widen32 (by omega)) ?_
    refine Yields.alu (ws := [lo j,2013265921]) rfl rfl rfl prod ?_
    refine Yields.alu (ws := [lo j,2013265921]) rfl rfl rfl upper ?_
    exact ⟨_,rfl,congrArg some a.1,congrArg some a.2,trivial⟩)
  obtain ⟨y,l,hy⟩ := b.leave ⟨Hint.lo_lt _,Hint.hi_lt _,trivial⟩ keep (by
    simp [γ,Context.fixed,Context.complete,Context.destination,Entry.initial,W])
  have size := count h
  have idx : p.width-last p.base-1 = extraCount p.base p.width := by omega
  have out : Abs y 2672 (pending t (descending p (last p.base) (Radix.liftTarget v j) v) k) := by
    simp only [pending,LoopState.descending,idx]
    exact hy.sub (Live.sub (by live))
  obtain ⟨z,m,hz⟩ := descend (R := R) (M := M) (N := N) hw (by omega) out rfl
  exact ⟨z,l.before m,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Update
