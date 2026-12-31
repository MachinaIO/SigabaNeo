import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillRestore
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillContract
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillBounds

/-!
# Contracting the saved tail for a nonzero round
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
set_option maxRecDepth 32000

def rest (X : ℕ) : Bounds.Rest :=
  ⟨1572928,1572952,1572976,u (Fixed.word X 0),u (Fixed.word X 1),u (Fixed.word X 10)⟩

/-- The wide registers of the split shape for the accumulator `X`. -/
def wide (base X : ℕ) : Bounds.Wide where
  low := Pair.pair X 2
  top := Pair.pair X 9
  word k := if k = 1 then Pair.cut (Pair.glue X 3) (Decision.shift base)
    else Pair.cut (Pair.pair X (k+2)) (Decision.shift base)
  kept k := u (Fixed.word X (k+2))

theorem wide_fits (base X : ℕ) :
    (wide base X).Fits (Decision.shift base) (operand base X) := by
  have hs : Decision.shift base ≤ 32 := (Decision.shift_le base).trans (by decide)
  refine ⟨?_,rfl,?_⟩
  · intro k hk
    rw [operand_word base X (by omega)]
    by_cases one : k = 1
    · subst one
      change Pair.cut (Pair.glue X 3) (Decision.shift base) &&& 4294967295 = _
      rw [Pair.glue_eq]
      exact Pair.cut_mask hs X 3
    · change (if k = 1 then _ else _) &&& 4294967295 = _
      rw [ite_eq_right one]
      exact Pair.cut_mask hs X (k+2)
  · rw [operand_word base X (by decide)]
    exact Pair.cut_low hs X 9

/-- Registers of the split shape once all eight pairs are shifted again, newest first. -/
def joined (base : ℕ) (work : Buffer) (X y : ℕ) : SymRegs :=
  (577,Pair.cut (Pair.pair X 8) (Decision.shift base))::
  (575,Pair.cut (Pair.pair X 7) (Decision.shift base))::(573,Pair.half X 8)::
  (572,Pair.cut (Pair.pair X 6) (Decision.shift base))::(570,Pair.half X 7)::
  (569,Pair.cut (Pair.pair X 5) (Decision.shift base))::(567,Pair.half X 6)::
  (566,Pair.cut (Pair.pair X 4) (Decision.shift base))::(564,Pair.half X 5)::
  (563,Pair.cut (Pair.glue X 3) (Decision.shift base))::(560,Pair.half X 4)::
  (559,low32 (Pair.cut (Pair.pair X 9) (Decision.shift base)))::
  (558,Pair.cut (Pair.pair X 9) (Decision.shift base))::
  (557,Pair.pair X 9)::(556,Pair.half X 9)::readTail .split base work X y

local macro "live" : tactic =>
  `(tactic| repeat (first | exact trivial | refine ⟨rfl,?_⟩))

theorem Shape.Input.contract (h : σ.Input base w key draw work k heap f a)
    (hm : Intact σ base w key draw work k heap M)
    (hs : Abs s (σ.pc 558) (readTail σ base work X f.tail)) :
    let P := σ.machine base w key draw work k heap
    ∃ z, Lane P headLane stable M N s z blank ∧
      Abs z (σ.pc 879) (Bounds.incoming σ (operand base X) (Trapdoor.contract f.tail a.row)
        (rest X) (wide base X)) := by
  intro P
  have arg := (h.param headLane (i := 0) (by decide)).transport (S := stable) (fun _ => id) hm
  have row := h.row hm
  have zero (v : UInt64) : ((0:UInt64) &&& v) &&& 1 = 0 := by simp
  cases σ
  · have dev := Shape.binary.layout base w key draw work k heap
    have hc := dev.code headLane
    have hw := dev.window headLane
    have hb := h.binary rfl
    obtain ⟨b₀,p,hu⟩ := branch (R := stable) (M := M) (N := N) hs hc (dest := 573) (g := none)
      rfl rfl
    have flag : ((0:UInt64) &&& gt (Fixed.word X 9) 63) &&& 1 = 0 := zero _
    obtain ⟨b,q,hb'⟩ := straight (R := stable) (M := M) (N := N) hu hc hw 3 []
      (readTail .binary base work X f.tail) rfl ⟨congrArg some flag,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    obtain ⟨c,r,hd⟩ := branch (R := stable) (M := M) (N := N) hb' hc (dest := 580) (g := none)
      rfl rfl
    obtain ⟨d,g,he⟩ := straight (R := stable) (M := M) (N := N) hd hc hw 4
      [u key.addr,u a.row] (tailStart .binary a.row f.tail (arrived work X)) rfl
      ⟨arg,row,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    obtain ⟨z,l,hz⟩ := contractRun (W := stable) (M := M) (N := N) hc hw h.radius h.limit rfl he
    refine ⟨z,p.before (q.before (r.before (g.before l))),hz.sub (Live.sub ?_)⟩
    unfold Bounds.incoming
    simp only [operand_binary hb X (i := 0) (by decide),
      operand_binary hb X (i := 1) (by decide),
      operand_binary hb X (i := 2) (by decide),
      operand_binary hb X (i := 3) (by decide),
      operand_binary hb X (i := 4) (by decide),
      operand_binary hb X (i := 5) (by decide),
      operand_binary hb X (i := 6) (by decide),
      operand_binary hb X (i := 7) (by decide)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · have dev := Shape.split.layout base w key draw work k heap
    have hc := dev.code headLane
    have hw := dev.window headLane
    have fit := shift_fits base
    obtain ⟨b₀,p,hu⟩ := branch (R := stable) (M := M) (N := N) hs hc (dest := 621) (g := none)
      rfl rfl
    obtain ⟨b₁,q₁,h₁⟩ := straight (R := stable) (M := M) (N := N) hu hc hw 4 []
      ((joined base work X f.tail).drop 12) rfl
      (Immediate.step (k := Decision.shift base) fit rfl rfl (by live))
    obtain ⟨b₂,q₂,h₂⟩ := straight (R := stable) (M := M) (N := N) h₁ hc hw 5 []
      ((joined base work X f.tail).drop 9) rfl
      (Immediate.step (k := Decision.shift base) fit rfl rfl (by live))
    obtain ⟨b₃,q₃,h₃⟩ := straight (R := stable) (M := M) (N := N) h₂ hc hw 3 []
      ((joined base work X f.tail).drop 7) rfl
      (Immediate.step (k := Decision.shift base) fit rfl rfl (by live))
    obtain ⟨b₄,q₄,h₄⟩ := straight (R := stable) (M := M) (N := N) h₃ hc hw 3 []
      ((joined base work X f.tail).drop 5) rfl
      (Immediate.step (k := Decision.shift base) fit rfl rfl (by live))
    obtain ⟨b₅,q₅,h₅⟩ := straight (R := stable) (M := M) (N := N) h₄ hc hw 3 []
      ((joined base work X f.tail).drop 3) rfl
      (Immediate.step (k := Decision.shift base) fit rfl rfl (by live))
    obtain ⟨b₆,q₆,h₆⟩ := straight (R := stable) (M := M) (N := N) h₅ hc hw 3 []
      ((joined base work X f.tail).drop 1) rfl
      (Immediate.step (k := Decision.shift base) fit rfl rfl (by live))
    obtain ⟨b₇,q₇,h₇⟩ := straight (R := stable) (M := M) (N := N) h₆ hc hw 2 []
      (joined base work X f.tail) rfl
      (Immediate.step (k := Decision.shift base) fit rfl rfl (by live))
    obtain ⟨b,q₈,hb'⟩ := straight (R := stable) (M := M) (N := N) h₇ hc hw 3 []
      (joined base work X f.tail) rfl ⟨congrArg some (zero _),by live⟩
    have q := q₁.before (q₂.before (q₃.before (q₄.before (q₅.before (q₆.before
      (q₇.before q₈))))))
    obtain ⟨c,r,hd⟩ := branch (R := stable) (M := M) (N := N) hb' hc (dest := 651) (g := none)
      rfl rfl
    obtain ⟨d,g,he⟩ := straight (R := stable) (M := M) (N := N) hd hc hw 4
      [u key.addr,u a.row] (tailStart .split a.row f.tail (joined base work X f.tail)) rfl
      ⟨arg,row,by live⟩
    obtain ⟨z,l,hz⟩ := contractRun (W := stable) (M := M) (N := N) hc hw h.radius h.limit rfl he
    refine ⟨z,p.before (q.before (r.before (g.before l))),hz.sub (Live.sub ?_)⟩
    live

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
