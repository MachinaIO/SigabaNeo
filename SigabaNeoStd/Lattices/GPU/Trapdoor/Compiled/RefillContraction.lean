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
variable {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request}
    {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

open DecisionFirst (externalByte word_small word_nat)
variable {X : ℕ}

open Bounds.Stack (field image left words)
set_option maxRecDepth 32000

def rest (X : ℕ) : Bounds.Rest :=
  ⟨1572928,1572952,1572976,u (Fixed.word X 0),u (Fixed.word X 1),u (Fixed.word X 10)⟩

theorem Input.contract (h : Input key draw work k heap f a)
    (hm : Intact key draw work k heap M) (hs : Abs s 558 (readTail work X f.tail)) :
    let P := machine key draw work k heap
    ∃ z, Lane P headLane stable M N s z blank ∧
      Abs z 879 (Bounds.incoming (operand X) (Trapdoor.contract f.tail a.row) (rest X)) := by
  intro P
  have dev := layout key draw work k heap
  have hc := dev.code headLane
  have hw := dev.window headLane
  obtain ⟨b₀,p,hu⟩ := branch (R := stable) (M := M) (N := N) hs hc (dest := 573) (g := none) rfl rfl
  have flag : ((0:UInt64) &&& gt (Fixed.word X 9) 63) &&& 1 = 0 := by simp
  obtain ⟨b,q,hb⟩ := straight (R := stable) (M := M) (N := N) hu hc hw 3 []
    (readTail work X f.tail) rfl ⟨congrArg some flag,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨c,r,hd⟩ := branch (R := stable) (M := M) (N := N) hb hc (dest := 580) (g := none) rfl rfl
  have arg := (h.param headLane (i := 0) (by decide)).transport (S := stable) (fun _ => id) hm
  obtain ⟨d,g,he⟩ := straight (R := stable) (M := M) (N := N) hd hc hw 4
    [u key.addr,u a.row] (tailStart a.row f.tail (arrived work X)) rfl
    ⟨arg,h.row hm,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨z,l,hz⟩ := contractRun (W := stable) (M := M) (N := N) hc hw h.radius h.limit rfl he
  refine ⟨z,p.before (q.before (r.before (g.before l))),hz.sub (Live.sub ?_)⟩
  unfold Bounds.incoming
  simp only [operand_word X (i := 0) (by decide),
    operand_word X (i := 1) (by decide),
    operand_word X (i := 2) (by decide),
    operand_word X (i := 3) (by decide),
    operand_word X (i := 4) (by decide),
    operand_word X (i := 5) (by decide),
    operand_word X (i := 6) (by decide),
    operand_word X (i := 7) (by decide)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
