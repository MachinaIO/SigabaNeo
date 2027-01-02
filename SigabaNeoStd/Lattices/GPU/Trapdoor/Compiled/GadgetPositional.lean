import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStep

/-! # Signed lift, positional subtraction and both radix division widths -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape DoubleWord

set_option maxRecDepth 65536
set_option maxHeartbeats 7200000


namespace Stage
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


variable {d : Digit}

theorem Valid.liftHeight (h : b.Valid) (e : b.i = p.extras) (hx : x < 2^64) :
    DoubleWord.sum (timesWord (x,signedRight x 63) p.prime) (b.v,0) =
      limbs (b.next x).height := by
  have a : product x p.prime < 2^128 := Nat.mod_lt _ (by decide)
  have v := h.v
  rw [signed_times hx h.plan.prime.2,scalar_pair v]
  change DoubleWord.sum (limbs (product x p.prime)) (limbs b.v) = _
  rw [sum_eq a (v.trans (by decide)),next,ite_eq_right (not_lt.mpr e.ge),ite_eq_left e]
  rfl

theorem Valid.lifting (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u)
    (e : b.i = p.extras) (hd : d.value < 2^64) (i : ℕ) :
    Through (p.prog heap) u blank blank M (b.extracted 3295 d i) M
      (b.advanced d.value d.pos i) := by
  have ht := h.liftHeight e hd
  obtain ⟨w,n⟩ := h.noDrop e.le d.value
  have other : (b.next d.value).scale = b.scale ∧ (b.next d.value).v = b.v := by
    rw [next,ite_eq_right (not_lt.mpr e.ge),ite_eq_left e];exact ⟨rfl,rfl⟩
  simp only [advanced,w,n,other.1,other.2]
  refine through (path:=.block 16 [] (.branch true .stop)) hc ?_
  exact path%[16,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some (congrArg Prod.fst ht),
    congrArg some (congrArg Prod.snd ht),kept% 34]

theorem Valid.removeDigit (h : b.Valid) (e : p.extras < b.i) (hx : x < 2^64) :
    diff (limbs b.height) (timesWord (x,signedRight x 63) b.weight) =
      limbs (b.next x).height := by
  have v : product x b.weight < 2^128 := Nat.mod_lt _ (by decide)
  rw [signed_times hx h.weight_lt]
  change diff (limbs b.height) (limbs (product x b.weight)) = _
  rw [diff_wrap h.height v,next,ite_eq_right (not_lt.mpr e.le),ite_eq_right e.ne']
  rfl

theorem Valid.positional (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u)
    (e : p.extras < b.i) (hd : d.value < 2^64) (i : ℕ) :
    Through (p.prog heap) u blank blank M (b.extracted 3267 d i) M
      (b.advanced d.value d.pos i) := by
  have ht := h.removeDigit e hd
  obtain ⟨w,n⟩ := h.drop e d.value
  have other : (b.next d.value).scale = b.scale ∧ (b.next d.value).v = b.v := by
    rw [next,ite_eq_right (not_lt.mpr e.le),ite_eq_right e.ne'];exact ⟨rfl,rfl⟩
  simp only [advanced,n,other.1,other.2]
  have branch := highWord_test h.weight_lt
  have base := h.plan.shape.base
  have pos : 0 < p.s.base := by omega
  by_cases narrow : b.weight < 2^32
  · rw [decide_eq_true narrow] at branch
    have div := (div32_eq narrow base.2).trans w
    refine through (path:=.block 19 [] (.branch true (.block 6 [] (.branch true .stop)))) hc ?_
    exact path%[19,congrArg some branch,2,exact_div32 _ pos base.2,3,rfl,rfl,rfl,
      rfl,congrArg some div,rfl,rfl,congrArg some (congrArg Prod.fst ht),
      congrArg some (congrArg Prod.snd ht),kept% 34]
  · rw [decide_eq_false narrow] at branch
    have hb := base.2.trans (by decide : 2^32 < 2^64)
    have div := (quot_eq h.weight_lt hb).trans w
    refine through (path:=.block 19 [] (.branch false (.block 3 [] (.branch true .stop)))) hc ?_
    exact path%[19,congrArg some branch,exact_div _ _ pos hb,2,rfl,rfl,rfl,
      rfl,congrArg some div,rfl,rfl,congrArg some (congrArg Prod.fst ht),
      congrArg some (congrArg Prod.snd ht),kept% 34]
end Stage


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
