import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCells
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPositional
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetExtra

/-! # Leader stores for the positional and extra digits -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plan Octet

set_option maxRecDepth 65536
set_option maxHeartbeats 8100000

variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


theorem Plan.nonzero (hi : i < 8) :
    taken (bit (Cmp.ne.on 32 true i 0)) = decide (i ≠ 0) := by
  rw [taken_bit,decide_not]
  exact congrArg not (Bool.eq_iff_iff.mpr ((signed32 (hi.trans (by decide))
    (by decide : 0 < 2^32)).trans decide_eq_true_iff.symm))

theorem Plan.nonlead (k : ℕ) (hi : i < 8) :
    taken (bit (Cmp.ne.on 32 true (((k%8*8+i) &&& 7)%2^32) 0)) = decide (i ≠ 0) := by
  have eq : ((k%8*8+i) &&& 7)%2^32 = i := by
    rw [show (7:ℕ) = 2^3-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [eq,nonzero hi]

namespace Stage
variable {d : Digit}

def afterStore (b : Stage p) := if p.extras < b.i then 3267 else 3320

theorem Valid.slot_eq (h : b.Valid) (e : p.extras < b.i) :
    extend (AluOp.apply (.sub 32) [p.digits,b.i]) = b.place := by
  have := h.plan.digits
  have := h.stage
  rw [wrap_sub _ _ (by omega),extend_eq (Nat.mod_lt _ (by decide)),place,
    ite_eq_right (not_lt.mpr e.le)]
  omega

theorem Valid.extra_eq (h : b.Valid) (e : b.i < p.extras) :
    extend ((b.i+p.length)%2^32) = b.place := by
  have := h.plan.digits
  have := h.plan.count
  have := h.stage
  rw [extend_eq (Nat.mod_lt _ (by decide)),place,ite_eq_left e]
  omega

theorem Valid.store (h : b.Valid) (f : Source p heap tape M) (u : p.Id)
    (e : b.i ≠ p.extras) (hd : d.value < 2^64) :
    Moves (p.prog heap) u blank (p.made b.row b.place u) M (p.put M b.row b.place d.value)
      (b.extracted b.route d (lane u)) (b.extracted b.afterStore d (lane u)) := by
  have hc : Screen.At .gadget (p.prog heap) u := rfl
  have br := Plan.nonzero (lane_lt u)
  by_cases follower : lane u ≠ 0
  · have skip (l : Loc) : blank l ↔ p.made b.row b.place u l :=
      ⟨False.elim,fun w => follower w.1⟩
    have yes := br.trans (decide_eq_true follower)
    by_cases late : p.extras < b.i
    · rw [route,afterStore,ite_eq_left late,ite_eq_left late]
      refine moves (path:=.read (.block 1 [] (.branch true .stop)) .stop) hc skip ?_
      exact path%[1,congrArg some yes,rfl,rfl,kept% 44]
    · rw [route,afterStore,ite_eq_right late,ite_eq_right late,ite_eq_right e]
      refine moves (path:=.read (.block 1 [] (.branch true .stop)) .stop) hc skip ?_
      exact path%[1,congrArg some yes,rfl,rfl,kept% 44]
  have lead := not_not.mp follower
  have no := br.trans (decide_eq_false follower)
  have dst := p.stored hd M b.row b.place
  have owns (l : Loc) : p.column b.row b.place l ∨ blank l ↔ p.made b.row b.place u l :=
    ⟨fun o => ⟨lead,o.elim id False.elim⟩,fun o => .inl o.2⟩
  have lt := h.place_lt e
  by_cases late : p.extras < b.i
  · rw [route,afterStore,ite_eq_left late,ite_eq_left late]
    have put := Plan.write f u h.row lt (Plan.destination f h.row lt (h.slot_eq late)) dst
    refine moves (path:=.read (.block 1 [] (.branch false (.block 5 [] .stop)))
      (.send (p.column b.row b.place) false .stop)) hc owns ?_
    exact path%[1,congrArg some no,5,rfl,put,True.intro,rfl,kept% 44]
  · rw [route,afterStore,ite_eq_right late,ite_eq_right late,ite_eq_right e]
    have put := Plan.write f u h.row lt
      (Plan.destination f h.row lt (h.extra_eq (by omega))) dst
    refine moves (path:=.read (.block 1 [] (.branch false (.block 5 [] .stop)))
      (.send (p.column b.row b.place) false .stop)) hc owns ?_
    exact path%[1,congrArg some no,5,rfl,put,True.intro,rfl,kept% 44]

theorem Valid.update (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u)
    (e : b.i ≠ p.extras) (hd : d.value < 2^64) (i : ℕ) :
    Through (p.prog heap) u blank blank M (b.extracted b.afterStore d i) M
      (b.resume d.value d.pos i) := by
  refine Through.chain ?_ (h.resume hc d.value d.pos i)
  unfold afterStore
  split
  next hi => exact h.positional hc hi hd i
  next hi => exact h.extra hc (by omega) hd i

end Stage

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
