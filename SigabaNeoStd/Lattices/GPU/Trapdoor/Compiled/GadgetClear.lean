import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReport

/-! # Clearing all partially published digits before a failed proposal returns -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Stride

set_option maxRecDepth 49000
set_option maxHeartbeats 6200000


namespace Plan
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}

def columns (p : Plan) (k : ℕ) (l : Loc) := ∃ j < p.digits, p.column k j l

noncomputable def cleared (p : Plan) (M : Mem) (k : ℕ) : Mem := by
  classical
  exact fun l => if p.columns k l then .num 0 else M l

theorem cleared_outside (h : ¬p.columns k l) : M l = p.cleared M k l := by
  classical
  simp [cleared,h]

theorem stable.cleared (p : Plan) (M : Mem) (k : ℕ) : p.stable M (p.cleared M k) :=
  fun _ a => cleared_outside (fun ⟨_,_,w⟩ => apart w a)

theorem zeroed (p : Plan) (M : Mem) (k : ℕ) :
    p.blockAt (p.cleared M k) k (fun _ => 0) := by
  intro j hj
  refine ⟨show 0 < 2^64 by decide,fun i hi => ?_⟩
  have written : p.columns k (.heap 6 (8*p.index k j+i)) := ⟨j,hj,i,hi,rfl⟩
  simp only [cleared,ite_eq_left written,bits,Nat.zero_div,Nat.zero_mod]

def clearAt (p : Plan) (k j : ℕ) :=
  if j < p.digits then point 113
    ((113,p.addr.out+8*p.index k j)::(112,j)::(111,8*p.s.n)::(80,p.digits)::p.outputRegs k 0)
  else p.accumulated k 119

theorem nonempty (h : p.Valid) : isZero32 p.digits = false := by
  have := h.digits
  rw [isZero32_eq (by omega),decide_eq_false (by omega)]

theorem prepareClear (h : p.Valid) (hc : Screen.At .gadget (p.prog heap) u) (k : ℕ) :
    Through (p.prog heap) u blank blank M (p.accumulated k 108) M (p.clearAt k 0) := by
  rw [clearAt,ite_eq_left h.digits.1]
  refine through (path:=.block 1 [] (.branch false
        (.block 3 [] .stop))) hc ?_
  exact path%[1,congrArg some (nonempty h),3,rfl,rfl,rfl,rfl,congrArg some (step_eq h),kept% 9]

theorem nextOut (f : Source p heap tape M) (hk : k < p.s.n) (hj : j+1 < p.digits) :
    (p.addr.out+8*p.index k j+8*p.s.n)%2^64 = p.addr.out+8*p.index k (j+1) := by
  have lt := f.regions.output.lt f.placed (by decide) (f.valid.tile hk hj).2
  rw [index_step,Nat.succ_mul j p.s.n] at lt
  rw [index_step,index_step p k (j+1),Nat.succ_mul j p.s.n,Nat.mod_eq_of_lt (by omega)]
  omega

theorem countStep (h : p.Valid) (hj : j < p.digits) : (j+1)%2^32 = j+1 := by
  have := h.digits
  exact Nat.mod_eq_of_lt (by omega)

theorem repeatTest (h : p.Valid) (hj : j < p.digits) :
    taken (ltU 32 ((j+1)%2^32) p.digits) = decide (j+1 < p.digits) := by
  have := h.digits
  rw [countStep h hj,lt_branch (by omega) (by omega)]

theorem clearOne (f : Source p heap tape M) (hc : Screen.At .gadget (p.prog heap) u)
    (hk : k < p.s.n) (hj : j < p.digits) :
    Moves (p.prog heap) u blank (p.column k j) M (p.cleared M k)
      (p.clearAt k j) (p.clearAt k (j+1)) := by
  have store := write f u hk hj rfl (zeroed p M k j hj)
  have out (l : Loc) : p.column k j l ∨ blank l ↔ p.column k j l := by simp only [blank,or_false]
  have test := repeatTest f.valid hj
  rw [clearAt,ite_eq_left hj,clearAt]
  by_cases more : j+1 < p.digits
  · rw [ite_eq_left more]
    have yes := test.trans (decide_eq_true more)
    have step := countStep f.valid hj
    have addr := nextOut f hk more
    refine moves (path:=.read
            (.block 1 [] .stop)
          (.send (p.column k j) false (.read
            (.block 3 [] (.branch true .stop)) .stop))) hc out ?_
    exact path%[1,rfl,store,True.intro,3,congrArg some yes,rfl,rfl,congrArg some addr,congrArg some step,kept% 10]
  rw [ite_eq_right more]
  have no := test.trans (decide_eq_false more)
  refine moves (path:=.read
        (.block 1 [] .stop)
      (.send (p.column k j) false (.read
        (.block 3 [] (.branch false .stop)) .stop))) hc out ?_
  exact path%[1,rfl,store,True.intro,3,congrArg some no,rfl,rfl,kept% 9]

theorem clear (f : Source p heap tape M) (hk : k < p.s.n) (u : p.Id)
    (hs : Live s (p.accumulated k 108)) :
    ∃ z, Lane (p.prog heap) u blank M (p.cleared M k) s z (p.columns k) ∧
      Live z (p.accumulated k 119) := by
  have hc : Screen.At .gadget (p.prog heap) u := rfl
  obtain ⟨a,l,ha⟩ := (prepareClear (M:=M) f.valid hc k).receive hs (p.cleared M k)
  have d : Independent p.digits blank (fun _ => blank) (p.column k) := by
    refine ⟨fun _ _ _ _ h => h.elim,?_⟩
    rintro i _ j _ l a (b|b)
    · exact b.elim
    exact (adjacent hk hk a b).2
  have one : 0 < 1 := by decide
  obtain ⟨z,r,hz⟩ := d.loop one (fun j z => Live z (p.clearAt k j))
    (fun z => Live z (p.accumulated k 119))
    (fun j hj a hv => (clearOne f hc hk hj).read (fun _ e => e.elim) a hv)
    (fun j hj _ hv => by rwa [clearAt,ite_eq_right (not_lt.mpr hj)] at hv) ha
  have sub : ∀ l, reads blank (fun _ => blank) p.digits 1 0 l → blank l :=
    by rintro l (h|⟨_,_,h⟩) <;> exact h
  have eq : stripe (p.column k) p.digits 1 0 = p.columns k := by
    funext l;simp only [stripe,columns,Nat.one_mul,Nat.zero_add]
  rw [eq] at r
  exact ⟨z,l.before (r.read sub),hz⟩

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
