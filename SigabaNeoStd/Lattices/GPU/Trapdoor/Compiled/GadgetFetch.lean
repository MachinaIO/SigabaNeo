import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetArguments

/-! # Bounds and loads for one batch of eight proposals -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 49152
set_option maxHeartbeats 6500000


structure Source (p : Plan) (heap : List Alloc) (tape : WordTape) (M : Mem) : Prop where
  valid : p.Valid
  placed : Placed heap
  regions : p.Regions heap
  adm : (p.call heap).Admits gadget_kernel
  args : ∀ l, Word.Param l → (p.prog heap).init l = M l
  words : ArrayAt M 4 0 8 p.s.onlineWords (fun j => (tape j).val)

variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


def addr (p : Plan) (k j : ℕ) :=
  ptr p.addr.coins ((j*p.s.n%2^64+p.start k)%2^64) 3

theorem Source.read (f : Source p heap tape M) (u : p.Id) (hk : k < p.s.n)
    (e : x = j) (lt : j < p.limit) :
    Load ((p.prog heap).env u) p.common M (.sp .global) 8 (addr p k x)
      (tape (p.localWord k j)).val := by
  have hi := f.valid.tape_lt hk lt
  have l := f.regions.tape.lt f.placed (by decide) hi
  have eq : addr p k x = p.addr.coins+8*p.localWord k j := by
    have le : j*p.s.n ≤ p.localWord k j := Nat.le_add_right _ _
    rw [addr,e,Nat.mod_eq_of_lt (show j*p.s.n < 2^64 by omega),
      Nat.mod_eq_of_lt (show j*p.s.n+p.start k < 2^64 by unfold Plan.localWord at l;omega)]
    exact ptr_eq l
  rw [eq]
  exact (f.words _ hi).load (f.regions.tape.locate f.adm Plan.ordinary u.1 u.2
    (by decide) hi) (by rintro l ⟨i,_,rfl⟩;exact .inr (.inr (.inl ⟨_,rfl⟩)))

namespace Draw

def nextWord (a : Draw p) (pos i : ℕ) :=
  (pos+extend ((narrow a.pace*i)%2^32))%2^64
def past (a : Draw p) (pos i : ℕ) :=
  AluOp.apply (.setp .gt 64 false) [((a.nextWord pos i)+a.pace)%2^64,p.limit]

theorem Valid.next_eq (h : a.Valid) (hp : pos ≤ p.limit) (hi : i < 8) :
    a.nextWord pos i = a.index pos i := by
  have l := h.index_lt hp (by omega : i ≤ 8)
  have m : a.pace*i < 2^32 := by rcases h.pace_eq with e|e <;> rw [e] <;> omega
  rw [nextWord,narrow_eq (by rcases h.pace_eq with e|e <;> omega),
    Nat.mod_eq_of_lt m,extend_eq m]
  exact Nat.mod_eq_of_lt (show a.index pos i < 2^64 by omega)

theorem Valid.past_eq (h : a.Valid) (hp : pos ≤ p.limit) (hi : i < 8) :
    a.past pos i = bit (decide (¬a.fits pos i)) := by
  have l := h.index_lt hp (by omega : i ≤ 8)
  have b := h.state.plan.budget
  have := h.pace_eq
  have n : a.index pos i+a.pace < 2^64 := by omega
  rw [past,h.next_eq hp hi,Nat.mod_eq_of_lt n]
  simp only [bit,AluOp.apply,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
    Nat.mod_eq_of_lt n,Nat.mod_eq_of_lt (show p.limit < 2^64 by omega),Int.ofNat_lt,
    fits,not_le]

theorem Valid.skip_eq (h : a.Valid) (hp : pos ≤ p.limit) (hi : i < 8) :
    taken (either (ltU 64 a.state.half 2097153) (a.past pos i)) =
      decide (¬(a.fits pos i ∧ a.pace = 2)) := by
  rw [h.past_eq hp hi,ltU_eq h.state.half_lt (by decide),either_eq,taken_bit]
  unfold pace Stage.step stepWords
  split <;> simp only [and_true,decide_not] <;> rw [Bool.eq_iff_iff] <;> simp <;> omega

theorem Valid.fetch (h : a.Valid) (f : Source p heap a.tape M) (u : p.Id)
    (hp : pos ≤ p.limit) (hi : i < 8) :
    Through (p.prog heap) u p.common blank M (a.start pos i) M
      (a.words pos i (a.first pos i) (a.extra pos i)) := by
  have hc : ((p.prog heap).env u).code = gadget_kernel.body := rfl
  have test := congrArg IntOp.taken (h.past_eq hp hi)
  rw [taken_bit] at test
  have last := h.skip_eq hp hi
  by_cases enough : a.fits pos i
  · rw [decide_eq_false (not_not.mpr enough)] at test
    have step := h.pace_eq
    have le : a.index pos i+a.pace ≤ p.limit := enough
    have e := h.next_eq hp hi
    have r := f.read u h.state.row e (by omega)
    rw [first,ite_eq_left enough]
    by_cases full : a.pace = 2
    · have e' : (a.nextWord pos i+1)%2^64 = a.index pos i+1 := by
        rw [e]; have := h.state.plan.budget; exact Nat.mod_eq_of_lt (by omega)
      have b := f.read u h.state.row e' (by omega)
      rw [extra,ite_eq_left ⟨enough,full⟩]
      rw [decide_eq_false (not_not.mpr ⟨enough,full⟩)] at last
      refine through (path:=.block 8 [] (.branch false
        (.block 7 [.load (a.word (a.index pos i))] (.branch false
        (.block 6 [.load (a.word (a.index pos i+1))] .stop))))) hc ?_
      exact path%[8,congrArg some test,4,r,2,congrArg some last,5,b,rfl,rfl,rfl,rfl,kept% 55]
    · have no : ¬(a.fits pos i ∧ a.pace = 2) := fun t => full t.2
      rw [extra,ite_eq_right no]
      rw [decide_eq_true no] at last
      refine through (path:=.block 8 [] (.branch false
        (.block 7 [.load (a.word (a.index pos i))] (.branch true .stop)))) hc ?_
      exact path%[8,congrArg some test,4,r,2,congrArg some last,rfl,rfl,rfl,rfl,kept% 55]
  · have no : ¬(a.fits pos i ∧ a.pace = 2) := fun t => enough t.1
    rw [first,ite_eq_right enough,extra,ite_eq_right no]
    rw [decide_eq_true enough] at test
    rw [decide_eq_true no] at last
    refine through (path:=.block 8 [] (.branch true
      (.block 2 [] (.branch true .stop)))) hc ?_
    exact path%[8,congrArg some test,2,congrArg some last,rfl,rfl,rfl,rfl,kept% 55]
end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
