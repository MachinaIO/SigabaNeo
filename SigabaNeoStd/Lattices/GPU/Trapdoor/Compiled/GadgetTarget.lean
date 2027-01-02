import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBoot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFetch

/-! # The target coefficient, destination column and first online word -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000


namespace Plan
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}

def slotOffset (p : Plan) (k : ℕ) :=
  ((((p.s.n*extend p.idx)%2^64+extend k)%2^64) <<< 3)%2^64

def endpointCode (p : Plan) (k : ℕ) :=
  let r := (extend ((p.digits*p.idx)%2^32)+p.s.m)%2^64
  (p.addr.out+(((((r*p.s.n)%2^64+extend k)%2^64) <<< 3)%2^64))%2^64

def beginningCode (p : Plan) (k : ℕ) :=
  (((p.limit*extend p.idx)%2^64*p.s.n)%2^64+extend k)%2^64

theorem Valid.slotOffset_eq (h : p.Valid) (hk : k < p.s.n)
    (lt : 8*p.slot k < 2^64) : p.slotOffset k = 8*p.slot k := by
  have hi : p.idx < 2^32 := by have := h.shape.towers;have := h.index;omega
  have hn : k < 2^32 := by have := h.shape.n_le;omega
  unfold slotOffset
  unfold slot at lt ⊢
  rw [extend_eq hi,extend_eq hn,Nat.mul_comm p.s.n,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega),Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Valid.endpoint_eq (h : p.Valid) (hk : k < p.s.n)
    (lt : p.dest k < 2^64) : p.endpointCode k = p.dest k := by
  have hf : p.idx*p.digits < 2^32 := by
    have := h.first_fits
    have := h.shape.width_le
    unfold first at *
    omega
  have hn : k < 2^32 := by have := h.shape.n_le;omega
  have lm : p.idx*p.digits+p.s.m < 2^64 := by have := h.shape.m_range;omega
  simp only [dest,Plan.index,first,Nat.add_zero] at lt ⊢
  unfold endpointCode
  rw [Nat.mul_comm p.digits,Nat.mod_eq_of_lt hf,extend_eq hf,extend_eq hn,
    Nat.mod_eq_of_lt lm,Nat.add_comm _ p.s.m,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega),Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem Valid.beginning_eq (h : p.Valid) (hk : k < p.s.n) :
    p.beginningCode k = p.start k := by
  have hi : p.idx < 2^32 := by have := h.shape.towers;have := h.index;omega
  have hn : k < 2^32 := by have := h.shape.n_le;omega
  have sub : p.idx*p.limit*p.s.n ≤ p.s.onlineWords := by
    rw [Nat.mul_comm _ p.s.n,onlineWords,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h.index.le)
  have lt : p.idx*p.limit < 2^64 := by
    have := Nat.mul_le_mul (le_trans h.index.le h.shape.towers.2) h.budget.le
    omega
  have := tape_bound h
  unfold beginningCode start
  rw [extend_eq hi,extend_eq hn,Nat.mul_comm p.limit,Nat.mod_eq_of_lt lt,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

def payload (p : Plan) (k i x : ℕ) : Bindings :=
  [(4,p.prime),(7,p.md.mu%2^64),(9,p.length),(10,p.s.power p.md),
   (11,p.s.liftHalf p.md),(12,p.s.norm p.md%2^64),(13,p.s.norm p.md/2^64),(19,p.md.mu/2^64),
   (22,k%8*8+i),(30,p.addr.coins),(47,p.limit),(50,p.start k),(51,x)] ++ p.outputRegs k i

def target (p : Plan) (k i x : ℕ) := point 47
  ((52,geU 64 x p.prime)::(53,1)::(35,8*p.slot k)::(14,p.addr.draw)::p.payload k i x)

theorem fetchTarget (f : Source p heap tape (p.prog heap).init) (hu : members k u)
    (hk : k < p.s.n) (data : Word.At (p.prog heap).init 8 (0+8*p.slot k) 8 x) :
    let P := p.prog heap
    Through P u p.common W P.init (p.header k (lane u)) P.init (p.target k (lane u) x) := by
  have h := f.valid
  have go := (gate h hu).trans (decide_eq_false (not_le.mpr hk))
  have args := arguments h f.placed f.regions u
  have allow : ∀ l, Word.Param l → p.common l := fun _ l => .inl l
  have lt := f.regions.target.lt f.placed (by decide) (h.slot_lt hk)
  have offset := h.slotOffset_eq hk (by omega)
  have endpoint := h.endpoint_eq hk
    (f.regions.output.lt f.placed (by decide) (h.tile hk h.digits.1).2)
  have beginning := h.beginning_eq hk
  have val : Load ((p.prog heap).env u) p.common (p.prog heap).init (.sp .global) 8
      (disp ((p.addr.target+p.slotOffset k)%2^64)) x := by
    rw [offset,Nat.mod_eq_of_lt lt,disp_eq lt]
    exact data.load (f.regions.target.locate f.adm ordinary u.1 u.2 (by decide)
      (h.slot_lt hk)) (by rintro _ ⟨_,_,rfl⟩;exact .inr (.inr (.inr ⟨_,rfl⟩)))
  refine through (C:=gadget_kernel.body)
    (path:=.branch false
        (.block 25 [.load p.s.m,
          .load p.s.digits,
          .load p.s.gadgetWords,
          .load x] .stop)) rfl ?_
  exact path%[congrArg some go,8,Word.load_param args.m allow [],Word.load_param args.digits allow [],8,
    Word.load_param args.budget allow [],3,val,2,rfl,rfl,rfl,rfl,congrArg some offset,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,congrArg some beginning,rfl,rfl,rfl,rfl,rfl,congrArg some endpoint,rfl,rfl,rfl,
    True.intro]

theorem invalid (h : p.Valid) (hx : x < 2^64) (bad : p.prime ≤ x) (i : ℕ) :
    Through (p.prog heap) u R W M (p.target k i x) M (p.returnPoint k i 1 1) := by
  have wrong : geU 64 x p.prime = 1 := by rw [geU_eq hx h.prime.2,decide_eq_true bad];rfl
  have go : taken (geU 64 x p.prime) = true := by rw [wrong];rfl
  refine through (C:=gadget_kernel.body)
    (path:=.branch true .stop) rfl ?_
  exact path%[congrArg some go,rfl,rfl,congrArg some wrong,kept% 9]

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
