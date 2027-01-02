import SigabaNeoStd.Lattices.GPU.Runtime.NttState

namespace SigabaNeo.Lattices.GPU.Runtime.Ntt
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

open Regs Reduction DoubleWord BitOps SigabaNeo.Lattices.NTT
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {p j k m n a y : ℕ} {N : Mem} {s z : Thread}

open IntOp
variable {c : v.BlockId}

def rootBase (A l k : ℕ) := plus A (scaled (plus (plus (low l 3) 10) k) 3)

theorem root_eq (A l k : ℕ) :
    offset (rootBase A l k) 0 = offset A (8*(9+3*l+(1+k))) ∧
    offset (plus (rootBase A l k) (scaled l 3)) 0 = offset A (8*(9+3*l+(1+l+k))) := by
  constructor <;> simp only [rootBase,offset_eq,plus_eq,scaled_eq (by decide : 3 ≤ 64),low_eq,
    base,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod,add_zero,Nat.mod_mod] <;> congr 1 <;> ring

theorem roots (h : Valid v) (p : ℕ) :
    v.args[1+v.field p]? = some (v.root p) ∧
      v.args[1+v.s.limbs+v.field p]? = some (v.scale p) := by
  have b := h.field p
  unfold Input.args Input.root Input.scale
  constructor
  · rw [List.getElem?_append_left (by simp;omega),List.getElem?_append_right (by simp)]
    simp [b]
  · rw [List.getElem?_append_right (by simp;omega)]
    simp only [List.length_append, List.length_ofFn, show ([v.inv.toNat]).length = 1 from rfl,
      Nat.add_sub_cancel_left]
    simp [b]

def selected (v : Input) (L : PtxHeapLayout 1 1) (t : v.call.Id) (p : ℕ) :=
  point 49 ([(51,v.field p),(15,p)] ++ v.common L t)

theorem selectRow (h : Valid v) (d : Device v.call P L code true)
    (hp : p < v.rows) (r : Accesses P.init M R) :
    Through P t R W M (v.nextRow L t p) M (v.copyStart L t p) := by
  refine Through.chain (z:=selected v L t p) (N:=M) ?_ ?_
  · rw [Input.nextRow,ite_eq_left hp]
    have value := congrArg some (mod_eq (hp.trans (h.rows.trans (by decide : 2^62 < B)))
      h.shape.limbs h.shape.small.2.2.2.1)
    refine through (path:=.block 6 [] .stop) (d.code t) ?_
    exact path%[6,rfl,rfl,value,kept% 22]
  have u := Regs.source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have q := u.field args (h.field p) rfl
  have mu := u.pair args (h.field p) rfl
  have raw := roots h p
  have addr := root_eq L.paramsAddr v.s.limbs (v.field p)
  have root := move (u.arg args raw.1 (Nat.mod_lt _ (by decide))) addr.1
  have scale := move (u.arg args raw.2 (Nat.mod_lt _ (by decide))) addr.2
  have pos : p*v.n < B := by
    have a := (h.index hp h.shape.degree).trans h.shape.bound
    unfold Input.index at a;omega
  have start := congrArg some ((low_eq ..).trans (Nat.mod_eq_of_lt pos))
  refine through (path:=
    .block 19 [.load (v.q p%B),.load ((Wide.mu (v.q p)).1),.load ((Wide.mu (v.q p)).2),.load (v.root p),.load (v.scale p)]
    .stop) (d.code t) ?_
  exact path%[3,q,6,mu.1,mu.2,3,root,2,scale,rfl,rfl,rfl,rfl,rfl,start,kept% 26]

theorem rowNext (h : Valid v) (d : Device v.call P L code true) (hp : p < v.rows) :
    Through P t R W M (v.tailRow L t p) M (v.nextRow L t (p+v.call.blocks)) := by
  have e : plus p v.call.blocks = p+v.call.blocks := by
    rw [plus_eq,Nat.mod_eq_of_lt (by have := h.rows;have := v.call.blocks_lt;unfold base;omega)]
  have b : p+v.call.blocks < B := by have := h.rows;have := v.call.blocks_lt;omega
  have cmp : IntOp.taken (ltU 64 (plus p v.call.blocks) v.rows) =
      decide (p+v.call.blocks < v.rows) := by
    rw [e,lt_branch b (h.rows.trans (by decide))]
  rw [Input.nextRow];split
  · rename_i yes
    have take := congrArg some (cmp.trans (decide_eq_true yes))
    refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
    exact path%[2,take,rfl,rfl,congrArg some e,kept% 21]
  · rename_i no
    have take := congrArg some (cmp.trans (decide_eq_false no))
    refine through (path:=.block 2 [] (.branch false .exit)) (d.code t) ?_
    exact path%[2,take,rfl,rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Runtime.Ntt
