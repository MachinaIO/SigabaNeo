import SigabaNeoStd.Lattices.GPU.Runtime.BasisArgs

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

namespace Valid
open Coord

theorem groups (v : Input) : 0 < v.groups := Nat.succ_pos _

theorem pos (h : Valid v) : 0 < v.work :=
  Nat.mul_pos (Nat.mul_pos h.shape.polys (groups v)) h.length

theorem count (v : Input) : v.count = v.work*v.limbs := by
  rw [Input.count,Input.work];ring

theorem limit (h : Valid v) : v.call.work < 2^62 :=
  (Nat.le_mul_of_pos_right v.work h.limbs).trans_lt ((count v).symm.trans_lt h.bound)

theorem i64 (h : Valid v) (hi : i < v.work) : i < B :=
  hi.trans (h.limit.trans (by decide))

theorem fields (h : Valid v) :
    v.limbs < B ∧ v.groups < B ∧ v.length < B ∧ v.start < B ∧ v.width < B := by
  have gp := groups v
  have polys := h.shape.polys
  have a := h.bound.trans (by decide : 2^62 < B)
  rw [count] at a
  have b : v.work < B := h.limit.trans (by decide)
  have c := h.shape.small.2.2.1
  have := h.range
  exact ⟨(Nat.le_mul_of_pos_left _ h.pos).trans_lt a,
    (Nat.le_mul_of_pos_left _ polys).trans_lt
      ((Nat.le_mul_of_pos_right _ h.length).trans_lt b),by omega,by omega,
    by rcases h.width with e|e <;> omega⟩

theorem p (h : Valid v) (hk : k < v.limbs) : 0 < v.p k ∧ v.p k ≤ B := by
  obtain ⟨lo,hi⟩ := h.target k hk
  refine ⟨by omega,hi.trans ?_⟩
  rcases h.width with e|e <;> rw [e]
  decide

theorem row (h : Valid v) (hi : i < v.work) : v.row i < v.s.polys*v.groups := unpack hi h.length

theorem poly (h : Valid v) (i : ℕ) : v.poly i < v.s.polys := Nat.mod_lt _ h.shape.polys

theorem group (h : Valid v) (hi : i < v.work) : v.group i < v.groups := by
  have e := h.row hi
  rw [mul_comm] at e
  exact unpack e h.shape.polys

theorem first (h : Valid v) (hi : i < v.work) : v.first i < v.sources := by
  have u : v.group i ≤ (v.sources-1)/v.chunk := Nat.le_of_lt_succ (h.group hi)
  have b := Nat.mul_le_mul_right v.chunk u
  have f := Nat.div_mul_le_self (v.sources-1) v.chunk
  have := h.sources
  unfold Input.first;omega

theorem size (h : Valid v) (hi : i < v.work) :
    0 < v.size i ∧ v.size i+v.first i ≤ v.sources ∧ v.size i ≤ v.chunk := by
  have := h.first hi
  have := h.chunk
  unfold Input.size;omega

theorem size64 (h : Valid v) (hi : i < v.work) : v.size i < B :=
  (h.size hi).2.2.trans_lt h.chunkLimit

theorem src (h : Valid v) (hi : i < v.work) (hj : j < v.size i) : j+v.first i < v.sources :=
  (Nat.add_lt_add_right hj _).trans_le (h.size hi).2.1

theorem atIndex (h : Valid v) (hi : i < v.work) (hj : j < v.size i) :
    (v.atSource i j).index < v.s.limbs := h.index _ (h.src hi hj)

theorem q (h : Valid v) (hi : i < v.work) (hj : j < v.size i) :
    0 < v.q i j ∧ v.q i j ≤ B := Mixed.moduli h.shape (h.atIndex hi hj)

theorem digit64 (h : Valid v) (hi : i < v.work) (hj : j < v.size i) :
    v.digit i j < B := ((v.stream i).digit_lt (k:=j) (h.q hi hj).1).trans_le (h.q hi hj).2

theorem stream (h : Valid v) (hi : i < v.work) : (v.stream i).Positive (v.size i) :=
  fun _ hj => (h.q hi hj).1

theorem coord (h : Valid v) (i : ℕ) : v.pos i < v.length := Nat.mod_lt _ h.length

theorem base (h : Valid v) (i : ℕ) (hl : l < v.s.limbs) :
    l*v.s.degree+v.baseAt i < v.s.count :=
  Mixed.address (h.poly i) hl (by have := h.coord i;have := h.range;omega)

theorem base64 (h : Valid v) (i : ℕ) : v.baseAt i < B := by
  have b := (h.base i h.shape.limbs).trans (h.shape.bound.trans (by decide : 2^62 < B))
  simpa only [zero_mul,zero_add] using b

theorem dst (h : Valid v) (hi : i < v.work) (hk : k < v.limbs) : v.dst i k < v.count :=
  pack (pack (h.row hi) hk) (h.coord i)

theorem owner (h : Valid v) (u : ℕ) (hu : u < v.call.count) : v.owner u < v.work :=
  pack (unpack (unpack hu h.length) h.limbs) (Nat.mod_lt u h.length)

theorem owner_at (h : Valid v) (i : ℕ) (hk : k < v.limbs) :
    v.owner (v.dst i k) = i ∧ v.col (v.dst i k) = k := by
  rw [Input.owner,Input.col,Input.dst,packedDiv _ (h.coord i),packedDiv _ hk,
    packedMod _ (h.coord i),packedMod _ hk,Input.row,Input.pos,Nat.div_add_mod']
  exact ⟨rfl,rfl⟩

theorem dst_at (h : Valid v) (u : ℕ) : v.dst (v.owner u) (v.col u) = u := by
  rw [Input.dst,Input.row,Input.pos,Input.owner,Input.col,packedDiv _ (Nat.mod_lt _ h.length),
    packedMod _ (Nat.mod_lt _ h.length),Nat.div_add_mod',Nat.div_add_mod']

end Valid


end SigabaNeo.Lattices.GPU.Runtime.Basis
