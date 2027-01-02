import SigabaNeoStd.Lattices.GPU.Runtime.BasisBounds

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

open Coord

theorem scratch_eq (v : Input) (i j : ℕ) :
    v.scratch i j = (v.poly i*v.sources+(v.first i+j))*v.length+v.pos i := by
  unfold Input.scratch Input.buf Storage.slot;ring

theorem fitsBuf (h : Valid v) (hi : i < v.work) (no : v.weighted = false)
    (hj : j < v.size i) : 8*v.scratch i j+8 ≤ v.call.scratch := by
  have b := pack (pack (h.poly i) (h.src hi hj)) (h.coord i)
  rw [add_comm j] at b
  simp only [Input.call,no,Bool.false_eq_true,ite_false,scratch_eq];omega

theorem ownBuf (v : Input) (i : ℕ) (hj : j < v.size i) :
    ∀ l, bytes 3 (8*v.scratch i j) 8 l → v.own i l :=
  fun _ hit => .inr ⟨_,⟨j,hj,rfl⟩,hit⟩

def restore (v : Input) (u : ℕ) :=
  let row := u/v.length
  let poly := row/v.sources
  let group := row%v.sources/v.chunk
  (group*v.s.polys+poly)*v.length+u%v.length

theorem restore_at (h : Valid v) (hi : i < v.work) (hj : j < v.size i) :
    restore v (v.scratch i j) = i := by
  have a : v.first i+j < v.sources := by rw [add_comm];exact h.src hi hj
  have b := hj.trans_le (h.size hi).2.2
  simp only [restore,scratch_eq,packedDiv _ (h.coord i),packedMod _ (h.coord i),
    packedDiv _ a,packedMod _ a]
  rw [Input.first,packedDiv _ b,Input.group,Input.poly,Nat.div_add_mod',Input.row,Input.pos,
    Nat.div_add_mod']

theorem separate (h : Valid v) (i : ℕ) (hi : i < v.work) (j : ℕ) (hj : j < v.work)
    (u : ℕ) (a : v.temp i u) (b : v.temp j u) : i = j := by
  obtain ⟨s,hs,rfl⟩ := a
  obtain ⟨r,hr,e⟩ := b
  rw [← restore_at h hi hs,e,restore_at h hj hr]

theorem ownOut (h : Valid v) (hi : i < v.work) (hk : k < v.limbs) :
    ∀ l, bytes 6 (v.width*v.dst i k) v.width l → v.own i l :=
  fun _ hit => .inl ⟨_,h.dst hi hk,(h.owner_at i hk).1,hit⟩


end SigabaNeo.Lattices.GPU.Runtime.Basis
