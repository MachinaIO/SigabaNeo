import SigabaNeoStd.Lattices.GPU.Runtime.BasisPosition

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5600000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

def Input.slotAt (v : Input) (L : PtxHeapLayout 1 1) (i j : ℕ) :=
  plus (v.workPtr L i) (scaled (low j v.length) 3)

theorem bufAt (v : Input) (L : PtxHeapLayout 1 1) (i j : ℕ) (no : v.weighted = false) :
    offset (v.slotAt L i j) 0 = IntOp.ptr L.scratchAddr (v.scratch i j) 3 := by
  rw [Input.slotAt,Input.workPtr,ite_eq_right (by simp [no]),shifted,Regs.ptr_eq,Regs.ptr_eq]
  simp only [Input.bufPtr,Input.scratch,Storage.slot,plus_eq,low_eq,scaled_eq (by decide : 3 ≤ 64),
    base,Nat.mod_add_mod,Nat.add_mod_mod]
  rw [← Nat.add_mod_mod (L.scratchAddr+_),Nat.mod_mul_mod,Nat.add_mod_mod]
  congr 1;ring

theorem savedLoad (h : Valid v) (d : Device v.call P L code) (t : v.call.Id)
    (hi : i < v.work) (no : v.weighted = false) (old : v.saved i n M)
    (hn : n ≤ v.size i) (hj : j < n) :
    Load (P.env t) (v.access i) M (.sp .global) 8 (offset (v.slotAt L i j) 0) (v.digit i j) :=
  Storage.load (d.io t) (fitsBuf h hi no (hj.trans_le hn))
    (fun l w => .inr (ownBuf v i (hj.trans_le hn) l w)) (old j hj) (bufAt v L i j no)

theorem decLoad (h : Valid v) (d : Device v.call P L code) (t : v.call.Id)
    (hi : i < v.work) (no : v.weighted = false) (old : v.saved i n M)
    (hn : n ≤ v.size i) (hj : j < n) :
    Load (P.env t) (v.access i) M (.sp .global) 8 (offset (v.slotAt L i (plus (j+1) (B-1))) 0)
      (v.digit i j) := by
  rw [dec (lt_of_le_of_lt (Nat.le_trans hj hn) (h.size64 hi))]
  exact savedLoad h d t hi no old hn hj

theorem decIndex {e : Env Reg Loc} (h : Valid v) (s : Source v.call L e M R) (hi : i < v.work)
    (hj : j < v.size i) :
    Load e R M (.sp .global) 8
      (offset (Mixed.slot L.paramsAddr (v.origin i) (plus (j+1) (B-1))) 0)
      (v.atSource i j).index := by
  rw [dec (lt_of_le_of_lt hj (h.size64 hi))]
  exact sourceLoad (l:=0) h s hi hj (by decide)

theorem prevBuf (v : Input) (L : PtxHeapLayout 1 1) (i j : ℕ) :
    plus (v.slotAt L i (j+1)) (neg64 (scaled v.length 3)) = v.slotAt L i j := by
  have neg (x : ℕ) : neg64 x = (B-x%B)%B := by
    change ofInt 64 (-(x:ℤ)) = _
    unfold ofInt;omega
  simp only [Input.slotAt,plus_eq,low_eq,scaled_eq (by decide : 3 ≤ 64),neg,
    base,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod,Nat.mod_mod,Nat.succ_mul]
  omega

theorem colStart (v : Input) (p i j : ℕ) :
    plus (plus p 144) (low (plus (plus v.s.limbs (v.first i)) (j+1)) 24) =
      Mixed.slot p (v.origin i) j := by
  simp only [Mixed.slot,Input.origin,Input.sourceOrigin,low_eq,plus_eq,scaled_eq (by decide : 3 ≤ 64),
    base,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  congr 1;ring


end SigabaNeo.Lattices.GPU.Runtime.Basis
