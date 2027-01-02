import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttFrame

/-! # The per-CTA row and limb address at transform entry -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


theorem paramShift {a z : ℕ} {o : ℤ} (eq : (a:ℤ)+o = z) (lt : z < 2^64) :
    ofInt 64 (↑a+o) = z := by rw [eq,asNat,Nat.mod_eq_of_lt lt]

theorem argOK (l : Loc) (a : Word.Param l) : d.readOnly b l := .inl a

def firstParams (b : Plan) (t : b.Lanes) :=
  point 12 [(2,t.2),(3,256),(4,b.inv.toNat),(5,262144),(6,b.n),(10,b.number t.1),
    (11,b.z t.1),(13,b.recBase t.1),(14,b.recBase t.1+768)]

theorem headOne (u : Setup b d heap t.1) :
    let P := b.prog heap
    Through P t (d.readOnly b) blank P.init (P.env t).start P.init (firstParams b t) := by
  have h := u.valid
  have y := h.y_lt t.1
  have z := h.z16 t.1
  have := h.shape.2.1
  have row : (extend (t.1.val/1%b.rows)+b.offset)%2^64 = b.number t.1 := by
    rw [Nat.div_one,extend_eq (show t.1.val%b.rows < 2^32 by unfold Plan.y at y; omega)]
    exact Nat.mod_eq_of_lt ((h.number_lt _).trans h.polys)
  have limb : t.1.val/(1*b.rows) = b.z t.1 := by rw [Nat.one_mul]; rfl
  have n : (262144+IntOp.wide (t.1.val/(1*b.rows)) 48)%2^64 = b.recBase t.1 := by
    rw [limb,wide_eq (by omega) (by decide),Nat.mul_comm (b.z t.1)]
    exact Nat.mod_eq_of_lt (by omega)
  have o : ((262144+IntOp.wide (t.1.val/(1*b.rows)) 48)%2^64+768)%2^64 = b.recBase t.1+768 := by
    rw [n,Nat.mod_eq_of_lt (by unfold Plan.recBase; omega)]
  have val : AluOp.apply (.cvt 16 8 true) [b.inv.toNat] = b.inv.toNat := by cases b.inv <;> rfl
  have a := u.first (t:=t)
  refine through (P:=b.prog heap) (t:=t) (C:=transform_kernel.body)
    (path:=.block 12 [.load b.inv.toNat,.load b.n,.load b.offset] .stop) rfl ?_
  exact path%[Word.load_param a.inverse argOK [],2,Word.load_param a.n argOK [],
    Word.load_param a.offset argOK [],7,rfl,rfl,congrArg some (Nat.mod_eq_of_lt t.2.isLt),
    rfl,congrArg some val,rfl,rfl,congrArg some row,congrArg some limb,congrArg some n,
    congrArg some o,True.intro]

theorem headTwo (u : Setup b d heap t.1) :
    let P := b.prog heap
    Through P t (d.readOnly b) blank P.init (firstParams b t) P.init
      (Frame.head b d t) := by
  have a := u.first (t:=t)
  have z := u.valid.z16 t.1
  have recLim : b.recBase t.1 < 263000 := by unfold Plan.recBase; omega
  have twLim : b.twBase t.1 < 263000 := by unfold Plan.twBase; omega
  have p : (262144+IntOp.wide (b.z t.1) 8)%2^64 = b.twBase t.1 := by
    rw [wide_eq (by omega) (by decide),Nat.mul_comm (b.z t.1)]
    exact Nat.mod_eq_of_lt (by omega)
  have q : ((262144+IntOp.wide (b.z t.1) 8)%2^64+1536)%2^64 = b.twBase t.1+1536 := by
    rw [p,Nat.mod_eq_of_lt (by omega)]
  have atR (k : ℕ) (hk : k ≤ 40) :
      ofInt 64 ((b.recBase t.1:ℤ)+↑(768+k:ℕ)) = b.recBase t.1+768+k :=
    paramShift (by omega) (by omega)
  have atT (k : ℕ) (hk : k ≤ 1920) :
      ofInt 64 ((↑((262144+IntOp.wide (b.z t.1) 8)%2^64:ℕ):ℤ)+↑k) = b.twBase t.1+k := by
    rw [p]
    exact paramShift (by omega) (by omega)
  refine through (P:=b.prog heap) (t:=t) (C:=transform_kernel.body)
    (path:=.block 14 [.load (b.limb t.1).dst,.load b.stride,.load b.w,.load b.w,.load d.p,
      .load (b.table t.1),.load (b.table t.1+8*b.n)] .stop) rfl ?_
  exact path%[byParam a.dst.base argOK (atR 0 (by decide)),
    byParam a.dst.row argOK (atR 8 (by decide)),byParam a.dst.step argOK (atR 24 (by decide)),
    byParam a.dst.size argOK (atR 32 (by decide)),byParam a.dst.modulus argOK (atR 40 (by decide)),
    3,byParam a.root argOK (atT 1536 (by decide)),1,byParam a.shoup argOK (atT 1664 (by decide)),
    3,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some q,kept% 4]

theorem start (u : Setup b d heap t.1) :
    let P := b.prog heap
    Through P t (d.readOnly b) blank P.init (P.env t).start P.init (Frame.copy b d t t.2) := by
  refine ((headOne u).chain (headTwo u)).chain ?_
  rw [Frame.copy]
  have g := outside_eq (by have := t.2.isLt; omega : t.2.val < 2^32) u.valid.n32
  split
  · rename_i hi
    rw [decide_eq_false (by omega)] at g
    split
    · rename_i inv
      have test := (zero_inv b).trans (show (!b.inv) = false by simp [inv])
      refine through (P:=b.prog heap) (t:=t) (C:=transform_kernel.body)
        (path:=.branch false (.block 4 [] (.branch false (.block 1 [] .stop)))) rfl ?_
      exact path%[congrArg some g,4,congrArg some test,1,rfl,rfl,rfl,congrArg some (dst_eq u),kept% 16]
    · rename_i fwd
      have test := (zero_inv b).trans (show (!b.inv) = true by simp [fwd])
      refine through (P:=b.prog heap) (t:=t) (C:=transform_kernel.body)
        (path:=.branch false (.block 4 [] (.branch true (.block 2 [] .stop)))) rfl ?_
      exact path%[congrArg some g,4,congrArg some test,2,rfl,rfl,rfl,rfl,congrArg some (dst_eq u),kept% 16]
  · refine through (P:=b.prog heap) (t:=t) (C:=transform_kernel.body) (path:=.branch true .stop) rfl ?_
    exact path%[congrArg some (g.trans (decide_eq_true (by omega))),rfl,rfl,kept% 14]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
