import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVFetch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVWire
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SignedArrays

/-! # The live pair, scaled vector store and first square -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits
open Pass (liveAt)

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

open WideOp (total total_eq limbsOf)

def product (s : Shape) (b : ℤ) : DoubleWord.Pair :=
  let l := factor s
  let h := AluOp.apply (.shr 64 true) [l,63]
  (DoubleWord.low (lo b) l,DoubleWord.plus
    (DoubleWord.plus (DoubleWord.high (lo b) l) (DoubleWord.low (lo b) h))
    (DoubleWord.low (hi b) l))

theorem scaled {s : Shape} (h : s.Valid) (a b : ℤ) :
    total (product s b) (limbsOf a) = limbsOf (a+b*2^s.scale) := by
  obtain ⟨e,g⟩ := factor_eq h
  unfold product
  dsimp only
  rw [g,e,mul_lo,mul_hi,add_comm a]
  exact total_eq _ _

def encode (src c k : ℕ) (a b : ℤ) :=
  point 92 [(32,lo a),(81,hi a),(57,lo b),(58,hi b),(19,index c k),
    (13,262148),(4,src),(7,c),(10,k),(2,k)]

def pending (c k : ℕ) (a b : ℤ) : Bindings :=
  [(32,lo a),(81,hi a),(57,lo b),(58,hi b),(7,c),(10,k),(2,k)]

def writeAt (s : Shape) (src c k : ℕ) (a b : ℤ) :=
  let z := a+b*2^s.scale
  point 124 ((107,lo z)::(112,hi z)::(106,src+s.v+16*index c k)::pending c k a b)

def squares (c k : ℕ) (a b : ℤ) :=
  point 127 [(32,lo a),(81,hi a),(82,lo b),(83,hi b),(7,c),(10,k),(2,k)]

def save (s : Shape) (t : Lanes s) :=
  if index t.1 t.2 < s.cells then bytes 3 (s.v+16*index t.1 t.2) 16 else blank

variable {s : Shape} {src dst i j : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ} {v : ℕ → ℤ} {M N : Mem}

theorem select (h : s.Valid) (data : Data s M f g) (src dst : ℕ) (heap : List Alloc)
    (t : Lanes s) :
    let i := index t.1 t.2
    let u := low s f g t.1 t.2
    let v := high s f g t.1 t.2
    let p := active s t.1 t.2
    Through (prog s src dst heap) t (input s) blank M
      (assembled s src t.1 t.2 (raw s f g t.1 t.2) (highCoeff s f g p)) M
      (if i < s.cells then encode src t.1 t.2 u v else squares t.1 t.2 u v) := by
  have e := ge (index_lt h t) (h.cells_range.2.trans_lt (by decide))
  dsimp only [low,high]
  by_cases small : index t.1 t.2 < s.cells
  · have g1 := e.trans (decide_eq_false (not_le.mpr small))
    have hi := cell_lt h small s.components_range.1
    have a := (data.first _ hi).1
    have b := (data.second _ hi).1
    simp only [ite_eq_left small,active,raw]
    refine through (C:=norm_v_kernel.body)
      (path:=.block 4 [] (.branch false (.block 4 [] .stop))) rfl ?_
    exact path%[4,congrArg some g1,4,rfl,rfl,congrArg some (wordPairCode_eq a b),
      congrArg some (signed a b),rfl,rfl,
      congrArg some (show active s t.1 t.2 = index t.1 t.2 by rw [active,ite_eq_left small]),
      rfl,rfl,rfl,rfl,rfl,True.intro]
  · have g1 := e.trans (decide_eq_true (le_of_not_gt small))
    simp only [ite_eq_right small]
    refine through (C:=norm_v_kernel.body) (path:=.block 4 [] (.branch true .stop)) rfl ?_
    exact path%[4,congrArg some g1,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

theorem prepare (h : s.Valid) (placed : Placed heap) (buf : Layout s src dst heap)
    (arg : Args s src dst ((prog s src dst heap).env t) M)
    (small : index t.1 t.2 < s.cells) (a b : ℤ) :
    Through (prog s src dst heap) t (input s) blank M (encode src t.1 t.2 a b) M
      (writeAt s src t.1 t.2 a b) := by
  have lt := buf.vec.lt placed (by decide) small
  have addr : (imageBase s src+(index t.1 t.2 <<< 4)%2^64)%2^64 = src+s.v+16*index t.1 t.2 := by
    rw [imageBase_eq h (by omega),Nat.shiftLeft_eq,Nat.mul_comm (index t.1 t.2),Nat.add_mod_mod]
    exact Nat.mod_eq_of_lt lt
  rw [imageBase,extend_eq (n32 h)] at addr
  have e := scaled h a b
  refine through (C:=norm_v_kernel.body)
    (path:=.block 32 [.load s.scale,.load s.dim,.load s.n,.load s.count] .stop) rfl ?_
  exact path%[1,Word.load_param arg.scale allow [],8,Word.load_param arg.dim allow [],
    Word.load_param arg.n allow [],Word.load_param arg.count allow [],19,rfl,rfl,
    congrArg some (congrArg Prod.fst e),congrArg some (congrArg Prod.snd e),congrArg some addr,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

theorem issue (placed : Placed heap) (buf : Layout s src dst heap)
    (adm : (call s src dst heap).Admits norm_v_kernel)
    (small : index t.1 t.2 < s.cells) (a b : ℤ)
    (out : signedPair N 3 (s.v+16*index t.1 t.2) (a+b*2^s.scale)) :
    Sends (prog s src dst heap) t (save s t) M N (writeAt s src t.1 t.2 a b)
      (squares t.1 t.2 a b) := by
  have vec := vectorPair out (buf.vec.generic placed adm ordinary rfl t.1 t.2 (by decide) small)
  rw [save,ite_eq_left small]
  refine Sends.thenPure (y:=point 125 (pending t.1 t.2 a b)) ?_ ?_
  · let z := a+b*2^s.scale
    refine Sends.vector (vs:=[u (lo z),u (hi z)]) (ptr:=.disp 106 64 0)
      (xs:=[.reg 107,.reg 112]) rfl (congrArg some (disp_eq (buf.vec.lt placed (by decide) small)))
      ?_ rfl vec rfl ?_
    · simp only [List.map_cons,List.map_nil,word_lo,word_hi]; rfl
    · exact path%[rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
  · refine through (C:=norm_v_kernel.body) (path:=.block 2 [] .stop) rfl ?_
    exact path%[2,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

theorem squareFirst (h : s.Valid) (src dst : ℕ) (heap : List Alloc) (t : Lanes s)
    (a b : ℕ → ℤ) :
    Through (prog s src dst heap) t blank blank M (squares t.1 t.2 (a t.2) (b t.2)) M
      (point sqStart.pc (unpackRegs (liveAt sqStart (sq a t.2) (firstIn t.1 a b) t.2))) := by
  rw [sqStart,paired,firstInWire (tile64 h _) t.2.isLt]
  refine through (C:=norm_v_kernel.body) (path:=.block 5 [] .stop) rfl ?_
  exact path%[5,rfl,rfl,congrArg some (mul_lo (a t.2) (a t.2)),congrArg some (square_hi (a t.2)),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
