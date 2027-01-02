import SigabaNeoStd.Lattices.GPU.Runtime.BasisBounds

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5200000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

/-! Address the source triples, destination records and optional weight
matrix in the one argument buffer. All three sizes are runtime values. -/

def Input.targetPtr (v : Input) (p k : ℕ) :=
  plus (v.argsPtr p) (scaled (plus (low k 6) v.targetOrigin) 3)

def Input.weightPtr (v : Input) (p i k j : ℕ) :=
  plus p (scaled (plus (plus v.weightOrigin k) (low (plus (j+v.first i) 6) v.limbs)) 3)

theorem origin_eq (v : Input) (i : ℕ) :
    v.origin i = (9+3*v.s.limbs+v.header.length+3*v.first i)%B := by
  simp only [Input.origin,Input.sourceOrigin,low_eq,plus_eq,base,Nat.mod_add_mod,Nat.add_mod_mod,
    show v.header.length=12 from rfl]
  congr 1;ring

theorem origin_base (v : Input) : v.sourceOrigin = (9+3*v.s.limbs+v.header.length+3*0)%B := by
  simp only [Input.sourceOrigin,low_eq,plus_eq,base,Nat.mod_add_mod,show v.header.length=12 from rfl]
  congr 1;ring

theorem leading (v : Input) : (v.header ++ Mixed.table v.src v.sources).length =
    12+v.sources*3 := by
  rw [List.length_append,show v.header.length = 12 from rfl,Mixed.table,List.length_ofFn]

theorem target_addr (v : Input) (p k j : ℕ) :
    offset (v.targetPtr p k) (8*j) =
      offset p (8*(9+3*v.s.limbs+(12+v.sources*3+(k*6+j)))) := by
  simp only [Input.targetPtr,Input.argsPtr,Input.targetOrigin,offset_eq,plus_eq,low_eq,
    scaled_eq (by decide : 3 ≤ 64),base,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  congr 1;ring

theorem target_at (v : Input) (hk : k < v.limbs) (hj : j < 6) :
    v.args[12+v.sources*3+(k*6+j)]? = some ((v.target k).word j) := by
  rw [Input.args,Input.tail,List.getElem?_append_right (by rw [leading];omega),leading,
    Nat.add_sub_cancel_left]
  have b := Coord.pack hk hj
  rw [List.getElem?_append_left (by simpa only [Input.targets,List.length_ofFn] using b)]
  simp only [Input.targets,List.getElem?_ofFn,dite_eq_left b,Coord.packedDiv _ hj,
    Coord.packedMod _ hj]

theorem weight_addr (v : Input) (p i k j : ℕ) :
    offset (v.weightPtr p i k j) 0 =
      offset p (8*(9+3*v.s.limbs+(12+v.sources*3+(v.limbs*6+((j+v.first i)*v.limbs+k))))) := by
  simp only [Input.weightPtr,Input.weightOrigin,Input.targetOrigin,offset_eq,plus_eq,low_eq,
    scaled_eq (by decide : 3 ≤ 64),base,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  congr 1;ring

theorem weight_at (h : Valid v) (hi : i < v.work) (hj : j < v.size i) (hk : k < v.limbs)
    (yes : v.weighted = true) :
    v.args[12+v.sources*3+(v.limbs*6+((j+v.first i)*v.limbs+k))]? = some (v.weight i k j) := by
  have size : v.targets.length = v.limbs*6 := by rw [Input.targets,List.length_ofFn]
  rw [Input.args,Input.tail,List.getElem?_append_right (by rw [leading];omega),leading,
    Nat.add_sub_cancel_left,List.getElem?_append_right (by omega),size,Nat.add_sub_cancel_left,
    Input.weightTable,ite_eq_left yes,List.getElem?_ofFn,dite_eq_left (Coord.pack (h.src hi hj) hk)]
  rfl

theorem physical (h : Valid v) (i : ℕ) (hl : l < v.s.limbs) :
    plus (low l v.s.degree) (v.baseAt i) = l*v.s.degree+v.baseAt i := by
  rw [plus_eq,low_eq,Nat.mod_add_mod]
  exact Nat.mod_eq_of_lt ((h.base i hl).trans (h.shape.bound.trans (by decide)))

variable {e : Env Reg Loc}

theorem targetLoad (s : Source v.call L e M R) (hk : k < v.limbs) (hj : j < 6) :
    Load e R M (.sp .global) 8 (offset (v.targetPtr L.paramsAddr k) (8*j))
      ((v.target k).word j) := by
  have args : v.call.params = v.s.params v.args := rfl
  have b : (v.target k).word j < B := by
    have hi : (Wide.mu (v.p k)).2 < B := hi_lt (Reciprocal.reciprocal_lt _)
    rw [Target.word]
    split_ifs <;> first | exact Nat.mod_lt _ (by decide) | exact hi
  exact move (s.arg args (target_at v hk hj) b) (target_addr ..)

theorem weightLoad (h : Valid v) (s : Source v.call L e M R) (hi : i < v.work)
    (hj : j < v.size i) (hk : k < v.limbs) (yes : v.weighted = true) :
    Load e R M (.sp .global) 8 (offset (v.weightPtr L.paramsAddr i k j) 0) (v.weight i k j) := by
  have args : v.call.params = v.s.params v.args := rfl
  exact move (s.arg args (weight_at h hi hj hk yes) (Nat.mod_lt _ (by decide))) (weight_addr ..)

theorem sourceLoad (h : Valid v) (s : Source v.call L e M R) (hi : i < v.work)
    (hj : j < v.size i) (hl : l < 3) :
    Load e R M (.sp .global) 8 (offset (Mixed.slot L.paramsAddr (v.origin i) j) (8*l))
      ((v.atSource i j).word l) := by
  have b : (v.atSource i j).word l < B := by
    rw [Mixed.Entry.word]
    split
    · exact (h.atIndex hi hj).trans h.shape.small.2.2.2.1
    · split <;> exact Nat.mod_lt _ (by decide)
  exact Mixed.lookup (head:=v.header) (tail:=v.tail) (m:=v.sources) (src:=v.src) (i:=j)
    s (s:=v.s) rfl (origin_eq v i) (h.src hi hj) hl b

theorem dataLoad (h : Valid v) (s : Source v.call L e M R) (i : ℕ)
    (hl : l < v.s.limbs) (w : v.s.width = 2^k) (lim : k ≤ 3) :
    Load e R M .generic (2^k) (IntOp.ptr (L.inAddrs 0) (plus (low l v.s.degree) (v.baseAt i)) k)
      (v.s.atWord v.x (l*v.s.degree+v.baseAt i)) :=
  move (s.genericAt (v:=v.s.matrix v.x) 0 rfl (h.base i hl) w lim)
    (congrArg (fun z => IntOp.ptr (L.inAddrs 0) z k) (physical h i hl))


end SigabaNeo.Lattices.GPU.Runtime.Basis
