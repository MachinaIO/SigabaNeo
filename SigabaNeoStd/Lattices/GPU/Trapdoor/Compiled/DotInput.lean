import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DotIndex

/-! # The product entering each lane of the first reduction tree -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

variable {s : Shape} {src dst : ℕ} {heap : List Alloc} {t : Lanes s}
  {v : ℕ → ℤ} {w : ℕ → ℕ}

def factors (s : Shape) (dst c k : ℕ) (a b : ℤ) :=
  point 60 [(57,lo a),(58,hi a),(59,lo b),(11,k),(6,dst),(8,tile s c),
    (14,262160),(32,layer s c)]

theorem load (h : s.Valid) (placed : Placed heap) (buf : Input s src dst heap)
    (adm : (call s src dst heap).Admits dot_kernel)
    (arg : Args s src dst ((prog s src dst heap).env t) (prog s src dst heap).init)
    (vec : image s (prog s src dst heap).init v)
    (plane : ArrayAt (prog s src dst heap).init 3 s.drawBytes 4 (s.stride*s.n) w)
    (inside : cell s t.1 t.2 < s.cells) :
    let P := prog s src dst heap
    let i := cell s t.1 t.2
    Through P t (input s) blank P.init (selected s src dst t.1 t.2) P.init
      (factors s dst t.1 t.2 (v i) (Recovery.centered (w (atIndex s i (layer s t.1))))) := by
  let i := cell s t.1 t.2
  let j := atIndex s i (layer s t.1)
  have hj : j < s.stride*s.n := at_lt h inside (layer_lt ..)
  have data := plane j hj
  have get := data.load (buf.plane.locate adm ordinary t.1 t.2 (by decide) hj)
    (R:=input s) (by
      rintro _ ⟨b,hb,rfl⟩
      exact .inr (.inr ⟨4*j+b,by omega,by rw [Nat.add_assoc]⟩))
  have pt : ptr dst j 2 = dst+4*j := ptr_eq (buf.plane.lt placed (by decide) hj)
  rw [← pt] at get
  have loc := buf.vec.generic placed adm ordinary rfl t.1 t.2 (show 0 < 16 by decide) inside
  have pair := (vec _ inside).1.vector (vec _ inside).2 (by decide) loc (R:=input s) (by
    rintro _ ⟨b,hb,rfl⟩
    exact .inr (.inl ⟨16*i+b,by unfold i; omega,by rw [Nat.add_assoc]⟩))
  have ptrOk : ptr (src+s.v) i 4 = src+s.v+16*i := ptr_eq (buf.vec.lt placed (by decide) inside)
  have addr : ptr (imageBase s src) i 4 = src+s.v+16*i := by
    have := buf.vec.lt placed (by decide) inside
    rw [imageBase_eq h (by omega),ptrOk]
  rw [← addr] at pair
  have hn : s.n < 2^32 := by have := h.n_le; omega
  rw [imageBase,extend_eq hn] at pair
  have par : ∀ l, Word.Param l → input s l := fun _ => Or.inl
  refine through (C:=dot_kernel.body)
    (path:=.block 19 [.load (w j),.load s.dim,.load s.count,.vector [lo (v i),hi (v i)]] .stop)
    rfl ?_
  exact path%[3,get,3,Word.load_param arg.dim par [],Word.load_param arg.count par [],8,rfl,pair,1,
    rfl,rfl,rfl,rfl,congrArg some (center_eq data.1),rfl,rfl,rfl,rfl,rfl,True.intro]

theorem product {T : Type} {P : Machine T} {t : T} {M : Mem}
    (code : (P.env t).code = dot_kernel.body) (s : Shape) (dst c k : ℕ)
    (a b : ℤ) (hb : |b| < 2^63) :
    Through P t (input s) blank M (factors s dst c k a b) M (data s dst c k (a*b)) := by
  have hh := mul_hi a b
  rw [← sign_limb hb] at hh
  refine through (path:=.block 7 [] .stop) code ?_
  exact path%[7,rfl,rfl,congrArg some (mul_lo a b),congrArg some hh,
    rfl,rfl,rfl,rfl,rfl,True.intro]

theorem start (h : s.Valid) (placed : Placed heap) (buf : Input s src dst heap)
    (adm : (call s src dst heap).Admits dot_kernel)
    (arg : Args s src dst ((prog s src dst heap).env t) (prog s src dst heap).init)
    (vec : image s (prog s src dst heap).init v)
    (plane : ArrayAt (prog s src dst heap).init 3 s.drawBytes 4 (s.stride*s.n) w) :
    let P := prog s src dst heap
    Through P t (input s) blank P.init (P.env t).start P.init
      (data s dst t.1 t.2 (term s v w t.1 t.2)) := by
  have first := (project h arg).chain (select h src dst heap t)
  by_cases inside : cell s t.1 t.2 < s.cells
  · rw [ite_eq_left inside] at first
    rw [term,ite_eq_left inside]
    exact (first.chain (load h placed buf adm arg vec plane inside)).chain
      (product rfl _ _ _ _ _ _ (center_bound _))
  · rw [ite_eq_right inside] at first
    rw [term,ite_eq_right inside]
    exact first

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot
