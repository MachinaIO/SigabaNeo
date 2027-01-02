import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformEnter

/-! # Store and reload the same sampled signed coefficient across all towers -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Args

open SigabaNeo.Lattices.GPU.Trapdoor.Uniform
open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

variable {q : Args} {heap : List Alloc} {R W : Loc → Prop} {tape : WordTape}
  {u : Linear.Threads q.count}

theorem storeSecret (h : q.Valid) (placed : Placed heap) (r : q.Regions heap)
    (adm : (q.call heap).Admits uniform_kernel)
    (a : Parameters q ((q.prog heap).env u) (q.prog heap).init)
    (allow : ∀ l, Word.Param l → R l) (hi : Linear.index u < q.count)
    (es : List Word.Edit)
    (can : ∀ j < 2, ∀ l, bytes 6 (q.s.secret j+4*Linear.index u) 4 l → W l) :
    let P := q.prog heap
    let M := Word.patch P.init es
    let i := Linear.index u
    let v := ofInt 32 (centered q.s tape i)
    let L := (q.limb tape i 0).apply M
    let U := (q.limb tape i 1).apply L
    Through P u R W M (q.center i v) U (q.convert i v) := by
  let P := q.prog heap
  let M := Word.patch P.init es
  let i := Linear.index u
  let L := (q.limb tape i 0).apply M
  let U := (q.limb tape i 1).apply L
  have hz := small h.shape tape i
  have h0 := r.lower.lt placed (by decide) hi
  have h1 := r.upper.lt placed (by decide) hi
  have lo : ptr (q.key+q.s.secret 0) i 2 = q.key+q.s.secret 0+4*i := ptr_eq h0
  have up : ptr (q.key+q.s.secret 1) i 2 = q.key+q.s.secret 1+4*i := ptr_eq h1
  have put1 : Written W M L (Store (P.env u) L .generic 4
      (q.key+q.s.secret 0+4*i) (residueOf Shape.main (centered q.s tape i))) :=
    Word.store _ _ (r.lower.generic placed adm ordinary rfl u.1 u.2 (show 0 < 4 by decide) hi)
      (can 0 (by decide))
  have put2 : Written W L U (Store (P.env u) U .generic 4
      (q.key+q.s.secret 1+4*i) (residueOf Shape.aux (centered q.s tape i))) :=
    Word.store _ _ (r.upper.generic placed adm ordinary rfl u.1 u.2 (show 0 < 4 by decide) hi)
      (can 1 (by decide))
  rw [← lo,← h.destination_eq (by omega),← adjust_eq hz (by decide) (by decide)] at put1
  rw [← up,← h.second_eq (by omega),← adjust_eq hz (by decide) (by decide)] at put2
  have wid := Word.load_param a.width allow (es++[q.limb tape i 0])
  have col := Word.load_param a.columns allow (es++[q.limb tape i 0])
  simp only [Word.patch,List.foldl_append,List.foldl_cons,List.foldl_nil] at wid col
  refine through (C:=uniform_kernel.body) (path:=.block 31
    [.load q.s.count,.load q.s.n,.load q.s.dim,.store L,.load q.s.width,.load q.s.m,.store U]
    .stop) rfl ?_
  exact path%[3,Word.load_param a.count allow es,3,Word.load_param a.n allow es,3,
    Word.load_param a.dim allow es,8,put1,2,wid,col,5,put2,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

theorem reload (h : q.Valid) (placed : Placed heap) (r : q.Regions heap)
    (adm : (q.call heap).Admits uniform_kernel)
    (a : Parameters q ((q.prog heap).env u) (q.prog heap).init)
    (allow : ∀ l, q.extra l → R l) (hi : Linear.index u < q.count)
    (later : q.tower ≠ 0) (es : List Word.Edit)
    (prev : Word.At (Word.patch (q.prog heap).init es) 6 (q.s.secret 0+4*Linear.index u) 4
      (residueOf Shape.main (centered q.s tape (Linear.index u)))) :
    let P := q.prog heap
    let M := Word.patch P.init es
    let i := Linear.index u
    Through P u R W M (q.select i 127) M (q.convert i (ofInt 32 (centered q.s tape i))) := by
  let i := Linear.index u
  have par : ∀ l, Word.Param l → R l := fun l a => allow l (.inl a)
  have h0 := r.lower.lt placed (by decide) hi
  have addr : ptr (q.key+q.s.secret 0) (Linear.index u) 2 =
      q.key+q.s.secret 0+4*Linear.index u := ptr_eq h0
  have can : ∀ l, bytes 6 (q.s.secret 0+4*Linear.index u) 4 l → R l := by
    rintro _ ⟨j,hj,rfl⟩
    exact allow _ (.inr (.inr ⟨later,4*Linear.index u+j,by omega,by rw [Nat.add_assoc]⟩))
  have get := prev.load (r.lower.generic placed adm ordinary rfl u.1 u.2 (show 0 < 4 by decide) hi) can
  rw [← addr,← source_eq h.shape (by omega)] at get
  have hz := small h.shape tape i
  refine through (C:=uniform_kernel.body) (path:=.block 21
    [.vector [q.s.count,q.s.digits],.vector [q.s.width,q.s.dim],.load q.s.count,
      .load (residueOf Shape.main (centered q.s tape i))] (.branch true .stop)) rfl ?_
  exact path%[rfl,Word.vector_param a.shape par es,6,rfl,Word.vector_param a.dimensions par es,
    1,Word.load_param a.count par es,7,get,3,rfl,rfl,rfl,congrArg some (centerCode_eq hz),
    rfl,rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Args
