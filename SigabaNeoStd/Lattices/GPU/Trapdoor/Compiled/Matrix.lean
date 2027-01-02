import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixBlock

/-! # The complete raw matrix multiplication launch -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000


structure Separate (b : Plan) (ds : ℕ → Job) : Prop where
  input : ∀ c k : b.Index, ∀ l, (ds c).dest b c l → ¬(ds k).reads b k l
  output : ∀ c k : b.Index, ∀ l, (ds c).dest b c l → (ds k).dest b k l → c = k

variable {b : Plan} {ds : ℕ → Job} {heap : List Alloc} {M : Mem} {numOut : ℕ}

def result (b : Plan) (ds : ℕ → Job) (M : Mem) :=
  Word.scatter (splitMem b ds M) b.blocks
    (fun c => (ds c).output.edits (ds c).o.w (b.extent c) ((ds c).result b))

theorem result_at (sep : Separate b ds) (M : Mem) (c : b.Index) :
    (ds c).Output b c (result b ds M) :=
  Span.scatter (a:=fun j => (ds j).output) (v:=fun j => (ds j).result b)
    (w:=fun j => (ds j).o.w) (n:=b.extent)
    c.isLt (fun _ _ => Job.result_lt ..) (fun j hj l x y =>
      congrArg Fin.val (sep.output c ⟨j,hj⟩ l x y))

theorem intact (b : Plan) (ds : ℕ → Job) (M : Mem) {k : ℕ} {l : Loc} (x : area k l) :
    result b ds M l = splitMem b ds M l :=
  Word.scatter_miss (fun j hj h => area_dest (d:=ds j) (b:=b) (c:=⟨j,hj⟩) x (Span.touches.mp h))

theorem Separate.free (sep : Separate b ds) (i j : b.Index) (l : Loc)
    (w : (ds i).changes b i l) (x : (ds j).access b j l ∨ (ds j).changes b j l) : i = j := by
  have split : (ds j).input b j l ∨ area j l ∨ (ds j).dest b j l := by
    rcases x with (a|b)|a
    · exact .inl a
    · exact b.imp_right Or.inl
    · exact .inr a
  rcases w with a|b
  · rcases split with g|g|g
    · exact (area_read a g).elim
    · exact Fin.ext (SharedArray.owner a g)
    · exact (area_dest a g).elim
  · rcases split with (g|g)|g|g
    · exact (Span.notParam b g).elim
    · exact (sep.input i j l b g).elim
    · exact (area_dest g b).elim
    · exact sep.output i j l b g

theorem frame (l : Loc) (miss : ∀ c : b.Index, ¬(ds c).changes b c l) :
    result b ds M l = M l := by
  refine (Word.scatter_miss (fun j hj h => miss ⟨j,hj⟩ (.inr (Span.touches.mp h)))).trans ?_
  exact SharedArray.outside (by decide) (fun c hc h => miss ⟨c,hc⟩ (.inl h))

/-- Every active lane reads its own strided dot product. This theorem
includes the shared-memory scratch state and every untouched byte. -/
theorem run (h : b.Valid) (placed : Placed heap) (sep : Separate b ds)
    (buf : ∀ c : b.Index, (ds c).Layout b c heap)
    (allowed : ∀ c : b.Index, isWritableAllocIdx numOut (ds c).output.slot = true)
    (adm : (b.call heap).Admits raw_matrix_mul_kernel)
    (data : ∀ c : b.Index, (ds c).Data b c (b.prog heap).init) :
    let P := b.prog heap
    Total P numOut (fun z => Ended P z ∧ z.mem = result b ds P.init) (initial P) := by
  let P := b.prog heap
  refine PtxSym.Block.collect (P:=P) (R:=fun c => (ds c).access b c)
    (W:=fun c => (ds c).changes b c) sep.free ?_ frame ?_
  · rintro c _ (⟨_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩)
    · rfl
    · exact allowed c
  · intro c
    exact block ⟨h,placed,adm,buf c,data c⟩ (staged (ds:=ds) c) (result_at sep P.init c)
      (fun _ => intact b ds P.init) (sep.input c c)


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
