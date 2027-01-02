import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttBlock
import SigabaNeoStd.GPU.PTX.Block.Collect

/-! # The complete batched transform on resident memory -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000


variable {b : Plan} {ds : ℕ → Job} {heap : List Alloc} {numOut : ℕ}

def result (b : Plan) (ds : ℕ → Job) (M : Mem) :=
  Word.scatter M b.count (fun i =>
    (ds i).output.edits b.w b.n ((ds i).result b.w b.n b.inv))

theorem result_at (sep : Separate b ds) (M : Mem) (c : b.Index) :
    (ds c).output.holds (result b ds M) b.w b.n ((ds c).result b.w b.n b.inv) :=
  Span.scatter (w:=fun _ => b.w) (n:=fun _ => b.n)
    (a:=fun j => (ds j).output) (v:=fun j => (ds j).result b.w b.n b.inv)
    c.isLt (fun _ _ => Row.result_lt ..) (fun j hj l x y =>
      congrArg Fin.val (sep.output c ⟨j,hj⟩ l x y))

theorem Separate.privateAt (sep : Separate b ds) (c : b.Index) : (ds c).Private b :=
  ⟨fun _ hi _ hj l x y => (sep.input c c _ hi _ hj l x y).2,sep.table c c⟩

theorem Separate.free (sep : Separate b ds) (i j : b.Index) (l : Loc) (w : (ds i).dest b l)
    (x : (ds j).access b l ∨ (ds j).dest b l) : i = j := by
  rcases x with ((((p|t)|s)|a)|a)
  · exact (Span.notParam w p).elim
  · exact (sep.table i j l w t).elim
  · obtain ⟨_,hi,x⟩ := w
    obtain ⟨_,hj,y⟩ := s
    exact (sep.input i j _ hi _ hj l x y).1
  · exact sep.output i j l w a
  · exact sep.output i j l w a

/-- No assumption on transform inputs or twiddles beyond their actual word
sizes. Each job describes a polynomial in one of the launch views. -/
theorem run (h : b.Valid) (placed : Placed heap) (sep : Separate b ds)
    (buf : ∀ c : b.Index, (ds c).Layout b c heap)
    (allowed : ∀ c : b.Index, isWritableAllocIdx numOut (ds c).output.slot = true)
    (adm : (b.call heap).Admits transform_kernel)
    (data : ∀ c : b.Index, (ds c).Data b (b.prog heap).init) :
    let P := b.prog heap
    Total P numOut (fun z => Ended P z ∧ z.mem = result b ds P.init) (initial P) := by
  let P := b.prog heap
  refine PtxSym.Block.collect (P:=P) (R:=fun c => (ds c).access b) (W:=fun c => (ds c).dest b)
    sep.free ?_ ?_ ?_
  · rintro i _ ⟨_,_,_,_,rfl⟩
    exact allowed i
  · intro l miss
    refine Word.scatter_miss (fun i hi x => miss ⟨i,hi⟩ (Span.touches.mp x))
  · intro c
    have u : Setup b (ds c) heap c := ⟨h,placed,buf c,sep.privateAt c,adm,data c⟩
    obtain ⟨f,go,done⟩ := block u
    refine ⟨_,go,fun a => ⟨(done a).pc,(done a).safe⟩,?_⟩
    rintro _ ⟨i,hi,j,hj,rfl⟩
    have atWord : (ds c).output.holds ((ds c).after b heap) b.w b.n
        ((ds c).result b.w b.n b.inv) := Span.painted (fun _ _ => Row.result_lt ..)
    exact ((atWord i hi).2 j hj).trans (((result_at sep P.init c i hi).2 j hj).symm)


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
