import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixDest

/-! # The active columns write one result each, after the barrier -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k p : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}

def writes (b : Plan) (d : Job) (t : b.Lanes) :=
  if leader b t then d.output.cell d.o.w (xLane t.2) else blank

theorem outputCover (l : Loc) :
    d.dest b c l ↔ ∃ a : Fin 256, writes b d (c,a) l := by
  constructor
  · rintro ⟨i,hi,h⟩
    have lt : i < 64 := hi.trans_le (min_le_left ..)
    let a : Fin 256 := ⟨i,by omega⟩
    have eq : xLane a = i := Nat.mod_eq_of_lt lt
    have lead : leader b (c,a) := ⟨Nat.div_eq_of_lt lt,eq.trans_lt hi⟩
    exact ⟨a,by rw [writes,ite_eq_left lead]; change d.output.cell d.o.w (xLane a) l; rwa [eq]⟩
  · rintro ⟨a,h⟩
    rw [writes] at h
    split at h
    · rename_i lead
      exact ⟨_,lead.2,h⟩
    · exact h.elim

theorem unique {a z : Fin 256} {l : Loc}
    (x : writes b d (c,a) l) (y : writes b d (c,z) l) : a = z := by
  rw [writes] at x y
  split at x
  · rename_i ha
    split at y
    · rename_i hz
      have e : xLane a = xLane z := Span.unique x y
      have xa : yLane a = 0 := ha.1
      have xz : yLane z = 0 := hz.1
      exact Fin.ext (by rw [← linear a,← linear z,xa,xz,e])
    · exact y.elim
  · exact x.elim

theorem lastLane (u : Setup b d heap t.1) (a : Middle b d heap t.1 M) (out : d.Output b t.1 N)
    {s : Thread} (live : Live s (Frame.barrier b d t 704)) :
    ∃ z, Lane (b.prog heap) t (d.collect b t.1) M N s z (writes b d t) ∧
      Live z (point 787 []) := by
  rw [writes]
  split
  · rename_i lead
    have go := ((gather u a lead).chain (addExtra u a lead)).chain (address u a)
    obtain ⟨x,r,hx⟩ := go.receive live N
    obtain ⟨y,w,hy⟩ := put (M:=M) u lead out x hx
    exact ⟨y,r.before (w.read (fun _ e => e.elim)),hy⟩
  · rename_i off
    have endAt : Through (b.prog heap) t (d.collect b t.1) blank M (Frame.barrier b d t 704)
        M (point 787 []) := by
      refine through (C:=raw_matrix_mul_kernel.body)
        (path:=.block 3 [] (.branch true .exit)) rfl ?_
      exact path%[3,congrArg some ((leave b t).trans (decide_eq_true off)),rfl,rfl,rfl,True.intro]
    exact endAt.receive live N

def Job.access (d : Job) (b : Plan) (c : b.Index) (l : Loc) :=
  d.input b c l ∨ d.collect b c l
def Job.changes (d : Job) (b : Plan) (c : b.Index) (l : Loc) :=
  area c l ∨ d.dest b c l

theorem block (u : Setup b d heap c) (a : Middle b d heap c M) (out : d.Output b c N)
    (same : ∀ l, area c l → N l = M l)
    (apart : ∀ l, d.dest b c l → ¬d.reads b c l) :
    let P := b.prog heap
    ∃ y, Spec P (blockOf c) 2 (d.access b c) (d.changes b c) (initial P) y ∧
      (∀ k, (y.thread (c,k)).pc = (P.env (c,k)).code.length ∧ (y.thread (c,k)).fault = false) ∧
      ∀ l, d.changes b c l → y.mem l = N l := by
  let P := b.prog heap
  obtain ⟨f,first,hf⟩ := firstHalf u a
  obtain ⟨g,last,hg⟩ := commonReads (P:=P) (c:=c) (C:=raw_matrix_mul_kernel.body)
    (R:=d.collect b c) (W:=d.dest b c) (x:=⟨f,M⟩) (M:=N) (fun _ => rfl) rfl (fun _ => rfl)
    (fun k => writes b d (c,k)) outputCover
    (fun l h r => r.elim (fun x => x.elim (Span.notParam h) (apart l h))
      (fun x => area_dest x h))
    (fun _ _ _ => unique) (fun _ s => Live s (point 787 []))
    (fun k => lastLane (t:=(c,k)) u a out (hf k)) (fun _ _ h => .inl h.pc)
  refine ⟨_,first.seq last ?_ (fun l h _ => (same l h).symm),
    fun k => ⟨(hg k).pc,(hg k).safe⟩,fun _ _ => rfl⟩
  exact fun l h n => (a.1 l (h.resolve_right n)).symm


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
