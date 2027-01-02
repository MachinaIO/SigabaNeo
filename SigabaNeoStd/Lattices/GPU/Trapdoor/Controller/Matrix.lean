import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.MatSeparate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Keep
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Canonical

/-! # Execution and readback of the matrix grids -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Multiply

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


variable {q : Multiply} {u : Buffers} {i r j w len : ℕ} {a : Span} {B : Bank}

namespace Part

theorem run (h : q.Part u i r) (fit : (q.plan u i r).descriptor.Fits Shared.sizes) (B : Bank) :
    Step u Shared.artifact (q.plan u i r).descriptor B (q.execute u i r B) := by
  let b := q.plan u i r
  let ds := q.job u i r B
  let P := b.prog (u.heap B)
  have ready := readyShared fit h.pool B
  have data : u.Initial B P.init := Buffers.initial (ℓ:=b.call (u.heap B)) rfl _
  have endAll := Product.run (ds:=ds) (numOut:=1) h.valid (h.pool.placed _) h.independent
    h.layout (fun c => h.allowed _ (h.zlt c)) ready.admitted (h.data data)
  have scratch : Copies (Product.splitMem b ds P.init) (Bank.memory B) :=
    data.copies.left (fun _ _ => rfl)
  exact Step.of_total ready endAll
    (scratch.scatter (n:=b.blocks) (g:=fun c =>
      (ds c).output.edits q.w (b.extent c) ((ds c).result b)))

theorem keeps (h : q.Part u i r) (B : Bank) (win : Window u a w len)
    (miss : ∀ z < q.count, apart (q.dst z) q.outLen a len) :
    Keeps a len B (q.execute u i r B) := by
  refine Keeps.scatter win ?_
  intro c hc l x y
  exact (miss _ (h.zlt ⟨c,hc⟩)).exclude
    (h.destination (B:=B) ⟨c,hc⟩ (Span.touches.mp y)) x

theorem after (h : q.Part u i r) (B : Bank) (c : (q.plan u i r).Index) :
    (q.job u i r B c).Output (q.plan u i r) c (Bank.memory (q.execute u i r B)) := by
  let b := q.plan u i r
  let ds := q.job u i r B
  refine (h.window (B:=B) c).array le_rfl ?_
  exact Span.scatter (a:=fun j => (ds j).output) (v:=fun j => (ds j).result b)
    (w:=fun _ => q.w) (n:=b.extent) c.isLt (fun _ _ => Product.Job.result_lt ..)
    (fun j hj l x y => congrArg Fin.val (h.independent.output c ⟨j,hj⟩ l x y))

theorem canonical (h : q.Part u i r) (B : Bank) (no : q.acc = false)
    (c : (q.plan u i r).Index) (hj : j < (q.plan u i r).extent c) :
    let b := q.plan u i r
    let d := q.job u i r B c
    Bank.array (q.execute u i r B) d.output.slot d.output.start q.w j < q.p (b.z c) := by
  let b := q.plan u i r
  let d := q.job u i r B c
  have eq : u.Initial B (Bank.memory B) := fun _ _ _ => rfl
  have data := h.data eq c
  have lim := h.bounds _ (h.zlt c)
  have p : d.product b j < d.p :=
    ProductBound.product (x:=d.lhs b j) (y:=d.rhs b j) lim.1 lim.2
      (fun k => Product.Entry.lt (data.x j hj k k.isLt) (h.lhs _ (h.zlt c)).width)
      (fun k => Product.Entry.lt (data.y j hj k k.isLt) (h.rhs _ (h.zlt c)).width)
  have e : d.sum b j = d.product b j := by
    rw [Product.Job.sum,show b.acc = false from no]
    rfl
  have val : Bank.array (q.execute u i r B) d.output.slot d.output.start q.w j = d.result b j :=
    Bank.get (h.after B c j hj)
  have lt : d.result b j < d.p :=
    (Nat.mod_le _ _).trans_lt (e.symm ▸ p : d.sum b j < d.p)
  exact lt_of_eq_of_lt val lt

end Part

def batches (q : Multiply) (u : Buffers) :=
  Launch.chunks (q.rows*q.cols) fun i r => (q.plan u i r).descriptor

theorem Valid.runs (h : q.Valid u) (fit : Launch.All Shared.sizes (q.batches u)) (B : Bank) :
    Runs u Shared.artifact (q.batches u) B (q.apply u B) := by
  apply runChunks fit
  intro i r le pos cap
  exact Part.run ⟨h,le,pos,cap⟩

theorem Valid.keeps (h : q.Valid u) (B : Bank) (win : Window u a w len)
    (miss : ∀ z < q.count, apart (q.dst z) q.outLen a len) :
    Keeps a len B (q.apply u B) := by
  apply splitRows_preserves (Keeps.refl a len B)
  intro i r le pos cap b hb
  exact hb.trans (Part.keeps ⟨h,le,pos,cap⟩ b win miss)

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Multiply
