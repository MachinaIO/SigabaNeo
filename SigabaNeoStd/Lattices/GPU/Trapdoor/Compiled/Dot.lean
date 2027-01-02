import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DotOutput

/-! # Execution of every CTA of the runtime dot kernel -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

variable {s : Shape} {src dst : ℕ} {heap : List Alloc} {v : ℕ → ℤ} {w : ℕ → ℕ}

theorem independent (s : Shape) (src dst : ℕ) (heap : List Alloc) (v : ℕ → ℕ → ℤ) :
    Independent (prog s src dst heap) 1 (input s) (partials s v) where
  read := by
    rintro c _ a (⟨name,k,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩)
    · obtain ⟨_,h⟩ := a
      obtain ⟨_,_,e⟩ := owns h
      cases e
    · exact no_heap a rfl
    · exact no_heap a rfl
  write := by
    intro c l a
    obtain ⟨i,hi,rfl⟩ := byte a
    rintro (⟨_,_,e⟩|⟨j,hj,e⟩|⟨j,hj,e⟩)
    · cases e
    all_goals
      have := (Loc.heap.inj e).2
      unfold location origin Shape.drawBytes Shape.drawStatus at this
      omega
  exclusive _ _ _ x y := Fin.ext (same_tile x y)
  allowed := by
    intro c l a
    obtain ⟨_,_,rfl⟩ := byte a
    rfl
  space _ _ := rfl

def after (s : Shape) (M : Mem) (v : ℕ → ℤ) (w : ℕ → ℕ) :=
  let x := term s v w
  Word.scatter (install (count s) x M) (count s) (partials s x)

theorem total_at {i : ℕ} (lt : i < count s) {M : Mem} :
    signedPair (after s M v w) 3 (location s i) (Reduction.block (term s v w i)) :=
  read_partial lt

theorem run (h : s.Valid) (placed : Placed heap) (buf : Input s src dst heap)
    (out : Buffer s dst heap) (adm : (call s src dst heap).Admits dot_kernel)
    (vec : image s (prog s src dst heap).init v)
    (plane : ArrayAt (prog s src dst heap).init 3 s.drawBytes 4 (s.stride*s.n) w) :
    let P := prog s src dst heap
    Total P 1 (fun z => Ended P z ∧ z.mem = after s P.init v w) (initial P) := by
  have lim := buf.vec.lt placed (by decide) h.cells_range.1
  have ls := buf.plane.lt placed (by decide) (stride_pos h)
  have hd : dst < 2^64 := by omega
  have args := arguments (heap:=heap) (src:=src) h (by omega) hd
  have dev : Device (prog s src dst heap) dot_kernel.body :=
    device (op:=SampleOp.dot) (x:=s.tiles) (y:=planes) (args:=[s.packed,src,dst])
      (d:=dot_kernel) rfl
  refine assemble (p:=ports) (v:=term s v w) dev
    (independent s src dst heap (term s v w)) (keep s dst) (fun _ => scatter _ _ _ _)
    (fun _ => gather _ _ _ _) ?_ ?_
  · intro t
    rw [(wires h hd t _).1]
    exact start h placed buf adm (args t) vec plane
  · intro t r z hs eq
    have live := wire.mpr hs
    rw [(wires h hd t z).2] at live
    exact done h placed out adm (args t) _ live eq

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot
