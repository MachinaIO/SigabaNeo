import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVNext

/-! # Lane transitions between reductions, including the one-component exit -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 5400000

open Pass (liveAt)

variable {s : Shape} {src dst i j : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ} {v : ℕ → ℤ} {M N : Mem}


variable {c : Fin (count s)} {z : Thread}


abbrev first (s : Shape) (f g : ℕ → ℕ) (c : Fin (count s)) :=
  Pass.Reduced (n:=count s) sqTotalEnd (row s f g 0 c)
    (firstOut c (low s f g c) (high s f g c))

abbrev middle (s : Shape) (f g : ℕ → ℕ) (c : Fin (count s)) :=
  Pass.Reduced (n:=count s) crossTotalEnd (row s f g 1 c) (crossOut c (high s f g c))

abbrev finalRow (s : Shape) (f g : ℕ → ℕ) (c : Fin (count s)) :=
  Pass.Reduced (n:=count s) lastTotalEnd (row s f g 2 c) (lastOut c)

variable (h : s.Valid) (placed : Placed heap) (buf : Layout s src dst heap)
    (adm : (call s src dst heap).Admits norm_v_kernel)

include h placed buf adm

theorem endOne (one : s.components = 1) (hj : 0 < passes s)
    (ht : blockOf c t) (hz : first s f g c t z) :
    let P := prog s src dst heap
    let A := memoryAt s P.init f g 0
    ∃ u, Lane P t (reads s c) A A z u (writes s 0 t) ∧ finished P t u := by
  change t.1 = c at ht
  subst c
  obtain ⟨x,hx,lead⟩ := hz
  have arg := argsAt h placed buf t f g 0
  obtain ⟨_,q,live⟩ := postSq h placed buf adm arg hj _ _ x
    (liveRow (M:=(prog s src dst heap).init) hj t lead) hx
  obtain ⟨u,seg,stop⟩ := stopFirst arg one live
  exact ⟨u,q.after (seg.toLane (fun _ e => e.elim)) ((independent hj t.1).free t),stop⟩

theorem toCross (two : s.components = 2) (hj : 0 < passes s)
    (ht : blockOf c t) (hz : first s f g c t z) :
    let P := prog s src dst heap
    let A := memoryAt s P.init f g 0
    ∃ u, Lane P t (reads s c) A A z u (writes s 0 t) ∧
      Abs u crossStart.pc (liveAt crossStart (row s f g 1 c t.2) (crossIn c (high s f g c)) t.2) := by
  change t.1 = c at ht
  subst c
  obtain ⟨x,hx,lead⟩ := hz
  have arg := argsAt h placed buf t f g 0
  obtain ⟨_,q,live⟩ := postSq h placed buf adm arg hj _ _ x
    (liveRow (M:=(prog s src dst heap).init) hj t lead) hx
  obtain ⟨u,seg,eq⟩ := nextProduct h arg two (low s f g t.1) (high s f g t.1) _ live
  exact ⟨u,q.after (seg.toLane (fun _ e => e.elim)) ((independent hj t.1).free t),wire.mp eq⟩

theorem toLast (hj : 1 < passes s) (ht : blockOf c t) (hz : middle s f g c t z) :
    let P := prog s src dst heap
    let A := memoryAt s P.init f g 1
    ∃ u, Lane P t (reads s c) A A z u (writes s 1 t) ∧
      Abs u lastStart.pc (liveAt lastStart (row s f g 2 c t.2) (lastIn c) t.2) := by
  change t.1 = c at ht
  subst c
  obtain ⟨x,hx,lead⟩ := hz
  have arg := argsAt h placed buf t f g 1
  obtain ⟨_,q,live⟩ := postCross h placed buf adm arg hj _ x
    (liveRow (M:=(prog s src dst heap).init) hj t lead) hx
  obtain ⟨u,seg,eq⟩ := nextSquare h src dst heap t (high s f g t.1) _ live
  exact ⟨u,q.after (seg.toLane (fun _ e => e.elim)) ((independent hj t.1).free t),wire.mp eq⟩

theorem endThree (hj : 2 < passes s) (ht : blockOf c t) (hz : finalRow s f g c t z) :
    let P := prog s src dst heap
    let A := memoryAt s P.init f g 2
    ∃ u, Lane P t (reads s c) A A z u (writes s 2 t) ∧ finished P t u := by
  change t.1 = c at ht
  subst c
  obtain ⟨x,hx,lead⟩ := hz
  have arg := argsAt h placed buf t f g 2
  obtain ⟨_,q,live⟩ := postLast h placed buf adm arg hj x
    (liveRow (M:=(prog s src dst heap).init) hj t lead) hx
  obtain ⟨u,seg,stop⟩ := stopLast (t:=t) src dst heap
    (M:=memoryAt s (prog s src dst heap).init f g 2) live
  exact ⟨u,q.after (seg.toLane (fun _ e => e.elim)) ((independent hj t.1).free t),stop⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
