import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVEnter
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVProgress

/-! # Grid execution of the vector update and the full vector norm -/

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


theorem block (h : s.Valid) (placed : Placed heap) (buf : Layout s src dst heap)
    (adm : (call s src dst heap).Admits norm_v_kernel)
    (dev : Device (prog s src dst heap) norm_v_kernel.body)
    (data : Data s (prog s src dst heap).init f g) (c : Fin (count s)) :
    let P := prog s src dst heap
    Closed P c (input s) (touched (save s) (outputs s) c) (after s P.init f g) := by
  let P := prog s src dst heap
  let a := low s f g c
  let b := high s f g c
  let m := memoryAt s P.init f g
  have hc := tile64 h c
  have j0 : 0 < passes s := by unfold passes; split <;> decide
  have snap (i : ℕ) : Snapshot c (row s f g i c) (m i) := snapshot c
  have begin := firstTree h placed buf adm dev (privateVec s) data (vector (M:=P.init) (j:=0)) c
  obtain ⟨r,run,hr⟩ := begin.publish (q:=243) dev (privateVec s) rfl (storeFirst dev hc (snap 0) a b)
  have start := openGrid run
  have ready : Pass.Ready P c ⟨r,m 0⟩ (reads s c) (first s f g c) :=
    (readSq dev hc (z:=⟨r,m 0⟩) (snap 0) a b hr).inputs (fun _ => .inl)
  by_cases one : s.components = 1
  · obtain ⟨u,step,stop⟩ := ready.finish (N:=m 0) dev (independent j0 c)
      (fun _ ht _ e => endOne h placed buf adm one j0 ht e)
    exact start.done (by simp [passes,one]) step stop
  · have two : s.components = 2 := by have := s.components_range; omega
    have j1 : 1 < passes s := by simp [passes,one]
    have j2 : 2 < passes s := by simp [passes,one]
    have p := ready.reduce (N:=m 0) (v:=row s f g 1 c) dev (independent j0 c)
      rfl rfl (crossTree c b) (fun _ ht _ e => toCross h placed buf adm two j0 ht e)
    obtain ⟨u,step,hu⟩ := p.republish (q:=452) dev (independent j0 c) rfl rfl
      (fun _ a _ => stable a) (storeCross dev hc (snap 1) b)
    have mid := start.extend step
    have again : Pass.Ready P c ⟨u,m 1⟩ (reads s c) (middle s f g c) :=
      (readCross dev hc (z:=⟨u,m 1⟩) (snap 1) b hu).inputs (fun _ => .inl)
    have q := again.reduce (N:=m 1) (v:=row s f g 2 c) dev (independent j1 c)
      rfl rfl (lastTree c) (fun _ ht _ e => toLast h placed buf adm j1 ht e)
    obtain ⟨v,next,hv⟩ := q.republish (q:=648) dev (independent j1 c) rfl rfl
      (fun _ a _ => stable a) (storeLast dev hc (snap 2))
    have last := mid.extend next
    have done : Pass.Ready P c ⟨v,m 2⟩ (reads s c) (finalRow s f g c) :=
      (readLast dev hc (z:=⟨v,m 2⟩) (snap 2) hv).inputs (fun _ => .inl)
    obtain ⟨w,fin,stop⟩ := done.finish (N:=m 2) dev (independent j2 c)
      (fun _ ht _ e => endThree h placed buf adm j2 ht e)
    exact last.done (by simp [passes,one]) fin stop

theorem run (h : s.Valid) (placed : Placed heap) (buf : Layout s src dst heap)
    (adm : (call s src dst heap).Admits norm_v_kernel)
    (data : Data s (prog s src dst heap).init f g) :
    let P := prog s src dst heap
    Total P 1 (fun z => Ended P z ∧ z.mem = after s P.init f g) (initial P) := by
  have dev : Device (prog s src dst heap) norm_v_kernel.body :=
    device (op:=SampleOp.normV) (x:=s.tiles) (y:=1) (args:=[s.packed,src,dst])
      (d:=norm_v_kernel) rfl
  refine allBlocks (separate s) (block h placed buf adm dev data) ?_ (fun _ => unchanged)
  rintro c l ((⟨t,_,a⟩ | ⟨_,a⟩) | ⟨_,_,_,_,rfl⟩)
  · obtain ⟨_,_,_,rfl⟩ := savedAt a
    rfl
  · obtain ⟨_,_,rfl⟩ := owns a
    rfl
  · rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
