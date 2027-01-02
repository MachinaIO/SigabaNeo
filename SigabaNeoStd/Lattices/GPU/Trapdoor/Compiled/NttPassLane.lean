import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttPairInv
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttPairFwd

/-! # All butterfly iterations between two block barriers -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform SigabaNeo.Lattices.NTT

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


theorem butterflyLane (u : Setup b d heap t.1) (hj : j < b.n.log2) (hi : i < b.n/2)
    (s : Thread) (live : Live s (Frame.pass b d t (2^j) i)) :
    ∃ z, Lane (b.prog heap) t (d.pairRead b j i) (d.stageAt b heap j) (d.stageAt b heap (j+1))
      s z (d.pairAt b (b.gap j) i) ∧ Live z (Frame.pass b d t (2^j) (i+256)) := by
  rw [Frame.pass,ite_eq_left hi] at live
  obtain ⟨x,step,hx⟩ : ∃ x, Lane (b.prog heap) t (d.pairRead b j i)
      (d.stageAt b heap j) (d.stageAt b heap (j+1)) s x (d.pairAt b (b.gap j) i) ∧
      Live x (Frame.next b d t j i) := by
    split at live
    · rename_i inv
      exact (pairInvCalc u hj hi inv).send (pairInvSend u hj hi inv) live
    · rename_i dir
      have fwd : b.inv = false := by simpa using dir
      obtain ⟨x,low,hx⟩ := pairFwdFirst u hj hi fwd _ live
      obtain ⟨y,high,hy⟩ := pairFwdLast u hj hi fwd _ hx
      rw [pairLocations]
      exact ⟨y,low.follow high (fun _ => .inl) (fun l w =>
        u.free.protect l ⟨_,(u.valid.split hj).inside hi false,w⟩),hy⟩
  obtain ⟨y,last,hy⟩ := (nextPair u.valid hi (t:=t) (heap:=heap) (M:=d.stageAt b heap j)).receive hx
    (d.stageAt b heap (j+1))
  exact ⟨y,step.pureEnd last,hy⟩

theorem passLane (u : Setup b d heap t.1) (hj : j < b.n.log2)
    {s : Thread} (live : Live s (Frame.beginStep b d t (2^j))) :
    let f := d.pairAt b (b.gap j)
    ∃ z, Lane (b.prog heap) t (Stride.reads (d.readOnly b) f (b.n/2) 256 t.2)
      (d.stageAt b heap j) (d.stageAt b heap (j+1)) s z (Stride.stripe f (b.n/2) 256 t.2) ∧
      Live z (Frame.settled b d t (j+1)) := by
  let M := d.stageAt b heap j
  let N := d.stageAt b heap (j+1)
  obtain ⟨x,a,hx⟩ := (enterPairs u.valid hj (heap:=heap) (M:=M)).receive live N
  obtain ⟨y,k,hy⟩ := (u.free.two (u.valid.split hj)).loop (P:=b.prog heap) (t:=t) (M:=M) (N:=N)
    (m:=256) (by decide) (fun i x => Live x (Frame.pass b d t (2^j) i))
    (fun x => Live x (Frame.endStep b d t (2^j)))
    (fun i hi => butterflyLane u hj hi) (by
      intro i hi x live
      rwa [Frame.pass,ite_eq_right (not_lt.mpr hi)] at live) hx
  have endAt := (nextStep u.valid hj (t:=t) (d:=d) (heap:=heap) (M:=M)).chain (settle u.valid hj)
  obtain ⟨z,last,hz⟩ := endAt.receive hy N
  exact ⟨z,((a.read (fun _ e => e.elim)).before k).pureEnd last,hz⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
