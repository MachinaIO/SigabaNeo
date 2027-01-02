import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPublish

/-! # Atomic reporting followed by the in-place output pass -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Octet

set_option maxRecDepth 56000
set_option maxHeartbeats 8000000


namespace Plan
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}

variable {cap flag : ℕ} {report : p.Id → ℕ} {prop d : ℕ → ℕ}

def failedAt (p : Plan) (k x i : ℕ) :=
  p.returnPoint k i (bit (decide (p.prime ≤ x))) 1

theorem prepareError (f : Source p heap tape M) (u : p.Id)
    (b : Word.At M 3 p.s.drawStatus 4 flag) (hs : Live s (p.failedAt k x 0)) :
    ∃ z, Lane (p.prog heap) u p.common M M s z blank ∧ Live z (p.atom k (p.error x flag)) := by
  obtain ⟨a,pa,ha⟩ := (errorCase f u k _).receive hs M
  obtain ⟨c,pc,hc⟩ := (chooseMessage f u k x b).receive ha M
  obtain ⟨z,pz,hz⟩ := (findStatus f u k _).receive hc M
  exact ⟨z,pa.before (pc.before pz),hz⟩

theorem failedExit (f : Source p heap tape M) (hk : k < p.s.n) (u : p.Id)
    (b : Word.At M 3 p.s.drawStatus 4 flag) (propAt : ArrayAt M 3 0 8 p.s.coords prop)
    (out : p.published N k (fun _ => 0) prop)
    (hs : Live s (p.failedAt k x 0)) (val : report u = p.error x flag) (le : report u ≤ cap)
    (read : ∀ l, p.reading k l → R l) (free : ∀ l, p.status.owns l → ¬R l) :
    Maximum.Run (p.prog heap) (· = u) 0 p.status cap report R (p.regionOf k) ⟨fun _ => s,M⟩ N := by
  obtain ⟨z,pre,hz⟩ := prepareError f u b hs
  have addr := f.regions.status.generic f.placed f.adm ordinary rfl u.1 u.2 (by decide)
    (by decide : 0 < 1)
  rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero] at addr
  have atStatus : ((p.prog heap).env u).bytes .generic 4 4 (p.addr.out+p.s.outStatus) =
      some p.status.locs := Word.single_bytes addr
  have lt : p.addr.out+p.s.outStatus < 2^64 := by have := f.regions.status.end_le f.placed;omega
  have pc : z.pc = 107 := hz.pc
  have ptr : z.val ((p.prog heap).env u) (.disp 108 64 0) = some (p.addr.out+p.s.outStatus) :=
    hz.src (congrArg some (disp_eq lt))
  have src : z.val ((p.prog heap).env u) (.reg 84) = some (p.error x flag) := hz.src rfl
  refine Maximum.Run.afterMax (dest:=109) (sp:=.generic)
    (pre.read fun _ a => read _ (.inl a)) hz.safe (by rw [pc];rfl)
    ptr src (p.error_lt x b.1) atStatus (fun _ => clearOfStatus f.valid hk) free val (val ▸ le) ?_
  intro old
  have a : Live (z.set 109 old.val).adv (p.accumulated k 108) :=
    (hz.update 109 old.val).adv.cut rfl (kept% 9)
  obtain ⟨y,l,e⟩ := publishZero f u hk propAt out a
  exact ⟨y,l.read read,e⟩

theorem successfulExit (f : Source p heap tape M) (hk : k < p.s.n) (u : p.Id)
    (propAt : ArrayAt M 3 0 8 p.s.coords prop) (digits : p.blockAt M k d)
    (out : p.published N k d prop)
    (hs : Live s (p.success k 0)) (val : report u = 0)
    (read : ∀ l, p.reading k l → R l) :
    Maximum.Run (p.prog heap) (· = u) 0 p.status cap report R (p.regionOf k) ⟨fun _ => s,M⟩ N := by
  obtain ⟨a,pre,ha⟩ := (okCase f u k).receive hs N
  obtain ⟨z,l,hz⟩ := publishAll f u hk digits propAt out ha
  exact Maximum.Run.singleLane ((pre.read fun _ h => read _ (.inl h)).before (l.read read))
    hz (fun _ => clearOfStatus f.valid hk) val

theorem leaveAt (u : p.Id) (ne : lane u ≠ 0) (k x : ℕ) (d : Option (ℕ → ℕ)) :
    Through (p.prog heap) u blank blank M (p.finalSite k x d (lane u)) M done := by
  have hc : Screen.At .gadget (p.prog heap) u := rfl
  unfold finalSite
  split
  · exact leave hc (lane_lt u) ne
  cases d <;> exact leave hc (lane_lt u) ne

theorem inactiveExit (u : p.Id) (ne : lane u ≠ 0) {d : Option (ℕ → ℕ)}
    (hs : Live s (p.finalSite k x d (lane u))) (val : report u = 0) :
    Maximum.Run (p.prog heap) (· = u) 0 p.status cap report R blank ⟨fun _ => s,M⟩ N := by
  obtain ⟨a,pre,ha⟩ := (leaveAt (heap:=heap) (M:=M) u ne k x d).receive hs N
  obtain ⟨z,l,hz⟩ := exit (p:=p) (heap:=heap) (u:=u) (M:=M) (N:=N) ha
  exact Maximum.Run.singleLane ((pre.before l).read (fun _ h => h.elim))
    hz (fun _ h => h.elim) val

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
