import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionConvert

/-! # Carrying the endpoints through the binary64 fast test -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 49152
set_option maxHeartbeats 8400000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


def site (p : Plan) := p.mode.atSite Screen.Site.first Screen.Site.refill

theorem atFilter (p : Plan) (heap : List Alloc) : Screen.At p.site (p.prog heap) lead := by
  unfold Screen.At
  rw [(p.device heap).code]
  unfold site
  cases p.mode <;> rfl

theorem filterStep (p : Plan) (heap : List Alloc) (M : Mem) (d : Data) (x y : ℕ) :
    Moves (p.prog heap) lead p.readSet blank M M
      (p.filterInput d x y) (p.filterOutput x y (p.quick d x y)) := by
  intro s hs
  have h := Screen.run (p:=d.prefix) (v:=0) (M:=M) (N:=M) (p.atFilter heap)
    (by decide : 0 ≤ 16) (Screen.decisionEnds (leading_lt (p.lower x)) (headUp_lt (p.hiBound x y)))
  have h0 : p.site.index 0 = 0 := by unfold site;cases p.mode <;> rfl
  rw [h0] at h
  obtain ⟨u,g,hu,k⟩ := h s (by
    unfold Screen.Site.start
    apply hs.cut
    · unfold filterInput site
      cases p.mode <;> rfl
    · unfold filterInput site
      cases p.mode <;> exact kept% 3)
  refine ⟨_,g.read (fun _ h => h.elim),(Live.refl hu.safe).cut (hu.pc.trans ?_) ⟨?_,?_⟩⟩
  · unfold Screen.Site.result site
    cases p.mode <;> rfl
  · exact hu.reg _ _ (by unfold Screen.Site.result quick site screenLo screenHi;cases p.mode <;> rfl)
  · apply hs.save k
    · unfold keepDigits site contractWords later
      cases p.mode <;> rfl
    · unfold keepDigits filterInput contractWords later
      unfold keepDigits contractWords later
      cases p.mode
      · exact kept% 9
      · exact kept% 37

theorem Link.filtered {y : ℕ} {F : Mem} (b : p.Link heap d) (vis : p.Visible heap M)
    (sum : p.Holds M 16 11 x)
    (finish : ∀ N, p.Visible heap N → p.Holds N 16 11 x →
      (p.mode = .refill → p.Holds N 43 6 d.ticket) →
      p.Post heap N F (p.filterOutput x y (p.quick d x y))) :
    p.Post heap M F (p.preCoin x y) := by
  have enter (N : Mem) (u : p.Visible heap N) (g : p.Holds N 16 11 x)
      (k : p.mode = .refill → p.Holds N 43 6 d.ticket) : p.Post heap N F (p.filterInput d x y) :=
    (finish N u g k).pre (p.filterStep heap N d x y) (fun _ t => t.elim) (fun _ _ _ => rfl)
  cases e : p.mode with
  | first =>
    exact (enter _ vis sum (fun a => by cases e.symm.trans a)).before
      (b.firstCoin e vis.same x y) (fun _ => id)
  | refill =>
    exact (enter _ (vis.fill 43 6 d.ticket) (sum.far (.inl (by decide)) _)
        (fun _ => p.filled _ _ _ _)).fill
      (b.nextCoin e vis.same x y) (fun _ => id) (by rw [p.space e];decide)
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
