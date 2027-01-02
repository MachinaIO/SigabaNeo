import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFetch

/-! # Grid-stride iteration and the input of the first shuffle -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 32768
set_option maxHeartbeats 6000000


variable {s : Shape} {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M : Mem}
  {m : Mode} {a n j i x k : ℕ} {y : ℤ} {f : ℕ → ℤ}

theorem readAll (hc : (P.env t).code = m.code) (h : s.Valid)
    (b : Fetch s a j f (P.env t) R M) (hk : k < s.tiles) (n i x : ℕ) (y : ℤ) :
    Through P t R blank M (m.fetch s a n i j x k y) M
      (m.loaded a n i j x (y + subtotal s.tiles f k)) := by
  suffices run : ∀ bnd : ℕ, ∀ u < s.tiles, s.tiles-u < bnd → ∀ y,
      Through P t R blank M (m.fetch s a n i j x u y) M
        (m.loaded a n i j x (y+subtotal s.tiles f u)) from run _ k hk (Nat.lt_succ_self _) y
  intro bnd
  induction bnd with
  | zero => intro u _ hu;omega
  | succ bnd ih =>
    intro k hk fuel y
    have first := readOne hc h b hk n i x y
    rw [active hk,← add_assoc]
    by_cases more : k+256 < s.tiles
    · rw [ite_eq_left more] at first
      exact first.chain (ih _ more (by omega) _)
    · rw [ite_eq_right more] at first
      rw [idle (by omega : s.tiles ≤ k+256),add_zero]
      exact first

theorem fetchLane (hc : (P.env t).code = m.code) (h : s.Valid) (b : Fetch s a j f (P.env t) R M)
    (ha : a < 2^64) (hn : n ≤ 11) (hj : j < 11) (hi : i < 256)
    {z : Thread} (hz : Scalar.Live z (m.loop a n j x i)) :
    ∃ w, Lane P t R M M z w blank ∧
      Abs w m.partials.pc (Pass.liveAt m.partials (subtotal s.tiles f i) (m.frame a n j x) i) := by
  have start := beginRead hc h b hi n x
  have path : Through P t R blank M (m.loop a n j x i) M
      (m.loaded a n i j x (subtotal s.tiles f i)) := by
    by_cases skip : s.tiles ≤ i
    · rw [ite_eq_left skip] at start
      rw [idle skip]
      exact start
    rw [ite_eq_right skip] at start
    have last := readAll hc h b (by omega : i < s.tiles) n i x 0
    rw [zero_add] at last
    exact start.chain last
  obtain ⟨w,q,hw⟩ := path.receive hz M
  refine ⟨w,q,wire.mp ?_⟩
  rw [partial_wire m ha hn hj x hi]
  exact hw


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
