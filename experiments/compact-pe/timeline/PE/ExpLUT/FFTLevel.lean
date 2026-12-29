import PE.ExpLUT.FFTForward
import PE.ExpLUT.WordNegate

/-!
# A data-independent butterfly clock for a short-by-long ring product

The forward and reverse traversals use the same recorded geometry. Each
clock tick runs one butterfly and selects both boundary changes by word.
Only the last live tier reaches the eight-cell base products.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Stripes FlatTree

variable {D : Dims} {κ R r v : ℕ} {p : Plan} {e : Env} {s : Bank D}

theorem negation_ok : Timeline.NegationSpec D κ p r R v WordNegate.node := by
  intro e s g x h alloc hg hd hu hc hp hx c y
  obtain ⟨t,rt,ft,xt⟩ := WordNegate.runs (κ := κ) hg hd h alloc hu hc hp hx c y
  exact ⟨t,rt,Timeline.Stable.of_frame ft,ft _ (by decide),xt⟩

theorem product_run {x y : Rg D} {m : ℕ} (h : Bounds D p e D.e R v)
    (_hr : R = 2*v+6) (ready : FlatLeaf.Ready D p e m (4*R+6))
    (hu : s "U" 0 = 1) (hx : Saved false s D.N (Schoolbook.coeff x))
    (hy : Saved true s D.N (Schoolbook.coeff y)) (small : cnorm x ≤ 16) :
    ∃ t, Runs D κ p e product s t ∧ t "U" 0 = 1 ∧
      Saved false t D.N (Schoolbook.coeff (x*y)) := by
  have alloc : 2^R ≤ span p := by rw [← h.f,ready.length]; exact ready.space
  have hb (i : ℕ) (hi : i < D.N) : zabs (Schoolbook.coeff x i) < 2^5 := by
    rw [Schoolbook.coeff, dite_eq_left hi]
    exact ((zabs_coeffs_le_cnorm _ _).trans small).trans_lt (by decide)
  obtain ⟨t,rt,ut,out⟩ := Timeline.both_run (κ := κ)
    (Timeline.forward_ok negation_ok) h alloc ready hu hx hy hb
  have val := output_column small out
  refine ⟨t,rt,ut,?_⟩
  intro j hj
  rw [Nat.zero_add,Schoolbook.coeff,dite_eq_left hj,← val,altCoeff _ _ _ (by omega),
    ite_eq_left hj,ite_eq_right (by simp),sub_zero]
  rfl

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep
