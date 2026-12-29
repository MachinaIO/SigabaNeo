import PE.ExpLUT.FFTLevel
import PE.ExpLUT.RunStripeUnit

/-! # The packed product between circuit transfer banks -/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Stripes Stripes.Grid

variable {D : Dims} {κ R v m : ℕ} {p : Plan} {e : Env} {s : Bank D}

set_option maxHeartbeats 4000000 in
theorem core_width : keepsWidth core = true := by decide +kernel

theorem copyRing_run {dst src : String} (hn : e "N" = D.N)
    (s : Bank D) (ht : D.N ≤ cap D p dst) (hf : D.N ≤ cap D p src) :
    ∃ t, Runs D κ p e (copyRing dst src) s t ∧ Preserves s t [dst] ∧
      Has (t dst) 0 D.N (s src) := by
  have fit (b : String) (hb : D.N ≤ cap D p b) : FitsRef D κ p e (ptr b) D.N := by
    change 0 + D.N ≤ cap D p b ∧ _
    exact ⟨by omega,D.N_pos⟩
  refine ⟨_,Runs.copy (sz := "N") hn (fit _ ht) (fit _ hf),?_,?_⟩
  · intro j hj
    exact Function.update_of_ne (by simpa [ptr] using hj) _ _
  · intro j hj
    simp [writeRange,ptr,Index.eval,hj]

theorem core_run {x y : Rg D} (h : Bounds D p e D.e R v)
    (hr : R = 2*v+6) (ready : FlatLeaf.Ready D p e m (4*R+6))
    (hn : e "N" = D.N) (hu : s "U" 0 = 1)
    (hx : Has (s "PX") 0 D.N (Schoolbook.coeff x))
    (hy : Has (s "PX") D.N D.N (Schoolbook.coeff y)) (small : cnorm x ≤ 16) :
    ∃ t, Runs D κ p e core s t ∧ Has (t "PZ") 0 D.N (Schoolbook.coeff (x*y)) := by
  have vol : D.N ≤ 2^R := Nat.pow_le_pow_right (by decide : 0 < 2) (by have := h.depth;omega)
  have lim : D.N ≤ 8 * D.N := by omega
  have inp := vol.trans (h.toRoom.fits (z := "input") (by decide))
  have par := vol.trans (h.toRoom.fits (z := "part") (by decide))
  obtain ⟨a,ra,fa,xa⟩ := copyRing_run (κ := κ) (src := "PX") (p := p) hn s inp lim
  have hp : FitsRef D κ p e (ptr "part") D.N := by
    change 0+D.N ≤ cap D p "part" ∧ _
    exact ⟨by omega,D.N_pos⟩
  have hz : FitsRef D κ p e (ptr "PX" "N") D.N := by
    change e "N"+0+D.N ≤ 8*D.N ∧ _
    exact ⟨by omega,D.N_pos⟩
  let b := writeRange a "part" 0 D.N (fun i => a "PX" (D.N+i))
  have rb : Runs D κ p e (.copy (ptr "part") (ptr "PX" "N") "N") a b := by
    simpa only [b,ptr,Index.eval,Size.eval,hn,List.map_nil,List.sum_nil,Nat.add_zero]
      using Runs.copy (s := a) (sz := "N") hn hp hz
  have fb : Preserves a b ["part"] :=
    fun _ hx => Function.update_of_ne (by simpa using hx) _ _
  have ub : b "U" 0 = 1 := by rw [fb _ (by decide),fa _ (by decide),hu]
  have xb : Saved false b D.N (Schoolbook.coeff x) := by
    intro i hi
    rw [show channel false = "input" from rfl,fb _ (by decide),xa i hi]
    simpa using hx i hi
  have yb' : Saved true b D.N (Schoolbook.coeff y) := by
    intro i hi
    rw [show channel true = "part" from rfl]
    simpa [b,writeRange,hi,fa "PX" (by decide)] using hy i hi
  obtain ⟨c,rc,_,zc⟩ := product_run (κ := κ) h hr ready ub xb yb' small
  obtain ⟨t,rt,_,zt⟩ := copyRing_run (κ := κ) (dst := "PZ") (p := p) hn c lim inp
  refine ⟨t,.cons ra (.cons rb (.cons rc (.cons rt .nil))),?_⟩
  intro i hi
  exact (zt i hi).trans (by simpa [channel] using zc i hi)

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep
