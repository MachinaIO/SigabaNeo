import PE.ExpLUT.FFTCore
import PE.ExpLUT.RunStripeTransfers
import PE.ExpLUT.RunStripePack
import PE.ExpLUT.RunStripeImport
import PE.ExpLUT.RunStripeExport
import PE.ExpLUT.RunStripeUnit

/-!
# Running one complete transform on the encryption store

The first two rings in the source block are the short factor and the
public column. The other six rings may be arbitrary. Only the first
output ring will be read. All work in the intervening bank is charged.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

variable {D : Dims} {κ S : ℕ} {p a : Plan} {e : Env}
  {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
  {H : Handler m} {s : Bank D} {v w : Store} {σ : RB → ℕ → Rg D}

def Available (D : Dims) (a : Plan) (v : Store) := ∃ s : Bank D, Stored a s v

def Outside (v w : Store) : Prop :=
  ∀ z, (∀ b : RB, b.name ≠ z) → z ∉ scratchNames → w.lookup z = v.lookup z

theorem Available.keep (av : Available D a v)
    (h : ∀ z, (∀ b : RB, b.name ≠ z) → w.lookup z = v.lookup z) : Available D a w := by
  obtain ⟨s,hs⟩ := av
  exact ⟨s,fun z hz => (h z fun b he => rb_disjoint b (he.symm ▸ hz)).trans (hs z hz)⟩

theorem Frame.rep (h : Frame v w) (hr : Rep D κ v σ) : Rep D κ w σ :=
  fun b => (h _ (rb_disjoint b)).trans (hr b)


abbrev inner := Sweep.arena

structure Geometry (D : Dims) (κ : ℕ) (p a : Plan) (e : Env) : Prop where
  outer : Ready p D e
  layout : ∃ R v n, Sweep.Bounds D a e D.e R v ∧ R = 2*v+6 ∧
    FlatLeaf.Ready D a e n (4*R+6)

set_option maxHeartbeats 3000000 in
theorem schedule_run (hb : BuffersOK S) (hp : Geometry D κ p a e) (hc : H.coins 0 = pure [])
    (f : Mem D) (x y : Rg D) (hx : Has f (56 * D.N) D.N (Schoolbook.coeff x))
    (hy : Has f (57 * D.N) D.N (Schoolbook.coeff y)) (hshort : cnorm x ≤ 16)
    (v : Store) (σ : RB → ℕ → Rg D) (hr : Rep D κ v (storeX D σ f))
    (hav : Available D a v) (ho : σ .one 0 = 1) :
    ∃ w g, (Node.runAll (explutCircuit S) κ H fullSchedule e v : m Store) = pure w ∧
      Rep D κ w (storeX D σ g) ∧ Has g (52 * D.N) D.N (Schoolbook.coeff (x*y)) ∧
      Available D a w ∧ Outside v w := by
  obtain ⟨R,v0,n,h,he,leaf⟩ := hp.layout
  obtain ⟨s,hs⟩ := hav
  obtain ⟨w₁,r₁,h₁,l₁⟩ := import_stripe pack_stripe (H := H) (b := "PX") (base := 56)
    hb hp.outer (by decide) (by decide) hs hr
  obtain ⟨w₂,r₂,h₂,l₂⟩ := unit_stripe (H := H) hb hp.outer.k h₁ (l₁.rep hr)
    (by simp [storeX,ho])
  let a₀ := put (Function.update s "PX" (fun i => f (56*D.N+i))) "U" 0 1
  have fx : Has (a₀ "PX") 0 D.N (Schoolbook.coeff x) := by
    intro i hi
    simpa [a₀,put] using hx i hi
  have fy : Has (a₀ "PX") D.N D.N (Schoolbook.coeff y) := by
    intro i hi
    simpa [a₀,put,← add_assoc,show 56*D.N + D.N = 57*D.N by omega] using hy i hi
  obtain ⟨t,rt,ht⟩ := Sweep.core_run (κ := κ) h he leaf hp.outer.n
    (s := a₀) (by simp [a₀,put]) fx fy hshort
  obtain ⟨w₃,r₃,h₃,l₃⟩ := lower_runs copy_bank (binary_bank read_bank write_bank)
    (digit_bank read_bank write_bank) (select_bank read_bank write_bank)
    hb hc rt hp.outer.k Sweep.core_width w₂ h₂
  have lk := (l₁.trans l₂).trans l₃
  obtain ⟨w,g,r₄,h₄,hg,_,l₄⟩ := export_stripe pack_stripe (S := S) (H := H) hp.outer h₃ (lk.rep hr)
  refine ⟨w,g,?_,h₄,?_,⟨t,?_⟩,?_⟩
  · simp only [fullSchedule,Node.runAll_cons,Node.runAll_nil,r₁,r₂,r₃,r₄,
      LawfulFailure.pure_eq,pure_bind]
  · intro i hi
    exact (hg i (by omega)).trans (by simpa using ht i hi)
  · intro b hb'
    rw [l₄ _ (by rintro rfl; revert hb'; decide),h₃ _ hb']
  · intro b hn hs'
    rw [l₄ _ (Ne.symm (hn .x1)),lk _ hs']

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
