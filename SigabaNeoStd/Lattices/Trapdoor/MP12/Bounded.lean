import SigabaNeoStd.Lattices.Trapdoor.MP12.RowProfile

/-!
# Composing finite perturbation and gadget stages

The result is a vector of integers, before reduction modulo q. Requests that
run out of proposals or gadget coins return `none`. Both failures are
included in the statistical distance.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open scoped ENNReal
noncomputable section

open Cslib Cslib.Probability Matrix
open scoped Matrix

variable {N m w q b η ta tt : ℕ} {s g : ℝ}

section Generic

variable {a k : ℕ} (A : Matrix (Fin a) (Fin m) (ZMod q)) (X : Integral m k)
  (u : Fin a → ZMod q)

/-- Apply the online correction once. No gadget coins are needed after a failure. -/
def online (draw : (Fin a → ZMod q) → PMF (Option (ZV k))) :
    Option (ZV m) → PMF (Option (ZV m))
  | none => PMF.pure none
  | some p => (draw (u - syn A p)).map (Option.map fun z ↦ p + X *ᵥ z)

theorem online_correct {G : ZV k → Fin a → ZMod q}
    (hx : Represents A X G) {draw : (Fin a → ZMod q) → PMF (Option (ZV k))}
    (hc : ∀ v z, some z ∈ (draw v).support → G z = v)
    (p : PMF (Option (ZV m))) {x : ZV m} (h : some x ∈ (p.bind (online A X u draw)).support) :
    syn A x = u := by
  obtain ⟨y, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  cases y with
  | none => simp [online] at hy
  | some v =>
    rw [online] at hy
    obtain ⟨z, hz, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    cases z with
    | none => cases he
    | some z =>
      cases he
      rw [syn_add, hx, hc _ _ hz, add_sub_cancel]

theorem online_close {p : PMF (Option (ZV m))}
    {draw : (Fin a → ZMod q) → PMF (Option (ZV k))}
    {ref : (Fin a → ZMod q) → PMF (ZV k)} {δ γ : ℝ≥0∞}
    (h : Gap (realM X) s g) (hp : CloseTo p (h.perturb.map some) δ)
    (hc : ∀ v, CloseTo (draw v) ((ref v).map some) γ) :
    CloseTo (p.bind (online A X u draw)) ((samplePre A X h ref u).map some) (δ + γ) := by
  let f := online A X u (fun v ↦ (ref v).map some)
  have hm : (h.perturb.map some).bind f = (samplePre A X h ref u).map some := by
    rw [PMF.bind_map, samplePre, PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext y
    simp only [f, Function.comp_def, online, PMF.map_comp]
    rfl
  rw [← hm]
  refine hp.bind ?_
  rintro (_ | v) _
  · exact (CloseTo.refl _).mono bot_le
  · exact (hc _).map _

end Generic

namespace Profile.Generated

abbrev Coordinates (w : ℕ) := ZV (flatRows (Fin 136 ⊕ Fin w) 1024)

variable {a : Public w} {t : Secret w} (h : Generated b a t)

def drawDigits (v : Fin (flatRows Unit 1024) → ZMod 2013265921) :=
  sampleG (widths h.base h.cover) (digitOrder 1024 (Equiv.punitProd (Fin w))) v

end Profile.Generated

end
end SigabaNeo.Lattices.Trapdoor.MP12
