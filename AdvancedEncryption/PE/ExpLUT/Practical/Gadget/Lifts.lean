import PE.ExpLUT.Practical.Gadget.Paths

/-! Integer completion of the adaptive transcript and reduction modulo q.
The high digits are unchanged. Each lane's radix sum uniquely recovers its lift. -/
namespace AdvancedEncryption.ExpLUT.Practical.Gadget
open PreimageSampling GPV CenterError Compact ConcreteTV SpectralSampler
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1400000
variable {p : Params}

def complete (h : p.AlgOK) (v : R p) (y : Path p) : Path p :=
  fun e => finishDigit v (state h y) e.1 e.2.2 e.2.1

def reduce (h : p.AlgOK) (x : Path p) : Digits p := fun j k =>
  let pair := (layout h).symm j
  (x (pair.1,k,pair.2) : ZMod p.q)

def radix (x : Path p) (i : Tower p) (k : Fin p.n) :=
  ∑ j : Place p, (p.betaG:ℤ)^j.val * x (i,k,j)

def residue (v : R p) (i : Tower p) (k : Fin p.n) : ℤ :=
  ((v k).val : ZMod (p.qPrimes.get i)).val

theorem prime_pos (h : p.AlgOK) (i : Tower p) : 0 < p.qPrimes.get i :=
  (h.2.1.2.2.2.2.2.2 _ (List.mem_append_left _ (p.qPrimes.get_mem i))).1.pos

theorem complete_high (h : p.AlgOK) (v : R p) (y : Path p)
    (i : Tower p) (k : Fin p.n) (j : Place p) (hj : j.val ≠ 0) :
    complete h v y (i,k,j) = y (i,k,j) := by
  simp [complete, finishDigit, state, hj]

theorem complete_sum (h : p.AlgOK) (v : R p) (y : Path p)
    (i : Tower p) (k : Fin p.n) :
    radix (complete h v y) i k = residue v i k + (p.qPrimes.get i:ℤ) * y (i,k,first h) :=
  digit_sum (places h) v (state h y) i k

theorem complete_injective (h : p.AlgOK) (v : R p) : Function.Injective (complete h v) := by
  intro y y' hy
  funext ⟨i,k,j⟩
  by_cases hj : j.val = 0
  · have he := congrArg (fun x => radix x i k) hy
    rw [complete_sum, complete_sum, add_right_inj] at he
    rw [show j = first h from Fin.ext hj]
    exact mul_left_cancel₀ (by exact_mod_cast (prime_pos h i).ne') he
  · rw [← complete_high h v y i k j hj, ← complete_high h v y' i k j hj, hy]

theorem reduce_apply (h : p.AlgOK) (x : Path p) (i : Tower p) (k : Fin p.n) (j : Place p) :
    reduce h x (layout h (i,j)) k = (x (i,k,j) : ZMod p.q) := by
  simp [reduce]

theorem reduce_iff (h : p.AlgOK) (x : Path p) (z : Digits p) :
    z = reduce h x ↔ ∀ e : Event p, z (layout h (e.1,e.2.2)) e.2.1 = (x e : ZMod p.q) := by
  constructor
  · rintro rfl ⟨i,k,j⟩
    exact reduce_apply h x i k j
  · intro hz
    funext j k
    obtain ⟨⟨i,d⟩,rfl⟩ := (layout h).surjective j
    exact (hz (i,k,d)).trans (reduce_apply h x i k d).symm

private theorem project_radix [NeZero p.q] (h : p.AlgOK) (x : Path p)
    (i : Tower p) (k : Fin p.n) :
    (radix x i k : ZMod (p.qPrimes.get i)) =
      (residue (G (reduce h x)) i k : ZMod (p.qPrimes.get i)) := by
  let F := ZMod.castHom (show p.qPrimes.get i ∣ p.q from
    List.dvd_prod (p.qPrimes.get_mem i)) (ZMod (p.qPrimes.get i))
  have ht (v : R p) : (residue v i k : ZMod (p.qPrimes.get i)) = F (v k) := by
    have : NeZero (p.qPrimes.get i) := ⟨(prime_pos h i).ne'⟩
    rw [residue, Int.cast_natCast, ZMod.natCast_zmod_val, ← map_natCast F,
      ZMod.natCast_zmod_val]
  rw [ht, G, ← (layout h).sum_comp, Fintype.sum_prod_type, Finset.sum_apply, map_sum,
    Finset.sum_eq_single i]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, radix, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [reduce_apply]
    change _ = F ((crtWeight p (position p i j) : ZMod p.q) * _)
    rw [weight_eq, map_mul, map_mul, project h.2.1 (p.qPrimes.get_mem i)
      (p.qPrimes.get_mem i), ite_eq_left rfl, one_mul, map_pow, map_natCast, map_intCast,
      Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  · intro l _ hl
    rw [Finset.sum_apply, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    change F ((crtWeight p (position p l j) : ZMod p.q) * _) = 0
    rw [weight_eq, map_mul, map_mul, project h.2.1 (p.qPrimes.get_mem i)
      (p.qPrimes.get_mem l), ite_eq_right (fun e => hl (h.2.1.2.2.1.of_append_left.get_inj_iff.mp e.symm)),
      zero_mul, zero_mul]
  · simp

theorem complete_range [NeZero p.q] (h : p.AlgOK) (x : Path p) :
    x ∈ Set.range (complete h (G (reduce h x))) := by
  let v := G (reduce h x)
  have ex (i : Tower p) (k : Fin p.n) :
      ∃ t : ℤ, radix x i k = residue v i k + p.qPrimes.get i * t := by
    have hd : (p.qPrimes.get i:ℤ) ∣ radix x i k - residue v i k := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
      exact project_radix h x i k
    obtain ⟨t,he⟩ := hd
    exact ⟨t,by omega⟩
  choose t ht using ex
  let y : Path p := fun e => if e.2.2.val = 0 then t e.1 e.2.1 else x e
  have high (i : Tower p) (k : Fin p.n) (j : Place p) (hj : j.val ≠ 0) :
      complete h v y (i,k,j) = x (i,k,j) := by
    rw [complete_high h v y i k j hj]
    exact ite_eq_right hj
  refine ⟨y, ?_⟩
  funext ⟨i,k,j⟩
  by_cases hj : j.val = 0
  · have he : radix (complete h v y) i k = radix x i k := by
      rw [complete_sum, ht]
      rfl
    unfold radix at he
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ (fun b : Place p => (p.betaG:ℤ)^b.val*x (i,k,b))
          (Finset.mem_univ j)] at he
    have he' : (∑ b ∈ Finset.univ.erase j, (p.betaG:ℤ)^b.val*complete h v y (i,k,b)) =
        ∑ b ∈ Finset.univ.erase j, (p.betaG:ℤ)^b.val*x (i,k,b) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [high i k b (fun e => (Finset.mem_erase.mp hb).1 (Fin.ext (e.trans hj.symm)))]
    rw [he', add_left_inj, hj, pow_zero, one_mul, one_mul] at he
    exact he
  · exact high i k j hj

theorem exact_apply (P : Profile p) (v : R p) (z : Digits p) :
    exactG P v z = ∑' y : Path p,
      if z = reduce P.ok (complete P.ok v y) then ∏ e, pathProb P v y e else 0 := by
  classical
  rw [exactG, sampleG, PMF.map_apply]
  have inj : Function.Injective (state P.ok) :=
    Function.LeftInverse.injective (g := read) (read_state P.ok)
  rw [← inj.tsum_eq]
  · apply tsum_congr
    intro y
    rw [transcript_apply]
    have he : finish P.ok v (state P.ok y) = reduce P.ok (complete P.ok v y) := rfl
    rw [he]
    split <;> simp_all
  · intro d hd
    have hn : exactTranscript P.gadget v d ≠ 0 := by
      intro hz
      apply hd
      simp [hz]
    have hc := canonical_steps (fun e d => scalar (positive P.gadget e) (exactCenter v e d))
      (schedule p) ⟨0,0⟩ (by intro i j k _; rfl) d ((PMF.mem_support_iff _ _).mpr hn)
    exact ⟨read d, state_read P.ok d hc⟩

end
end AdvancedEncryption.ExpLUT.Practical.Gadget
