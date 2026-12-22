import PE.ExpLUT.Practical.PackedEval.Coins
import PE.ExpLUT.Practical.PackedEval.Encrypt

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
open BlockSampler
variable {f : Factors} {q : Query} {s : ℕ} {w : List Bool} {big : Bool} {X : Model big}

def Small (big : Bool) (X : Model big) (k : ℕ) :=
  ∀ i : Fin N, ∃ z : ℤ, |z| ≤ k ∧ X i = z

theorem small_noise (h : noiseAt f w big s = some X) : Small big X 31 := by
  rw [noiseAt,noisePoly,ite_eq_right (by decide +kernel : calendar.sigmaChi ≠ 0)] at h
  intro i
  have hz := gather_at h i
  simp only [bind,Option.bind_eq_some_iff,Option.any] at hz
  obtain ⟨z,_,he⟩ := hz
  split at he
  · cases he
  · rename_i hh
    refine ⟨z,?_,(Option.some.inj he).symm⟩
    rw [← Int.natCast_natAbs]
    simp only [decide_eq_true_eq] at hh
    omega

theorem ternary_lt (h : bounded w s 3 = some a) : a<3 := by
  unfold bounded at h
  generalize List.range 128 = l at h
  induction l with
  | nil => contradiction
  | cons k l ih =>
    simp only [List.findSome?_cons] at h
    split at h
    · rename_i u he
      obtain rfl := Option.some.inj h
      split at he
      · contradiction
      · exact Option.some.inj he ▸ Nat.mod_lt _ (by decide)
    · exact ih h

theorem small_secret (h : Coins q f w) : Small true q.s 1 := by
  intro i
  have hv := h.secret i
  simp only [ternary,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at hv
  obtain ⟨v,hv,he⟩ := hv
  have := ternary_lt hv
  refine ⟨(v:ℤ)-1,by rw [abs_le];omega,?_⟩
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_one]
  exact he.symm

theorem signed_input (hx : Small big X k) (hk : k≤31) :
    ∃ x : IP, (∀ i, |x i| ≤ k) ∧ Enc big (fun m => smallSigned m x) X := by
  choose x hb he using hx
  refine ⟨x,hb,?_⟩
  intro m hm i
  simp only [smallSigned,dite_eq_left i.isLt,Fin.eta,Function.comp_apply,he,map_intCast]
  have h := abs_le.mp (hb i)
  exact signed_rep (valid hm) (by omega)

theorem companion_noise (h : Coins q f w) (hp : p<32) (hk : k<60) (hj : j<60) :
    noiseAt f w true (Slots.compactError p k j) =
      some (Compact.atD q.err.2.2.2.2.2 (compIndex p j k)) := by
  have ht : compIndex p j k < companions calendar := (offset_ok hp hj hk).2.1
  erw [extract _ ht];exact h.companion ⟨_,ht⟩

theorem helper_noise (h : Coins q f w) (he : e ∈ helperList) (hj : j < 60) :
    noiseAt f w false (Slots.helperError e j) =
      some (Compact.atD q.err.2.2.2.1 (selector e j)) := by
  have ht := (selector_ok he hj).1
  rw [(Slots.helper_select he (by decide : 0<2) hj).2.1]
  erw [extract _ ht];exact h.helper ⟨_,ht⟩

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
