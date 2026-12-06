import PE.Impl.ExpLUT.Asymptotic.DecTapeLayout
import PE.Impl.ExpLUT.Asymptotic.Parameters
import PE.Impl.ExpLUT.Prog.DecTimeConf

/-! A common coefficient for the register-specific bounds on the decryption literals. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.DecDegree
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.RingVM
open SigabaNeo.Encode Cslib Prog Prog.DecM Prog.DecT Prog.DecConf

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def physicalDegree (t : Fin 256) : ℕ :=
  if h : 47 ≤ t.val ∧ t.val < 247 then registerDegree ⟨t.val-47,by omega⟩ else 6

theorem reg_degree (r : Fin 200) : physicalDegree (tR r) = registerDegree r := by
  unfold physicalDegree
  have h : (tR r).val = 47+r.val := rfl
  simp [h,show 47+r.val < 247 by omega]

private def CoversList (l : ℕ → List (Fin 256 × ℕ)) :=
  ∃ C : ℕ, ∀ n p, p ∈ l n → p.2 ≤ C*(n+1)^(physicalDegree p.1)

private theorem cons {l : ℕ → List (Fin 256 × ℕ)} {i : Fin 256} {f : ℕ → ℕ}
    (h : PolyCost f (physicalDegree i)) (hl : CoversList l) :
    CoversList (fun n => (i,f n)::l n) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,hl⟩ := hl
  refine ⟨C+D,fun n p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact (h n).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  · exact (hl _ p hp).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

private theorem append {a b : ℕ → List (Fin 256 × ℕ)} (ha : CoversList a) (hb : CoversList b) :
    CoversList (fun n => a n ++ b n) := by
  obtain ⟨C,ha⟩ := ha
  obtain ⟨D,hb⟩ := hb
  refine ⟨C+D,fun n p hp => ?_⟩
  rcases List.mem_append.mp hp with h | h
  · exact (ha _ _ h).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  · exact (hb _ _ h).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

private theorem N_degree : PolyCost (fun n => (dims n).N) 2 := ⟨2^24,ring_degree_upper⟩
private theorem K_degree : PolyCost (fun n => (dims n).K) 1 := ⟨65536,fun n => by simp [dims,modulusBits]⟩
private theorem M_degree : PolyCost (fun n => (dims n).mb) 3 := by
  have u : PolyCost (fun n : ℕ => n+1) 1 := ⟨1,by simp⟩
  exact ((PolyCost.const 3).mul (N_degree.mul K_degree)).add ((PolyCost.const 408).mul u)

private theorem mapped {reg : ℕ → Fin 200} {v : ℕ → ℕ → ℕ} (k : ℕ)
    (h : ∀ t < k, 2 ≤ registerDegree (reg t)) (hv : ∀ n t, v n t ≤ 2*(dims n).N) :
    CoversList (fun n => (List.range k).map (fun t => (tR (reg t),v n t))) := by
  obtain ⟨C,hC⟩ := (PolyCost.const 2).mul N_degree
  refine ⟨C,fun n p hp => ?_⟩
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
  simp only [reg_degree]
  exact ((hv _ _).trans (hC n)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
    (h t (List.mem_range.mp ht))))

attribute [local irreducible] PolyCost
theorem template_coefficient :
    ∃ C : ℕ, ∀ n p, p ∈ tmplList (dims n) → p.2 ≤ C*(n+1)^(physicalDegree p.1) := by
  change CoversList _
  unfold tmplList
  apply append
  · apply append
    · simp only [dmBC_eq,dmJ_eq,dmJC_eq,dmlen_col,dmDig_eq,dmPos_eq,dmB_eq,len_fin2,famMLen,
        show ∀ n, (dims n).b = 22 from fun _ => rfl]
      repeat' apply cons
      all_goals first
        | exact ⟨0,fun _ _ h => False.elim (List.not_mem_nil h)⟩
        | apply PolyCost.weaken
      all_goals first
        | decide +kernel
        | repeat' first
          | with_reducible exact N_degree
          | with_reducible exact K_degree
          | with_reducible exact M_degree
          | with_reducible exact PolyCost.const _
          | with_reducible apply PolyCost.add
          | with_reducible apply PolyCost.mul
          | with_reducible apply PolyCost.sub
      all_goals decide +kernel
    · apply mapped
      · intro t ht
        have : t < 22 := ht
        interval_cases t <;> decide +kernel
      · intro n t
        exact (Nat.mod_lt _ (Nat.mul_pos (by decide) (dims n).N_pos)).le
  · apply mapped
    · intro t ht
      have : t < 14 := ht
      interval_cases t <;> decide +kernel
    · exact fun _ _ => Nat.sub_le _ _

end AdvancedEncryption.ExpLUT.Asymptotic.DecDegree
