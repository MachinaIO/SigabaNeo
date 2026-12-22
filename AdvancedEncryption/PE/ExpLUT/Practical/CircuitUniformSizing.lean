import PE.ExpLUT.Practical.CircuitUniformBodySize

/-! A device for proving uniform upper bounds on the arithmetic dimensions.
The normalization is used only in inequality proofs. It does not occur
in the algorithm and never selects code. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Portable
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Batch Batch.Macro
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open ExpLUTSaved.Recipe (Table)
open Assembler (Op truth)
variable {A B : Type} {E : A ↪ List Bool} {F : B ↪ List Bool}

namespace Size
variable {a b c d e : ℕ} {m n r u v : ℕ → ℕ}
local notation "cn" => PolyCost.const

open FinitePE
variable {P : ℕ → Params} (H : ∀ i, Fits (P i))

def norm (p : Params) : Params :=
  {p with
    tMax := 1, sigmaT := 1, sigma := 2*(p.keyCutoff : ℚ)/13,
    sigmaChi := if p.errorCutoff = 0 then 0 else 1, sigmaFl := 0}

theorem valid {p : Params} (h : Fits p) : Fits (norm p) := by
  refine ⟨?_,h.hn,h.hq,h.hQ,h.qBits,h.QBits,h.towers,h.limb,h.dimension,h.indices⟩
  obtain ⟨hn,b,hl,hr,hg,ht,l,_,w,a,B,r,W,u,d,m,c,_,_,_,_,_,e,k,q,_,_⟩ := h.alg
  refine ⟨hn,b,hl,hr,hg,ht,l,by exact Nat.one_pos,w,a,B,r,W,u,d,m,c,?_,?_,?_,?_,?_,e,k,q,?_,?_⟩
  · exact zero_lt_one
  · change (0 : ℚ) < 2*(p.keyCutoff : ℚ)/13
    positivity
  · simp only [norm]
    split <;> norm_num
  · exact le_rfl
  · simp only [norm]
    split <;> simp_all
  · simp only [norm]; linarith
  · simp only [norm]; linarith

def Bounded (u : ℕ → A) := (Set.range u).Finite

theorem finite_of {x : ℕ → ℕ} (h : PolyCost x 0) : Bounded x := by
  obtain ⟨C,h⟩ := h
  apply (Set.finite_Iic C).subset
  rintro _ ⟨i,rfl⟩
  simpa only [pow_zero,mul_one,Set.mem_Iic] using h i

theorem Bounded.pair {x : ℕ → A} {y : ℕ → B} (h : Bounded x) (g : Bounded y) :
    Bounded (fun i => (x i,y i)) := by
  apply (Set.Finite.prod h g).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i,rfl⟩,⟨i,rfl⟩⟩

theorem Bounded.map {x : ℕ → A} (h : Bounded x) (g : A → B) : Bounded (fun i => g (x i)) := by
  apply (Set.Finite.image g h).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨_,⟨i,rfl⟩,rfl⟩

theorem Bounded.cost {x : ℕ → ℕ} (h : Bounded x) : PolyCost x 0 := by
  obtain ⟨K,b⟩ := Set.Finite.bddAbove h
  exact (cn K).mono fun i => b (Set.mem_range_self i)

theorem short_lists (n k : ℕ) :
    {l : List ℕ | l.length ≤ n ∧ ∀ x ∈ l, x ≤ k}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : List ℕ)).subset
    intro l h
    simp only [Set.mem_ofPred_eq,Nat.le_zero,List.length_eq_zero_iff] at h
    exact h.1
  | succ n ih =>
    apply ((Set.finite_singleton ([] : List ℕ)).union
      (((Set.finite_Iic k).prod ih).image (fun p => p.1 :: p.2))).subset
    rintro (_|⟨x,l⟩) h
    · exact Or.inl rfl
    simp only [Set.mem_ofPred_eq,List.length_cons,Nat.succ_le_succ_iff,List.forall_mem_cons] at h
    exact Or.inr ⟨(x,l),⟨h.2.1,h.1,h.2.2⟩,rfl⟩

include H
theorem moduli :
    Bounded (fun i => (P i).qPrimes) ∧ Bounded (fun i => (P i).pPrimes) := by
  constructor <;> apply (short_lists 32 (2^31)).subset <;> rintro _ ⟨i,rfl⟩
  · refine ⟨(H i).towers,fun x hx => ?_⟩
    exact (((H i).alg.2.1.2.2.2.2.2.2 x (List.mem_append_left _ hx)).2.1.le).trans
      (Nat.pow_le_pow_right (by decide) (H i).limb)
  · refine ⟨(H i).alg.2.1.2.1.trans_le (H i).towers,fun x hx => ?_⟩
    exact (((H i).alg.2.1.2.2.2.2.2.2 x (List.mem_append_right _ hx)).2.1.le).trans
      (Nat.pow_le_pow_right (by decide) (H i).limb)

end Size
end ExpLUTSaved.Uniform.Portable
