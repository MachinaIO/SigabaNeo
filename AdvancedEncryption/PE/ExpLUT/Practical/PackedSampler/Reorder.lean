import PE.ExpLUT.Practical.PackedSampler.Base

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

def other (i : ℕ) := i-i%N + (rev 32 (i%N) >>> 17)
def twist (inv : Bool) (x : RowC) (i : ℕ) :=
  if inv then x i else (x i).times (tableC N 14 (i%N))

def reorder (inv : Bool) (x : RowC) : RowC := fun i => twist inv x (other i)
theorem other_eq (i : ℕ) : other i = i-i%N+rev 15 (i%N) := by
  rw [other,calendar_reverse (Nat.mod_lt _ (by decide))]

theorem other_properties (i : ℕ) :
    other i/N=i/N ∧ other i%N=rev 15 (i%N) ∧ other (other i)=i := by
  have hi : i%N < 2^15 := Nat.mod_lt _ (by decide)
  have hr : rev 15 (i%N)<N := rev_lt hi
  have h : other i/N=i/N ∧ other i%N=rev 15 (i%N) := by
    rw [other_eq]; unfold N at *;omega
  refine ⟨h.1,h.2,?_⟩
  rw [other_eq,h.2,rev_twice hi,other_eq];unfold N;omega

theorem other_range (hi : i<n*N) : other i<n*N := by
  have h := (other_properties i).1; unfold N at *;omega

/-- Every touched cell is owned by the smaller endpoint. The diagonal
case reads one cell and performs exactly one write. -/
def ownsSwap (i j : ℕ) := i≤other i ∧ (j=i ∨ j=other i)
theorem owner_swap (i j : ℕ) : ownsSwap i j ↔ i=min j (other j) := by
  have h := (other_properties j).2.2
  constructor
  · rintro ⟨hi,rfl|rfl⟩
    · exact (min_eq_left hi).symm
    · rw [(other_properties i).2.2,min_eq_right hi]
  · intro e
    rcases le_total j (other j) with h₁|h₁
    · rw [min_eq_left h₁] at e;subst i;exact ⟨h₁,.inl rfl⟩
    · rw [min_eq_right h₁] at e;subst i;rw [ownsSwap,h];exact ⟨h₁,.inr rfl⟩

theorem reorder_pair (inv : Bool) (x : RowC) (i : ℕ) :
    reorder inv x i = twist inv x (other i) ∧ reorder inv x (other i) = twist inv x i := by
  simp only [reorder,(other_properties i).2.2,and_self]

theorem reorder_at (inv : Bool) (x : RowC) (r : ℕ) (hi : i<N) :
    reorder inv x (r*N+i) = twist inv x (r*N+rev 15 i) := by
  rw [reorder,other_eq,show (r*N+i)%N=i by unfold N at *;omega,Nat.add_sub_cancel]

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
