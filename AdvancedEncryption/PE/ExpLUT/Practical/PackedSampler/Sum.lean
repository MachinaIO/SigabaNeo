import PE.ExpLUT.Practical.PackedSampler.Base

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

def serial (n : ℕ) (v : C) (f : ℕ → C) :=
  (List.range n).foldl (fun z i => z.plus (f i)) v

theorem serial_acc (v : C) (f : ℕ → C) (S : Finset (Fin n))
    (hs : ∀ i : ℕ, i<k ↔ ∃ j ∈ S, j.val=i) :
    serial k v f = accumulate v (fun i : Fin n => f i.val) S := by
  let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have he : S.map e = Finset.range k := by
    ext i;rw [Finset.mem_map,Finset.mem_range,hs];rfl
  have hl : (S.sort (· ≤ ·)).map e = List.range k := by
    rw [Finset.map_sort e S (· ≤ ·) (· ≤ ·) (by intros;rfl),he,Finset.sort_range]
  rw [serial,← hl,List.foldl_map];rfl

theorem serial_full (n : ℕ) (v : C) (f : ℕ → C) :
    serial n v f = accumulate v (fun i : Fin n => f i.val) Finset.univ := by
  apply serial_acc
  intro i
  exact ⟨fun h => ⟨⟨i,h⟩,Finset.mem_univ _,rfl⟩,by rintro ⟨j,_,rfl⟩;exact j.isLt⟩

theorem serial_prefix (i : Fin n) (v : C) (f : ℕ → C) :
    serial (i.val+1) v f = accumulate v (fun i : Fin n => f i.val)
      (Finset.univ.filter fun j => j≤ i) := by
  apply serial_acc
  intro a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h;exact ⟨⟨a,by omega⟩,by exact Nat.le_of_lt_succ h,rfl⟩
  · rintro ⟨j,h,rfl⟩;omega

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
