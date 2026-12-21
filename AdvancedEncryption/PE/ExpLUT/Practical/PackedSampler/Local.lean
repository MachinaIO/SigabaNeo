import PE.ExpLUT.Practical.PackedSampler.Barrier

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

/-- An owner reads all its inputs before either store. Distinct owners
have disjoint footprints. This model groups one owner's stores together. -/
def issue (own : ℕ → ℕ) (op : RowC → RowC) (x : RowC) (i : ℕ) : RowC :=
  fun j => if own j=i then op x j else x j

def inPlaceLaunch (own : ℕ → ℕ) (op : RowC → RowC) (xs : List ℕ) (x : RowC) :=
  xs.foldl (issue own op) x

def Local (own : ℕ → ℕ) (op : RowC → RowC) :=
  ∀ (x y : RowC) (j : ℕ), (∀ i, own i=own j → x i=y i) → op x j=op y j

theorem concurrent {own : ℕ → ℕ} {op : RowC → RowC} (ho : Local own op)
    (xs : List ℕ) (hn : xs.Nodup) (x : RowC) (j : ℕ) :
    inPlaceLaunch own op xs x j = if own j ∈ xs then op x j else x j := by
  induction xs generalizing x with
  | nil => simp [inPlaceLaunch]
  | cons i xs ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hn
    rw [inPlaceLaunch,List.foldl_cons,← inPlaceLaunch,ih hs]
    by_cases hh : own j ∈ xs
    · rw [ite_eq_left hh,ite_eq_left (List.mem_cons_of_mem _ hh)]
      apply ho
      intro k hk
      rw [issue,hk,ite_eq_right (fun (he : own j=i) => hi (he ▸ hh))]
    · simp [issue,hh]

def smallEnd (i : ℕ) := min i (other i)

theorem reorder_local (inv : Bool) : Local smallEnd (reorder inv) := by
  intro x y j h
  rw [reorder,reorder,twist,twist,h _ (show smallEnd (other j)=smallEnd j by
    rw [smallEnd,smallEnd,(other_properties j).2.2,min_comm])]

def paired (inv : Bool) (k : ℕ) (x : RowC) : RowC := fun j =>
  let o := owner k j
  let pair := butterfly inv x k o
  if j=low k o then pair.1 else pair.2

theorem paired_local (inv : Bool) (k : ℕ) : Local (owner k) (paired inv k) := by
  intro x y j h
  simp only [paired,butterfly,h _ (ownership k (owner k j)).1,
    h _ (ownership k (owner k j)).2.1]

theorem paired_pass (inv : Bool) (k : ℕ) (x : RowC) (j : ℕ) :
    paired inv k (passes inv x k) j = passes inv x (k+1) j := by
  simp only [paired,pair_result]
  split
  · rename_i h;exact congrArg _ h.symm
  · rename_i h;exact congrArg _ ((touches k j).resolve_left h).symm

def Launched (xs : List ℕ) (n : ℕ) := xs.Nodup ∧ ∀ i, i ∈ xs ↔ i<n

structure StreamOrder (n : ℕ) where
  swaps : List ℕ
  spans : ℕ → List ℕ
  full : Launched swaps (n*N)
  half : ∀ k<15, Launched (spans k) (n*N/2)

def linear (n : ℕ) : StreamOrder n where
  swaps := List.range (n*N)
  spans := fun _ => List.range (n*N/2)
  full := ⟨List.nodup_range,fun _ => List.mem_range⟩
  half := fun _ _ => ⟨List.nodup_range,fun _ => List.mem_range⟩

def livePass (o : StreamOrder n) (inv : Bool) (x : RowC) : ℕ → RowC
  | 0 => inPlaceLaunch smallEnd (reorder inv) o.swaps x
  | k+1 => inPlaceLaunch (owner k) (paired inv k) (o.spans k) (livePass o inv x k)

theorem live_pass (o : StreamOrder n) (inv : Bool) (x : RowC) (hk : k≤15) :
    ∀ j<n*N, livePass o inv x k j = passes inv x k j := by
  induction k with
  | zero =>
    intro j hj
    rw [livePass,concurrent (reorder_local inv) _ o.full.1,
      ite_eq_left ((o.full.2 (smallEnd j)).2 ((min_le_left j (other j)).trans_lt hj))]
    rfl
  | succ k ih =>
    intro j hj
    have hl := lane_range hk hj
    rw [livePass,concurrent (paired_local inv k) _ (o.half k hk).1,
      ite_eq_left (((o.half k hk).2 _).2 hl),← paired_pass]
    apply paired_local
    intro i he
    apply ih (by omega)
    have hr := pair_range hk hl
    rcases touches k i with h|h <;> rw [he] at h <;> omega

theorem ordered_fft (o : StreamOrder n) (inv : Bool) (x : RowC) (hi : i<n*N) :
    finish inv (livePass o inv x 15) i=fft inv x i := by
  rw [fft,finish,finish,live_pass o inv x (by decide) i hi]

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
