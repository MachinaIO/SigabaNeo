import PE.ExpLUT.Practical.PackedSampler.Barrier

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

section
variable {α β : Type} [DecidableEq α]
/-- Model an interleaving of single-writer stores in one barrier epoch. -/
def work (x : α → β) (f : (α → β) → α → β) (order : List α) :=
  order.foldl (fun y i => Function.update y i (f y i)) x

/-- A read of cell i may depend on that cell and arbitrary cells outside
the write set. Such an epoch has the same output in every order. -/
theorem snapshot (x : α → β) (f : (α → β) → α → β) (order : List α)
    (hn : order.Nodup)
    (hf : ∀ i ∈ order, ∀ y : α → β, (∀ j, j=i ∨ j ∉ order → y j=x j) → f y i=f x i)
    (i : α) :
    work x f order i = if i ∈ order then f x i else x i := by
  induction order using List.reverseRecOn generalizing i with
  | nil => simp [work]
  | append_singleton xs a ih =>
    obtain ⟨hx,ha⟩ := List.nodup_append.mp hn |>.imp_right (fun h =>
      show a ∉ xs from fun he => h.2 a he a (List.mem_singleton_self a) rfl)
    have old (i : α) : work x f xs i = if i ∈ xs then f x i else x i :=
      ih hx (fun j hj y hy => hf j (by simp [hj]) y
        (fun k hk => hy k (hk.imp_right fun h he => h (by simp [he])))) i
    have untouched : f (work x f xs) a = f x a := by
      apply hf a (by simp)
      intro j hj
      rw [old,ite_eq_right]
      rcases hj with rfl|h
      · exact ha
      · exact fun hh => h (by simp [hh])
    rw [work,List.foldl_append,List.foldl_cons,List.foldl_nil,← work,untouched]
    by_cases hi : i=a
    · subst i;simp
    · simp [old,hi]
end

abbrev Cells := (ℕ × ℕ) → C
def squareOf (x : Cells) : Square := fun i j => x (i,j)
def divJob (k : ℕ) (x : Cells) (ij : ℕ × ℕ) :=
  publish (squareOf x) k ij.1 ij.2
def updateJob (k : ℕ) (x : Cells) (ij : ℕ × ℕ) :=
  update (squareOf x) k ij.1 ij.2

theorem divisions (x : Cells) (xs : List (ℕ × ℕ)) (hn : xs.Nodup)
    (hx : ∀ i j, (i,j) ∈ xs ↔ k < i ∧ i<M ∧ j=k)
    (hi : i<M) (j : ℕ) :
    work x (divJob k) xs (i,j) = publish (squareOf x) k i j := by
  have hd : (k,k) ∉ xs := by simp [hx]
  rw [snapshot _ _ _ hn _ (i,j)]
  · by_cases hh : k < i ∧ j=k
    · rw [ite_eq_left ((hx _ _).2 ⟨hh.1,hi,hh.2⟩)];rfl
    · rw [ite_eq_right (fun h => hh ⟨((hx _ _).1 h).1,((hx _ _).1 h).2.2⟩),
        publish,ite_eq_right hh];rfl
  · rintro ⟨r,s⟩ _ y hy
    simp only [divJob,publish,squareOf,hy (r,s) (.inl rfl),hy (k,k) (.inr hd)]

theorem rank_one (x : Cells) (xs : List (ℕ × ℕ)) (hn : xs.Nodup)
    (hx : ∀ i j, (i,j) ∈ xs ↔ k<j ∧ j ≤ i ∧ i<M)
    (hi : i<M) (j : ℕ) :
    work x (updateJob k) xs (i,j) = update (squareOf x) k i j := by
  have hd (r : ℕ) : (r,k) ∉ xs := by simp [hx]
  rw [snapshot _ _ _ hn _ (i,j)]
  · by_cases hh : k<j ∧ j ≤ i
    · rw [ite_eq_left ((hx _ _).2 ⟨hh.1,hh.2,hi⟩)];rfl
    · rw [ite_eq_right (fun h => hh ⟨((hx _ _).1 h).1,((hx _ _).1 h).2.1⟩),update,ite_eq_right hh];rfl
  · rintro ⟨r,s⟩ _ y hy
    simp only [updateJob,update,rawUpdate,squareOf,hy (r,s) (.inl rfl),
      hy (k,k) (.inr (hd k)),hy (r,k) (.inr (hd r)),hy (s,k) (.inr (hd s))]

/-- Each worker loads the diagonal into a register before overwriting
it, then updates its own column. -/
def scaleJob (cols : ℕ → ℕ → C) (k : ℕ) : ℕ → C :=
  let d := (cols k k).re.sqrt
  fun i => if i=k then realC d else if k< i then (cols k i).scale d else cols k i

theorem scaled (x : Square) (xs : List ℕ) (hn : xs.Nodup)
    (hx : ∀ k, k ∈ xs ↔ k<M) (hi : i<M) (hj : j ≤ i) :
    work (fun k r => x r k) scaleJob xs j i = scaleColumns x i j := by
  rw [snapshot _ _ _ hn _ j,ite_eq_left ((hx _).2 (hj.trans_lt hi))]
  · by_cases he : i=j
    · simp [scaleJob,scaleColumns,he]
    · simp [scaleJob,scaleColumns,he,lt_of_le_of_ne hj (Ne.symm he)]
  · intro r _ y hy
    simp only [scaleJob,hy r (.inl rfl)]

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
