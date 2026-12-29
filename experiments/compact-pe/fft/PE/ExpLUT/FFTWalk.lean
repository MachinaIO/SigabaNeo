import PE.ExpLUT.FFTAttempt

/-! # A full pass through the possible public shapes -/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes FlatTree

variable {D : Dims} {κ r R v z a j : ℕ} {p : Plan} {e : Env} {s t u : Bank D}
  {inv side : Bool} {σ : Shape} {x : Mem D} {op : Node}

/-- At exponent three the datum is already a leaf, even going backwards. -/
def fromCount (inv : Bool) (σ : Shape) :=
  if 4 ≤ σ.e then oldCount inv σ else σ.cells

def Progress (r : ℕ) (inv side : Bool) (σ : Shape) (x : Mem D) (j : ℕ) (s : Bank D) :=
  if 4 ≤ σ.e ∧ σ.e < 4+j then
    Saved side s (newCount inv σ) (changeLevel D r inv σ x)
  else Saved side s (fromCount inv σ) x

theorem progress_keep (h : Bounds D p e r R v) (hw : σ.cells ≤ FlatTree.width r)
    (prev : Progress r inv side σ x j s) (same : ∀ i < 2^R, t (channel side) i = s (channel side) i) :
    Progress r inv side σ x j t := by
  have hx : σ.child.cells ≤ 2^R := by rw [Shape.twice]; have := h.active; omega
  have hy : σ.cells ≤ 2^R := by have := h.active; omega
  have count (b : Bool) : oldCount b σ ≤ 2^R := by unfold oldCount; split <;> assumption
  have orig : fromCount inv σ ≤ 2^R := by unfold fromCount; split <;> first | exact count _ | assumption
  have save {n : ℕ} {y : Mem D} (hl : n ≤ 2^R) (a0 : Saved side s n y) : Saved side t n y := by
    intro i hi
    rw [zero_add,same i (hi.trans_le hl)]
    simpa using a0 i hi
  unfold Progress at prev ⊢
  split at prev
  · rename_i hg
    rw [ite_eq_left hg]
    exact save (count _) prev
  · rename_i hg
    rw [ite_eq_right hg]
    exact save orig prev

structure Fits (r : ℕ) (σ : Shape) : Prop where
  valid : σ.e ≤ r
  parent : σ.cells ≤ FlatTree.width r
  child : 4 ≤ σ.e → σ.child.cells ≤ FlatTree.width r

theorem advance (pays : LevelSpec D κ p r R v inv op) (hs : Fits r σ)
    (h : Bounds D p e r R v) (hc : Choice e v z a)
    (hu : s "U" 0 = 1) (hk : s "spread" 0 = (↑σ.e : ZMod D.q))
    (prev : Progress r inv side σ x (2*z+a) s) :
    ∃ t, Runs D κ p e (attempt side op) s t ∧ Still side s t ∧
      Progress r inv side σ x (2*z+a+1) t := by
  have hi := hs.valid.trans_lt h.level_small
  by_cases he : σ.e = degree z a
  · have good : 4 ≤ σ.e := by unfold degree at he; omega
    have pre : ¬ (4 ≤ σ.e ∧ σ.e < 4+(2*z+a)) := by unfold degree at he; omega
    have post : 4 ≤ σ.e ∧ σ.e < 4+(2*z+a+1) := by unfold degree at he; omega
    rw [Progress,ite_eq_right pre,fromCount,ite_eq_left good] at prev
    obtain ⟨t,rt,st,ok,_⟩ := attempt_run pays h hc hu hk hi he (hs.child good) prev
    exact ⟨t,rt,st,by rw [Progress,ite_eq_left post]; exact ok he⟩
  · let q : Shape := ⟨degree z a,0,0⟩
    have hw : q.child.cells ≤ FlatTree.width r := by rw [Shape.twice]; simp [Shape.cells,q]
    have hz : oldCount inv q = 0 := by
      unfold oldCount
      rw [Shape.twice]
      simp [q,Shape.cells]
    have vac : Saved side s (oldCount inv q) (fun _ => 0) := by
      rw [hz]; intro j hj; omega
    obtain ⟨t,rt,st,_,miss⟩ := attempt_run pays h hc hu hk hi (σ := q) rfl hw vac
    have fine := progress_keep h hs.parent prev (miss he)
    have eq : (4 ≤ σ.e ∧ σ.e < 4+(2*z+a+1)) ↔ (4 ≤ σ.e ∧ σ.e < 4+(2*z+a)) := by
      unfold degree at he
      omega
    exact ⟨t,rt,st,by unfold Progress at fine ⊢; simpa only [eq] using fine⟩

theorem walk_run (pays : LevelSpec D κ p r R v inv op)
    (hs : Fits r σ) (h : Bounds D p e r R v)
    (hu : s "U" 0 = 1) (hk : s "spread" 0 = (↑σ.e : ZMod D.q))
    (hx : Saved side s (fromCount inv σ) x) :
    ∃ t, Runs D κ p e (walk side op) s t ∧ Still side s t ∧
      (if 4 ≤ σ.e then Saved side t (newCount inv σ) (changeLevel D r inv σ x)
       else Saved side t σ.cells x) := by
  let I (j : ℕ) (t : Bank D) := Still side s t ∧ Progress r inv side σ x j t
  have init : I (2*0) s := by
    refine ⟨.refl s,?_⟩
    rw [Progress,ite_eq_right (by omega)]; exact hx
  have step : ∀ z < v, ∀ t, I (2*z) t →
      ∃ u, Runs D κ p (bindVar e "split" z) (.loop "parity" 2 (attempt side op)) t u ∧
        I (2*(z+1)) u := by
    intro z hz t ht
    rw [Nat.mul_succ]
    refine Runs.loop_inv (I := fun a => I (2*z+a)) (n := 2) rfl ht ?_
    rintro a ha w ⟨st,prev⟩
    have c : Choice (bindVar (bindVar e "split" z) "parity" a) v z a :=
      ⟨by simp [bindVar],by simp [bindVar],hz,ha⟩
    have b := (h.bind "split" z).bind "parity" a
    obtain ⟨g,rg,sg,hg⟩ := advance pays hs b c (st.unit.trans hu)
      ((congrFun st.stack 0).trans hk) prev
    exact ⟨g,rg,st.trans sg,hg⟩
  obtain ⟨t,rt,st,prog⟩ := Runs.loop_inv (I := fun z => I (2*z)) (sz := "choices")
    h.choices init step
  have lim : σ.e < 4+2*v := by have := hs.valid; have := h.cover; omega
  refine ⟨t,rt,st,?_⟩
  by_cases g : 4 ≤ σ.e <;> simpa only [Progress,fromCount,g,lim,and_true,ite_true,ite_false] using prog

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep
