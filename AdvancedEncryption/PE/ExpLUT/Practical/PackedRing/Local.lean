import PE.ExpLUT.Practical.PackedRing.Companion

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
variable {w u f : ℕ} {v z : Vec} {X : Memory}

/-- State after processing indices 0 through u-1 of the inner loop. -/
def updateLow (t : ℕ) (v : Vec) : ℕ → Vec
  | 0 => v
  | u+1 =>
    let x := updateLow t v u
    Function.update x u (packedDrop (tower true t) (tower true u) (x u) (v t))

theorem update_low (t u i : ℕ) (v : Vec) :
    updateLow t v u i =
      if i < u then packedDrop (tower true t) (tower true i) (v i) (v t) else v i := by
  induction u with
  | zero => simp [updateLow]
  | succ u ih =>
    rw [updateLow]
    by_cases h : i=u
    · subst i
      simp only [Function.update_self,ih,lt_self_iff_false,ite_false,Nat.lt_succ_self,ite_true]
    · rw [Function.update_of_ne h,ih]
      simp only [show i<u+1 ↔ i<u by omega]

def projectLoop : ℕ → Vec → Vec
  | 0,v => v
  | k+1,v => projectLoop k (updateLow (15+k) v (15+k))
def dropOrder : ℕ → List ℕ
  | 0 => []
  | k+1 => tower true (15+k) :: dropOrder k

theorem project_loop (hv : ∀ u < 15+k, v u = z (tower true u)) (ht : t < 15) :
    projectLoop k v t = drops true z (dropOrder k) (tower true t) := by
  induction k generalizing v z with
  | zero => rw [projectLoop,dropOrder,drops,List.foldl_nil]; exact hv t ht
  | succ k ih =>
    rw [projectLoop,dropOrder,drops,List.foldl_cons]
    refine ih (z := peel true z (tower true (15+k))) (fun u hu => ?_)
    rw [update_low,ite_eq_left hu,hv u (by omega),hv (15+k) (by omega)]
    simp only [peel,ite_true]

theorem tower_lt (ht : t < 30) (hu : u < t) : tower true t < tower true u := by
  have ht' : t < (towers true).length := ht
  have hu' : u < (towers true).length := hu.trans ht
  rw [tower,tower,List.getElem?_eq_getElem ht',List.getElem?_eq_getElem hu']
  exact (ordered true).rel_getElem_of_lt hu' ht' hu

def Clean (k : ℕ) (v : Vec) := ∀ u < k, v u < tower true u

theorem clean_low (ht : t < 30) (hu : u ≤ t) (hv : Clean (t+1) v) :
    Clean (t+1) (updateLow t v u) ∧ updateLow t v u t = v t ∧
    ∀ i < u, adjust (tower true t) (tower true i) (v i) (v t) < 2^26 := by
  have ht' : Valid (tower true t) := (index_tower (big := true) ht).1
  have hi (i : ℕ) (hi : i<u) : Valid (tower true i) :=
    (index_tower (big := true) (t := i) (show i < 30 by omega)).1
  have ha := hv _ (Nat.lt_succ_self t)
  refine ⟨fun i h => ?_,by rw [update_low,ite_eq_right (not_lt.mpr hu)],fun i h => ?_⟩
  · rw [update_low]
    split
    · rename_i hl
      exact (drop_packed (z := v t) ht' (hi i hl) (tower_lt ht (by omega))
        ⟨hv i h,rfl⟩ ⟨ha,by rw [Int.cast_natCast]⟩).fit
    · exact hv i h
  · exact (adjust_range ht' (hi i h) (tower_lt ht (by omega)) (hv i (by omega)) ha).2.1

def LoopSafe : ℕ → Vec → Prop
  | 0,v => Clean 15 v
  | k+1,v =>
    let t := 15+k
    (∀ u ≤ t, Clean (t+1) (updateLow t v u) ∧ updateLow t v u t = v t ∧
      ∀ i < u, adjust (tower true t) (tower true i) (v i) (v t) < 2^26) ∧
    LoopSafe k (updateLow t v t)

theorem loop_safe (hk : k ≤ 15) (hv : Clean (15+k) v) : LoopSafe k v := by
  induction k generalizing v with
  | zero => exact hv
  | succ k ih =>
    have hs := clean_low (t := 15+k) (v := v) (by omega) (le_refl _) hv
    exact ⟨fun _ h => clean_low (by omega) h hv,ih (by omega) (fun u h => hs.1 u (by omega))⟩

def projectLoad (X : Memory) (a : ℕ) (digit : Option ℕ) : Vec := fun u =>
  let x := X (src true a u)
  match digit with
  | none => x
  | some j => mul32 (tower true u) x (weight j (tower true u))

theorem load_at (X : Memory) (a : ℕ) (digit : Option ℕ) (ht : t < 30) :
    projectLoad X a digit t =
      prep (read true X (a/N)) digit (a%N) (tower true t) := by
  cases digit <;> simp only [projectLoad,src_eq,prep,read_at _ _ _ (show t<width true from ht)]

theorem project_safe {digit : Option ℕ} (hx : Canonical true (read true X (a/N)))
    (hd : ∀ d ∈ digit, d < 30) : LoopSafe 15 (projectLoad X a digit) := by
  apply loop_safe le_rfl
  intro t ht
  rw [load_at _ _ _ ht]
  obtain ⟨A,hA⟩ := encoding hx
  have hm : Valid (tower true t) := (index_tower (big := true) ht).1
  let i : Fin N := ⟨a%N,Nat.mod_lt _ (by decide)⟩
  cases digit with
  | none => exact (prepared hA i _ hm).fit
  | some d => exact (weighted hA (hd d rfl) i _ hm).fit

def projectWord (X : Memory) (a : ℕ) (first : Option ℕ) (d t : ℕ) :=
  projectLoop 15 (projectLoad X a (first.map (·+d))) t

theorem project_word (X : Memory) (first : Option ℕ) (hd : d < w) (ht : t < 15) :
    projectTile first w X (dst w a d t) = projectWord X a first d t := by
  rw [projectTile,tile_at _ hd ht,projectWord,project_loop (k := 15) (fun _ h => load_at X a (first.map (·+d)) h) ht]
  rw [show dropOrder 15 = calendar.pPrimes.reverse by decide +kernel,
    (low_half (p := 0) (i := 0) ht (by decide)).2.2.2.1]
  rfl

def digitWord (X : Memory) (a f d t : ℕ) :=
  let j := f+d
  let u := j/2
  let y := centered (tower false u) (X (((a/N)*15+u)*N+a%N))
  putSigned (tower false t) (residue (quotient^[j &&& 1] y))

theorem digit_word (X : Memory) (hf : f+w ≤ 30) (hd : d < w) (ht : t < 15) :
    digitTile f w X (dst w a d t) = digitWord X a f d t := by
  have hu : (f+d)/2 < width false := by change (f+d)/2 < 15;omega
  rw [digitTile,tile_at _ hd ht]
  change putSigned (tower false t) (residue (quotient^[(f+d) &&& 1]
    (centered (tower false ((f+d)/2)) (read false X (a/N) (tower false ((f+d)/2)) (a%N))))) = _
  rw [read_at _ _ _ hu]
  rfl

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
