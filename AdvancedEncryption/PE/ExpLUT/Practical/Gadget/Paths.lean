import PE.ExpLUT.Practical.CosetTransfer
import PE.ExpLUT.Practical.LimbMass

/-! Exact GPV path probabilities. A path has one integer per event, with place
zero reserved for the lift. The order used below is the project schedule. -/
namespace AdvancedEncryption.ExpLUT.Practical.Gadget
open PreimageSampling GPV CenterError Compact
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1400000
variable {p : Params}

abbrev Path (p : Params) := Event p → ℤ

theorem places (h : p.AlgOK) : 0 < p.digitsPerLimb := by
  have h2 := h.2.1.2.2.2.1
  exact Nat.div_pos (by omega) h.2.2.1

abbrev first (h : p.AlgOK) : Place p := ⟨0, places h⟩

def reverseHigh {n : ℕ} (j : Fin n) : Fin n :=
  if hj : j.val = 0 then j else ⟨n-j.val, by omega⟩

private theorem twice {n : ℕ} (j : Fin n) : reverseHigh (reverseHigh j) = j := by
  apply Fin.ext
  by_cases hj : j.val = 0
  · simp [reverseHigh,hj]
  · have hp : n-j.val ≠ 0 := by omega
    simp [reverseHigh,hj,hp,Nat.sub_sub_self j.isLt.le]

def order (p : Params) :
    Event p ≃ Fin (p.qPrimes.length * (p.n * p.digitsPerLimb)) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _)
    (show Place p ≃ Place p from ⟨reverseHigh, reverseHigh, twice, twice⟩)).trans
      finProdFinEquiv)).trans finProdFinEquiv

theorem schedule_eq (p : Params) : schedule p = List.ofFn (order p).symm := rfl

theorem in_schedule (e : Event p) : e ∈ schedule p := by
  rw [schedule_eq, List.mem_ofFn]
  exact ⟨order p e, (order p).symm_apply_apply _⟩

theorem ordered (p : Params) :
    (schedule p).Pairwise (fun a b => order p a < order p b) := by
  rw [schedule_eq, List.pairwise_ofFn]
  intro i j hij
  simpa using hij

theorem lane_lt (i : Tower p) (k : Fin p.n) (j b : Place p) :
    order p (i,k,j) < order p (i,k,b) ↔ reverseHigh j < reverseHigh b := by
  change ((reverseHigh j).val + p.digitsPerLimb*k.val + (p.n*p.digitsPerLimb)*i.val <
      (reverseHigh b).val + p.digitsPerLimb*k.val + (p.n*p.digitsPerLimb)*i.val) ↔ _
  simp only [add_lt_add_iff_right, Fin.lt_def]

def state (h : p.AlgOK) (y : Path p) : Draws p where
  t i k := y (i,k,first h)
  a i j k := if j.val = 0 then 0 else y (i,k,j)

def read (d : Draws p) (e : Event p) :=
  if e.2.2.val = 0 then d.t e.1 e.2.1 else d.a e.1 e.2.2 e.2.1

theorem read_state (h : p.AlgOK) (y : Path p) : read (state h y) = y := by
  funext ⟨i,k,j⟩
  by_cases hj : j.val = 0
  · have e : j = first h := Fin.ext hj
    subst j
    simp [read, state, first]
  · simp [read, state, hj]

theorem read_write (e : Event p) (d : Draws p) (z : ℤ) :
    read (write e d z) = Function.update (read d) e z := by
  obtain ⟨i,k,j⟩ := e
  funext ⟨i',k',j'⟩
  by_cases hi : i' = i
  · subst i'
    by_cases hk : k' = k
    · subst k'
      by_cases hj : j' = j
      · subst j'
        by_cases h : j.val = 0 <;> simp [read,write,h]
      · have hh : j'.val = 0 → j.val ≠ 0 := fun h g => hj (Fin.ext (h.trans g.symm))
        by_cases h : j'.val = 0
        · simp [read,write,h,hh h,hj]
        · by_cases g : j.val = 0 <;> simp [read,write,h,g,hj]
    · by_cases h : j.val = 0 <;> by_cases g : j' = j <;>
        simp [read,write,h,hk,g]
  · by_cases h : j.val = 0 <;> simp [read,write,h,hi]

def Canonical (d : Draws p) := ∀ i (j : Place p) k, j.val = 0 → d.a i j k = 0

theorem state_read (h : p.AlgOK) (d : Draws p) (hd : Canonical d) :
    state h (read d) = d := by
  cases d with
  | mk t a =>
    change ∀ i (j : Place p) k, j.val = 0 → a i j k = 0 at hd
    simp only [state, read, ↓reduceIte]
    congr 1
    funext i j k
    split <;> simp_all

theorem write_canonical (e : Event p) (d : Draws p) (hd : Canonical d) (z : ℤ) :
    Canonical (write e d z) := by
  obtain ⟨i,k,j⟩ := e
  intro l b t hb
  simp only [write]
  split
  · exact hd l b t hb
  · rename_i hj
    have hne : b ≠ j := by rintro rfl; contradiction
    by_cases hl : l = i <;> simp [hl, hne, hd _ _ _ hb]

theorem canonical_steps (law : Event p → Draws p → PMF ℤ)
    (es : List (Event p)) (d : Draws p) (hd : Canonical d)
    (t : Draws p) (ht : t ∈ (steps law es d).support) : Canonical t := by
  induction es generalizing d with
  | nil =>
    have : t = d := by simpa [steps] using ht
    exact this.symm ▸ hd
  | cons e es ih =>
    rw [steps] at ht
    obtain ⟨z,_,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    exact ih _ (write_canonical e d hd z) hz

private theorem frozen (law : Event p → Draws p → PMF ℤ)
    (es : List (Event p)) (d : Draws p) (e : Event p) (he : e ∉ es)
    (t : Draws p) (ht : t ∈ (steps law es d).support) : read t e = read d e := by
  induction es generalizing d with
  | nil =>
    have : t = d := by simpa [steps] using ht
    rw [this]
  | cons f es ih =>
    rw [steps] at ht
    obtain ⟨z,_,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    simp only [List.mem_cons, not_or] at he
    rw [ih _ he.2 hz, read_write, Function.update_of_ne he.1]

/-- At event e, the strictly earlier choices have already been written. -/
def before (h : p.AlgOK) (y : Path p) (e : Event p) :=
  state h (fun b => if order p b < order p e then y b else 0)

private theorem path_steps (h : p.AlgOK) (law : Event p → Draws p → PMF ℤ)
    (y : Path p) (es : List (Event p)) (d : Draws p)
    (hd : Canonical d)
    (ho : es.Pairwise (fun a b => order p a < order p b))
    (hs : ∀ a ∈ es, ∀ b, order p a ≤ order p b → b ∈ es)
    (hm : ∀ b, read d b = if b ∈ es then 0 else y b) :
    steps law es d (state h y) = (es.map fun e => law e (before h y e) (y e)).prod := by
  induction es generalizing d with
  | nil =>
    have he : read d = y := funext fun b => by simpa using hm b
    have he' : state h y = d := by rw [← he, state_read h d hd]
    simp [steps, he']
  | cons e es ih =>
    obtain ⟨hlt,ho⟩ := List.pairwise_cons.mp ho
    have hn : e ∉ es := fun he => (lt_irrefl _ (hlt e he))
    have de : before h y e = d := by
      rw [← state_read h d hd]
      apply congrArg (state h)
      funext b
      rw [hm]
      by_cases hb : b ∈ e::es
      · have le : order p e ≤ order p b := by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact le_rfl
          · exact (hlt b hb).le
        simp [hb, not_lt.mpr le]
      · simp [hb, lt_of_not_ge (mt (hs e List.mem_cons_self b) hb)]
    rw [steps, PMF.bind_apply, tsum_eq_single (y e), List.map_cons, List.prod_cons, de]
    · apply congrArg (_ * ·)
      refine ih _ (write_canonical e d hd _) ho ?_ ?_
      · intro a ha b hab
        have hne : b ≠ e := fun eq => (hlt a ha).not_ge (by rwa [eq] at hab)
        exact (List.mem_cons.mp (hs a (List.mem_cons_of_mem _ ha) b hab)).resolve_left hne
      · intro b
        rw [read_write, Function.update_apply, hm]
        by_cases he : b = e
        · subst b; simp [hn]
        · simp [he]
    · intro z hz
      apply mul_eq_zero_of_right
      apply (PMF.apply_eq_zero_iff _ _).mpr
      intro ht
      have e1 := frozen law es (write e d z) e hn _ ht
      rw [read_state, read_write, Function.update_self] at e1
      exact hz e1.symm

def pathProb (P : SpectralSampler.Profile p) (v : R p) (y : Path p) (e : Event p) :=
  scalar (positive P.gadget e) (exactCenter v e (before P.ok y e)) (y e)

theorem transcript_apply (P : SpectralSampler.Profile p) (v : R p) (y : Path p) :
    exactTranscript P.gadget v (state P.ok y) = ∏ e, pathProb P v y e := by
  rw [exactTranscript, path_steps P.ok _ y _ _ (by intro i j k _; rfl) (ordered p)
    (fun _ _ b _ => in_schedule b) (fun b => by simp [in_schedule, read])]
  change ((schedule p).map (pathProb P v y)).prod = _
  rw [schedule_eq, List.map_ofFn, List.prod_ofFn]
  exact (order p).symm.prod_comp _

end
end AdvancedEncryption.ExpLUT.Practical.Gadget
