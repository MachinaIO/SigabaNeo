import SigabaNeoStd.Lattices.PKE.Regev.GameWords

/-!
# The simulation on a uniform public key hides the challenge bit

The challenge is answered at most once, so its coins can be drawn before the adversary runs
(`draw_early`). The leftover hash lemma (`masks_close`) then replaces the joint law of a uniform
public key and the unshifted ciphertext by a uniform key and a uniform ciphertext. A uniform
ciphertext shifted by either message is uniform (`uniform_shift`), so the result does not depend on
the challenge bit (`statistical`).
-/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.Ops

open SigabaNeo.DSL Cslib Cslib.Probability Matrix
open Regev.Math (Vec Mat Public Cipher Coins unif encrypt shift mask dim width rows matrixBits
  loss loss_nonneg masks_close uniform_shift)

noncomputable section

variable {κ : ℕ}

private theorem fin5_cases' (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> simp

/-- The simulated challenger and random oracle, with the unshifted ciphertext of the challenge
drawn from `D`. -/
def simH (κ : ℕ) (b : Bool) (p : Public (rows κ) (dim κ) (width κ)) (ρ : Bits)
    (D : PMF (Cipher (dim κ) (width κ))) : Fin 5 × Bits → StateT SimState PMF Bits := fun q st =>
  match q.1.val with
  | 1 => match st.table.lookup q.2 with
    | some y => PMF.pure (y, st)
    | none => (roAnswer κ).map fun y => (y, { st with table := st.table ++ [(q.2, y)] })
  | 3 => PMF.pure (pkWord ρ p.2, st)
  | 4 => match decodeLR q.2, st.used with
    | some (x, y), false => D.map fun c =>
        (ctWord (shift (if b then y else x) c), { st with used := true })
    | _, _ => PMF.pure ([], st)
  | _ => PMF.pure ([], st)

/-- The unshifted ciphertext of an encryption under `p`. -/
def masks (p : Public (rows κ) (dim κ) (width κ)) : PMF (Cipher (dim κ) (width κ)) :=
  (unif (Coins (rows κ))).map (mask p)

theorem simHandler_eq (b : Bool) (p : Public (rows κ) (dim κ) (width κ)) (ρ : Bits) :
    simHandler κ b p ρ = simH κ b p ρ (masks p) := by
  funext q st
  obtain ⟨i, x⟩ := q
  rcases fin5_cases' i with rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · show (match decodeLR x, st.used with
      | some (x, y), false => (unif (Coins (rows κ))).map fun c =>
          (ctWord (encrypt p (if b then y else x) c), { st with used := true })
      | _, _ => PMF.pure ([], st)) = (match decodeLR x, st.used with
      | some (x, y), false => (masks p).map fun c =>
          (ctWord (shift (if b then y else x) c), { st with used := true })
      | _, _ => PMF.pure ([], st))
    split
    · rw [masks, PMF.map_comp]
      rfl
    · rfl

/-- Every query but an accepted challenge has a law that depends neither on the bit nor on `D`,
and keeps the flag. -/
theorem cases_query (p : Public (rows κ) (dim κ) (width κ)) (ρ : Bits) (q : Fin 5 × Bits)
    (st : SimState) :
    (∃ L : PMF (Bits × SimState), (∀ b D, simH κ b p ρ D q st = L) ∧
      ∀ z ∈ L.support, z.2.used = st.used) ∨
    (st.used = false ∧ ∃ v : Bool × Bool, ∀ b D, simH κ b p ρ D q st =
      D.map fun c => (ctWord (shift (if b then v.2 else v.1) c), { st with used := true })) := by
  have idle : ∀ w : Bits, ∀ z ∈ (PMF.pure (w, st)).support, z.2.used = st.used := by
    intro w z hz
    cases (PMF.mem_support_pure_iff _ _).mp hz
    rfl
  obtain ⟨i, x⟩ := q
  unfold simH
  split
  · left
    refine ⟨_, fun _ _ => rfl, ?_⟩
    split
    · exact idle _
    · intro z hz
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      rfl
  · exact .inl ⟨_, fun _ _ => rfl, idle _⟩
  · cases hd : decodeLR x with
    | none => exact .inl ⟨_, fun _ _ => rfl, idle _⟩
    | some v =>
      cases hu : st.used with
      | true => exact .inl ⟨_, fun _ _ => rfl, fun z hz => (idle [] z hz).trans hu⟩
      | false => exact .inr ⟨rfl, v, fun _ _ => rfl⟩
  · exact .inl ⟨_, fun _ _ => rfl, idle _⟩

open ProbOracleComp in
/-- After the challenge, `D` is never read. -/
theorem spent {α : Type} (p : Public (rows κ) (dim κ) (width κ)) (ρ : Bits)
    (P : ProbOracleComp (fun _ : Fin 5 × Bits => Bits) α) (st : SimState) (hs : st.used = true)
    (b : Bool) (D D' : PMF (Cipher (dim κ) (width κ))) :
    runWith (simH κ b p ρ D) P st = runWith (simH κ b p ρ D') P st := by
  induction P using ProbOracleComp.induction generalizing st with
  | pure a => simp
  | sample_bind n k ih => simp only [runWith_sample_bind, ih _ _ hs]
  | query_bind q k ih =>
    obtain ⟨L, hL, hl⟩ | ⟨hf, -⟩ := cases_query p ρ q st
    · simp only [runWith_bind, runWith_query, hL]
      exact PMF.bind_congr_support _ fun z hz => ih z.1 z.2 ((hl z hz).trans hs)
    · rw [hs] at hf
      cases hf

open ProbOracleComp in
/-- The unshifted ciphertext of the challenge can be drawn before the run. -/
theorem draw_early {α : Type} (b : Bool) (p : Public (rows κ) (dim κ) (width κ)) (ρ : Bits)
    (P : ProbOracleComp (fun _ : Fin 5 × Bits => Bits) α) (st : SimState)
    (D : PMF (Cipher (dim κ) (width κ))) :
    runWith (simH κ b p ρ D) P st = D.bind fun c => runWith (simH κ b p ρ (PMF.pure c)) P st := by
  induction P using ProbOracleComp.induction generalizing st with
  | pure a => simp
  | sample_bind n k ih =>
    simp only [runWith_sample_bind]
    rw [PMF.bind_comm D]
    exact congrArg _ (funext fun i => ih i st)
  | query_bind q k ih =>
    simp only [runWith_bind, runWith_query]
    obtain ⟨L, hL, -⟩ | ⟨-, v, hv⟩ := cases_query p ρ q st
    · simp only [hL]
      rw [PMF.bind_comm D]
      exact congrArg _ (funext fun z => ih z.1 z.2)
    · simp only [hv, PMF.bind_map, PMF.pure_map, PMF.pure_bind, Function.comp_def]
      congr 1
      funext c
      exact spent p ρ _ _ rfl b _ _

/-- With a uniform unshifted ciphertext, the challenger does not depend on the bit. -/
theorem uniform_independent (b : Bool) (p : Public (rows κ) (dim κ) (width κ)) (ρ : Bits) :
    simH κ b p ρ (unif (Cipher (dim κ) (width κ))) =
      simH κ false p ρ (unif (Cipher (dim κ) (width κ))) := by
  funext q st
  obtain ⟨L, hL, -⟩ | ⟨-, v, hv⟩ := cases_query p ρ q st
  · rw [hL, hL]
  · have h (m : Bool) :
        (unif (Cipher (dim κ) (width κ))).map
          (fun c => (ctWord (shift m c), { st with used := true })) =
        (unif (Cipher (dim κ) (width κ))).map (fun c => (ctWord c, { st with used := true })) := by
      have he := congrArg (PMF.map fun c : Cipher (dim κ) (width κ) =>
        (ctWord c, { st with used := true })) (uniform_shift m)
      rw [PMF.map_comp] at he
      exact he
    rw [hv, hv, h, h]

/-- The run of the adversary on the public key `p` with a fixed unshifted ciphertext. -/
def fixed (A : Program 5) (b : Bool)
    (z : Public (rows κ) (dim κ) (width κ) × Cipher (dim κ) (width κ)) : PMF Bits :=
  (seedLaw κ).bind fun ρ =>
    (A.runWith (simH κ b z.1 ρ (PMF.pure z.2)) (input κ) { table := [(ρ, matWord z.1.1)] }).map
      Prod.fst

theorem early (A : Program 5) (b : Bool) (p : Public (rows κ) (dim κ) (width κ))
    (D : PMF (Cipher (dim κ) (width κ))) :
    ((seedLaw κ).bind fun ρ =>
      (A.runWith (simH κ b p ρ D) (input κ) { table := [(ρ, matWord p.1)] }).map Prod.fst) =
      (D.map (p, ·)).bind (fixed A b) := by
  simp only [Program.runWith, fixed, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm D]
  congr 1
  funext ρ
  rw [draw_early, PMF.map_bind]

/-- The output of the adversary against the simulation on a uniform key with a uniform
ciphertext: it does not depend on the challenge bit. -/
def idealOutput (κ : ℕ) (A : Program 5) : PMF Bits :=
  (unif (Public (rows κ) (dim κ) (width κ))).bind fun p => (seedLaw κ).bind fun ρ =>
    (A.runWith (simH κ false p ρ (unif (Cipher (dim κ) (width κ)))) (input κ)
      { table := [(ρ, matWord p.1)] }).map Prod.fst

theorem uniform_output (A : Program 5) (b : Bool) :
    ((unif (Public (rows κ) (dim κ) (width κ))).bind fun p =>
      (unif (Cipher (dim κ) (width κ))).map (p, ·)).bind (fixed A b) = idealOutput κ A := by
  rw [PMF.bind_bind, idealOutput]
  congr 1
  funext p
  rw [← early]
  simp only [uniform_independent]

theorem output_close (κ : ℕ) (A : Program 5) (b : Bool) :
    CloseTo ((unif (Public (rows κ) (dim κ) (width κ))).bind (simulate κ A b)) (idealOutput κ A)
      (ENNReal.ofReal (loss (rows κ) (dim κ) (width κ))) := by
  have hm : 0 < rows κ := Regev.Math.rows_pos κ
  have h := (masks_close hm (dim κ) (width κ)).bind_left (fixed A b)
  rw [← uniform_output A b]
  have he : (unif (Public (rows κ) (dim κ) (width κ))).bind (simulate κ A b) =
      ((unif (Public (rows κ) (dim κ) (width κ))).bind fun p => (masks p).map (p, ·)).bind
        (fixed A b) := by
    rw [PMF.bind_bind]
    congr 1
    funext p
    rw [simulate, ← early]
    simp only [simHandler_eq]
  rw [he]
  simp only [masks, PMF.map_comp, Function.comp_def]
  exact h

/-- **The simulation on a uniform key is close to a law independent of the bit.** -/
theorem statistical (κ : ℕ) (A : Program 5) (b : Bool) :
    |prob ((unif (Public (rows κ) (dim κ) (width κ))).bind (simulate κ A b)) accepts -
      prob (idealOutput κ A) accepts| ≤ loss (rows κ) (dim κ) (width κ) :=
  CloseTo.abs_toReal_sub_le (loss_nonneg ..) (output_close κ A b) {w | accepts w = true}

end

end SigabaNeo.Lattices.PKE.Regev
