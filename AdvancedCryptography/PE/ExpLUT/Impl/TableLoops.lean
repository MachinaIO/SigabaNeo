import PE.ExpLUT.Impl.TableInit

/-!
# Loops of the main phase of the `TableParse` machine

The counter idiom on the stores `G c m` (`run_forN_ms`), closed forms of iterates
(`iterate_closed`) and the words facts used by the blocks.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords SigabaNeo.ComponentMachines.ExpLUTTable
open scoped Prog

namespace TableTM

/-- **The counter idiom on `G c m`**: a counter tape `ct` that is the field `set` of `MS`. -/
theorem run_forN_ms (ct t : Fin 48) (body : Prog 48) (c : Cs) (set : MS → List Bool → MS)
    (hset : ∀ m w, Function.update (G c m) ct w = G c (set m w))
    (hss : ∀ m w w', set (set m w) w' = set m w')
    (step : MS → MS) (I : MS → Prop)
    (hstep : ∀ a w, I a → run body (G c (set a w)) = G c (set (step a) w))
    (hI : ∀ a, I a → I (step a)) (m : MS) (hm : set m [] = m) (ha : I m) :
    run (forN ct t body) (G c m) = G c (set (step^[(G c m t).length] m) []) := by
  have h := run_forN_G ct t body (fun a => G c (set a [])) step I
    (fun a => by
      have := congrFun (hset a []) ct
      simp only [Function.update_self] at this
      exact this.symm)
    (fun a w ha => by
      rw [hset, hss, hstep a w ha, hset, hss])
    hI m ha
  simpa only [hm] using h

theorem upd42 (c : Cs) (m : MS) (w : List Bool) :
    Function.update (G c m) 42 w = G c { m with c1 := w } := by
  simp only [G]; rw [update_ofList _ _ _ (by simp [Gl])]; rfl
theorem upd43 (c : Cs) (m : MS) (w : List Bool) :
    Function.update (G c m) 43 w = G c { m with c2 := w } := by
  simp only [G]; rw [update_ofList _ _ _ (by simp [Gl])]; rfl
theorem upd44 (c : Cs) (m : MS) (w : List Bool) :
    Function.update (G c m) 44 w = G c { m with c3 := w } := by
  simp only [G]; rw [update_ofList _ _ _ (by simp [Gl])]; rfl
theorem upd45 (c : Cs) (m : MS) (w : List Bool) :
    Function.update (G c m) 45 w = G c { m with c4 := w } := by
  simp only [G]; rw [update_ofList _ _ _ (by simp [Gl])]; rfl

/-- The loop on counter `c3` (tape `44`). -/
theorem run_forN44 (t : Fin 48) (body : Prog 48) (c : Cs) (step : MS → MS) (I : MS → Prop)
    (hstep : ∀ a w, I a → run body (G c { a with c3 := w }) = G c { step a with c3 := w })
    (hI : ∀ a, I a → I (step a)) (m : MS) (hm : m.c3 = []) (ha : I m) :
    run (forN 44 t body) (G c m) = G c { step^[(G c m t).length] m with c3 := [] } :=
  run_forN_ms 44 t body c (fun m w => { m with c3 := w }) (upd44 c) (fun _ _ _ => rfl) step I
    hstep hI m (by rw [← hm]) ha

/-- The loop on counter `c2` (tape `43`). -/
theorem run_forN43 (t : Fin 48) (body : Prog 48) (c : Cs) (step : MS → MS) (I : MS → Prop)
    (hstep : ∀ a w, I a → run body (G c { a with c2 := w }) = G c { step a with c2 := w })
    (hI : ∀ a, I a → I (step a)) (m : MS) (hm : m.c2 = []) (ha : I m) :
    run (forN 43 t body) (G c m) = G c { step^[(G c m t).length] m with c2 := [] } :=
  run_forN_ms 43 t body c (fun m w => { m with c2 := w }) (upd43 c) (fun _ _ _ => rfl) step I
    hstep hI m (by rw [← hm]) ha

/-- The loop on counter `c1` (tape `42`). -/
theorem run_forN42 (t : Fin 48) (body : Prog 48) (c : Cs) (step : MS → MS) (I : MS → Prop)
    (hstep : ∀ a w, I a → run body (G c { a with c1 := w }) = G c { step a with c1 := w })
    (hI : ∀ a, I a → I (step a)) (m : MS) (hm : m.c1 = []) (ha : I m) :
    run (forN 42 t body) (G c m) = G c { step^[(G c m t).length] m with c1 := [] } :=
  run_forN_ms 42 t body c (fun m w => { m with c1 := w }) (upd42 c) (fun _ _ _ => rfl) step I
    hstep hI m (by rw [← hm]) ha

/-- An iterate with a closed form. -/
theorem iterate_closed {α : Type} (f : α → α) (g : ℕ → α) (n : ℕ)
    (hs : ∀ j < n, f (g j) = g (j + 1)) : f^[n] (g 0) = g n := by
  suffices h : ∀ j ≤ n, f^[j] (g 0) = g j from h n le_rfl
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih (by omega), hs j (by omega)]

/-! ### Words -/

theorem bitsVal_drop : ∀ (k : ℕ) (l : List Bool), bitsVal (l.drop k) = bitsVal l % 2 ^ (l.length - k)
  | 0, l => by rw [List.drop_zero, Nat.sub_zero, Nat.mod_eq_of_lt (bitsVal_lt l)]
  | k + 1, [] => by simp
  | k + 1, x :: l => by
    rw [List.drop_succ_cons, bitsVal_drop k l, bitsVal, List.length_cons,
      show l.length + 1 - (k + 1) = l.length - k by omega]
    have h1 : 2 ^ (l.length - k) ∣ 2 ^ l.length := Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨q, hq⟩ := h1
    rw [hq, Nat.mul_comm (2 ^ (l.length - k)) q, ← Nat.mul_assoc, Nat.add_comm,
      Nat.add_mul_mod_self_right]

theorem bitsVal_rep_append : ∀ (n : ℕ) (l : List Bool),
    bitsVal (List.replicate n false ++ l) = bitsVal l
  | 0, _ => rfl
  | n + 1, l => by
    rw [List.replicate_succ, List.cons_append, bitsVal_cons_false, bitsVal_rep_append n l]

/-- A word cut on the left: the low bits. -/
theorem drop_replicate_bitsBE (b n x : ℕ) :
    (List.replicate b false ++ Component.bitsBE n x).drop n = Component.bitsBE b (x % 2 ^ n % 2 ^ b) := by
  refine eq_bitsBE (by simp [Component.length_bitsBE]) ?_
  rw [bitsVal_drop]
  simp only [List.length_append, List.length_replicate, Component.length_bitsBE, Nat.add_sub_cancel,
    bitsVal_rep_append, bitsVal_bitsBE]

end TableTM

end AdvancedCryptography.ExpLUT.Arch
