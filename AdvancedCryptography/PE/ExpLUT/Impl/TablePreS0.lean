import CslibFrontier.Foundations.Data.Nat.BinarySize
import PE.ExpLUT.Impl.TablePreTime

/-!
# The time of the `S = 0` branch of the `TableParse` machine

`degS0` writes the zero table and the zero modes, then runs `T 2^b (b + 1)` empty rounds over the
long words: its time is `Θ(Rm 0 b T · Bm 0 b T M Wl)` (`time_degS0_le`, `time_degS0_ge`).
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Words SigabaNeo.ComponentMachines.TableLoops
open scoped Prog

namespace TableTM

section
variable {k : ℕ}

/-- A counted loop whose body leaves the store alone, from above. -/
theorem TB.forNId {M : ℕ} (c t : Fin k) (body : Prog k) (s : Tape.Store k)
    (hb : ∀ w, run body (Function.update s c w) = Function.update s c w) (hs0 : maxLen s ≤ M)
    {R : ℕ} (hR : ∀ w : List Bool, w.length ≤ (s t).length → TB M body (Function.update s c w) R) :
    TB M (forN c t body) s (2 * M + 5 + (2 + (s t).length * (2 * M + 4 + R))) := by
  have ht : (s t).length ≤ M := (length_le_maxLen s t).trans hs0
  refine TB.forNG c t body (fun _ => s) (fun a w => hb w) s rfl hs0 (fun j hj => ?_)
    (fun j hj => hR _ (by simp))
  exact maxLen_update_le _ _ _ hs0 (by simp; omega)

/-- A counted loop whose body leaves the store alone, from below. -/
theorem exactTime_forNId_ge (c t : Fin k) (body : Prog k) (s : Tape.Store k)
    (hb : ∀ w, run body (Function.update s c w) = Function.update s c w) {R : ℕ}
    (hR : ∀ w : List Bool, R ≤ exactTime body (Function.update s c w)) :
    (s t).length * R ≤ exactTime (forN c t body) s := by
  rw [forN, exactTime_seq, run_copy, exactTime_loop]
  have hit := roundStep_iter_G c body (fun _ : Unit => s) id (fun _ w => hb w)
  simp only [Function.update_self]
  split_ifs with h
  · rw [h]; simp
  · have : ∑ _j ∈ Finset.range (s t).length, R ≤ ∑ j ∈ Finset.range (s t).length,
        ((2 * maxLen ((roundStep c body)^[j] (Function.update s c (s t))) + 3 +
          exactTime body (tailAt c ((roundStep c body)^[j] (Function.update s c (s t))))) + 1) :=
      Finset.sum_le_sum fun j _ => by
        rw [hit j () (s t), tailAt, Function.update_self, Function.update_idem]
        have := hR ((s t).drop j).tail; omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega

end

theorem pre_arith (A P C sS b W sb T sT B Q : ℕ) (hB : 1 ≤ B) (hQ : 1 ≤ Q)
    (c1 : sS ≤ Q) (c2 : A + 1 ≤ Q) (c3 : C ≤ Q) (c4 : A * P ≤ Q) (c5 : sb + b + 1 ≤ Q)
    (c6 : b * W ≤ Q) (c7 : sT + T + 1 ≤ Q) (c8 : T * W ≤ Q) (c9 : T * W * b ≤ Q)
    (c10 : C * (A + 1) ≤ Q) (_c11 : P ≤ Q) (_c12 : W ≤ Q) :
    let L := 2 * B
    (30 * (2 * L + 5) + (2 + sS * (4 * L + 8))) +
      (6 * (2 * L + 5) + ((4 * (2 * L + 5) + 2 * (2 + (A + 1) * (6 * L + 12))) +
      ((10 * (2 * L + 5) + 20 * (A + C + 2) * (L + 1)) +
      ((2 * L + 5 + ((2 * L + 5 + (2 + A * (2 * L + 4 + (2 * L + 5 +
        (2 + P * 1 * (4 * L + 9)))))) + (2 * L + 5 + (2 + C * (4 * L + 7))))) +
      ((20 * (sb + b + 1) * (L + 1) + (2 * L + 5 + (2 * L + 5 +
        (2 + b * (2 * L + 4 + (2 * L + 5 + (2 + W * 1 * (4 * L + 9)))))))) +
      ((2 * L + 5 + (2 * L + 5)) +
      (20 * (sT + T + 1) * (L + 1) +
      (rOut L T (rOut L W (rIn L b)) +
      ((2 * L + 5) +
      (rOut L C (rIn L (A + 1)) +
      10 * (2 * L + 5))))))))))) ≤ 2000 * (Q * B) := by
  intro L
  simp only [L, rOut, rIn]
  have hQB : Q ≤ Q * B := Nat.le_mul_of_pos_right _ hB
  have m := fun X (h : X ≤ Q) => Nat.mul_le_mul_right B h
  nlinarith [m _ c1, m _ c2, m _ c3, m _ c4, m _ c5, m _ c6, m _ c7, m _ c8, m _ c9, m _ c10,
    m _ _c11, m _ _c12, m _ (le_refl Q), m _ hQ]

theorem pre_counts (A P C sS b W sb T sT Q : ℕ) (hQe : Q = T * (P * (A + 1)) + T * (W * (A + b + 1)) + T)
    (hT : 1 ≤ T) (hCP : C ≤ P) (hAP : A < P) (hbW : b < W) (hsS : sS ≤ A) (hsb : sb ≤ b)
    (hsT : sT ≤ T) :
    1 ≤ Q ∧ sS ≤ Q ∧ A + 1 ≤ Q ∧ C ≤ Q ∧ A * P ≤ Q ∧ sb + b + 1 ≤ Q ∧ b * W ≤ Q ∧
      sT + T + 1 ≤ Q ∧ T * W ≤ Q ∧ T * W * b ≤ Q ∧ C * (A + 1) ≤ Q ∧ P ≤ Q ∧ W ≤ Q := by
  subst hQe
  have h1 : P * (A + 1) ≤ T * (P * (A + 1)) := Nat.le_mul_of_pos_left _ hT
  have h2 : W * (A + b + 1) ≤ T * (W * (A + b + 1)) := Nat.le_mul_of_pos_left _ hT
  have h3 : P ≤ P * (A + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : W ≤ W * (A + b + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h5 : T * W ≤ T * (W * (A + b + 1)) := Nat.mul_le_mul_left _ h4
  have h6 : W * (b + 1) ≤ W * (A + b + 1) := Nat.mul_le_mul_left _ (by omega)
  have h7 : T * (W * b) ≤ T * (W * (A + b + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
  have h8 : C * (A + 1) ≤ P * (A + 1) := Nat.mul_le_mul_right _ hCP
  have h9 : A * P ≤ P * (A + 1) := by nlinarith
  have h10 : b * W ≤ W * (A + b + 1) := by nlinarith
  have h11 : 2 * b + 1 ≤ W * (b + 1) := by nlinarith
  have h12 : T ≤ T * (P * (A + 1)) := Nat.le_mul_of_pos_right _ (by nlinarith)
  have h13 : T ≤ T * W := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by rw [Nat.mul_assoc]; omega, by omega, by omega, by omega⟩

theorem maxLen_I0_le (S b T M Wl : ℕ) (W : List Bool) (l : ℕ) (hW : W.length = M) :
    maxLen (ofList (I0 S b T M Wl W l) : Tape.Store 48) ≤ Bm S b T M Wl := by
  refine maxLen_ofList_le ?_
  have := size_le_self T; have := size_le_self M; have := size_le_self Wl
  simp only [I0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Component.length_bitsBE, hW, Bm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le (T * 2 ^ b * b),
    Nat.zero_le (2 ^ aw S * aw S), Nat.zero_le (2 ^ b)]

set_option maxHeartbeats 4000000 in
/-- **The time of the prelude.** -/
theorem time_pre {S T : ℕ} (hS : 0 < S) (hT : 0 < T) (b M Wl : ℕ) (W : List Bool) (l : ℕ)
    (hW : W.length = M) :
    exactTime pre (ofList (I0 S b T M Wl W l)) ≤ 2000 * (Rm S b T * Bm S b T M Wl) := by
  set B := Bm S b T M Wl with hB
  set Q := Rm S b T with hQ
  have hA8 : 8 ≤ (aw S) := eight_le_aw hS
  have hCP : 256 * S ≤ 2 ^ (aw S) := TableSpec.le_pow_tableAddress S
  have hAP : (aw S) < 2 ^ (aw S) := Nat.lt_two_pow_self
  have hb2 : b < 2 ^ b := Nat.lt_two_pow_self
  have hsS : Nat.size S ≤ (aw S) := size_le_aw hS
  have hsb := size_le_self b
  have hsT := size_le_self T
  have hPA : 2 ^ (aw S) * (aw S) ≤ B := by simp only [hB, Bm]; omega
  have hBb : T * 2 ^ b * b + 2 ^ b + T + Wl + Nat.size S + Nat.size b + 1 ≤ B := by
    simp only [hB, Bm]; omega
  have hP : 2 ^ (aw S) ≤ B := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hPA
  have hT1 : T * 1 ≤ T * 2 ^ b := Nat.mul_le_mul_left _ Nat.one_le_two_pow
  have hRA : 256 * S * ((aw S) + 1) ≤ 2 * B := by
    have := Nat.mul_le_mul_right ((aw S) + 1) hCP
    nlinarith
  have hL := time_pre_L hS b T M Wl W l (2 * B) (by have := maxLen_I0_le S b T M Wl W l hW; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [← Nat.mul_assoc]; omega) hRA
    (by omega) (by omega)
  have hQe : Q = T * (2 ^ aw S * (aw S + 1)) + T * (2 ^ b * (aw S + b + 1)) + T := by
    simp only [hQ, Rm]; ring
  obtain ⟨q0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ :=
    pre_counts (aw S) (2 ^ aw S) (256 * S) (Nat.size S) b (2 ^ b) (Nat.size b) T (Nat.size T) Q
      hQe hT hCP hAP hb2 hsS hsb hsT
  have hB1 : 1 ≤ B := by simp only [hB, Bm]; omega
  exact hL.trans (pre_arith (aw S) (2 ^ aw S) (256 * S) (Nat.size S) b (2 ^ b) (Nat.size b) T
    (Nat.size T) B Q hB1 q0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12)

theorem run_nop46 (s : Tape.Store 48) : run (nop 46) s = s := by
  simp only [nop, run_prim, Prim.apply, Function.update_eq_self]

theorem run_loop3_in (s : Tape.Store 48) (h44 : s 44 = []) (w : List Bool) :
    run (forN 44 20 (nop 46)) (Function.update s 43 w) = Function.update s 43 w :=
  run_forN_id 44 20 _ _ (by usimp; exact h44) (fun _ => run_nop46 _)

theorem run_loop3_mid (s : Tape.Store 48) (h43 : s 43 = []) (h44 : s 44 = []) (w : List Bool) :
    run (forN 43 14 (forN 44 20 (nop 46))) (Function.update s 42 w) = Function.update s 42 w :=
  run_forN_id 43 14 _ _ (by usimp; exact h43) (fun w' => by
    rw [run_loop3_in _ (by usimp; exact h44)])

/-- The empty rounds, from below. -/
theorem time_loop3_ge (X : Tape.Store 48) (h43 : X 43 = []) (h44 : X 44 = []) {m : ℕ}
    (hm : ∀ a b c, m ≤ maxLen (Function.update (Function.update (Function.update X 42 a) 43 b) 44 c)) :
    (X 15).length * ((X 14).length * ((X 20).length * (2 * m + 3))) ≤
      exactTime (forN 42 15 (forN 43 14 (forN 44 20 (nop 46)))) X := by
  refine exactTime_forNId_ge 42 15 _ X (run_loop3_mid X h43 h44) (fun a => ?_)
  have e14 : (Function.update X 42 a 14) = X 14 := by usimp
  rw [← e14]
  refine exactTime_forNId_ge 43 14 _ _ (run_loop3_in _ (by usimp; exact h44)) (fun b => ?_)
  have e20 : (Function.update (Function.update X 42 a) 43 b 20) = X 20 := by usimp
  rw [← e20]
  refine exactTime_forNId_ge 44 20 _ _ (fun _ => run_nop46 _) (fun c => ?_)
  rw [nop, exactTime_prim]
  have := hm a b c
  simp only [Prim.pad]; omega

/-- The empty rounds, from above. -/
theorem TB_loop3 (X : Tape.Store 48) (h43 : X 43 = []) (h44 : X 44 = []) {L : ℕ}
    (hL : maxLen X ≤ L) :
    TB L (forN 42 15 (forN 43 14 (forN 44 20 (nop 46)))) X
      (rOut L (X 15).length (rOut L (X 14).length (rOut L (X 20).length (2 * L + 5)))) := by
  have h15 : (X 15).length ≤ L := (length_le_maxLen X 15).trans hL
  have h14 : (X 14).length ≤ L := (length_le_maxLen X 14).trans hL
  have h20 : (X 20).length ≤ L := (length_le_maxLen X 20).trans hL
  refine TB.forNId 42 15 _ X (run_loop3_mid X h43 h44) hL (fun a ha => ?_)
  have e14 : (Function.update X 42 a 14) = X 14 := by usimp
  rw [← e14]
  refine TB.forNId 43 14 _ _ (run_loop3_in _ (by usimp; exact h44))
    (maxLen_update_le _ _ _ hL (by omega)) (fun b hb => ?_)
  have e20 : (Function.update (Function.update X 42 a) 43 b 20) = X 20 := by usimp
  rw [← e20]
  refine TB.forNId 44 20 _ _ (fun _ => run_nop46 _)
    (maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hL (by omega)) (by rw [e14] at hb; omega))
    (fun c hc => TB.prim _ ?_)
  refine maxLen_update_le _ _ _ (maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hL (by omega))
    (by rw [e14] at hb; omega)) (by rw [e20] at hc; omega)

theorem aw_zero : aw 0 = 0 := by simp [aw, PE.BranchingProgram.Growing.tableAddress]

/-- The store before the empty rounds. -/
abbrev X7 (b T M Wl : ℕ) (W : List Bool) (l : ℕ) : Tape.Store 48 :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (ofList (I0 0 b T M Wl W l)) 17 (List.replicate b true)) 14
    (List.replicate (2 ^ b) true)) 15 (List.replicate T true)) 33
    (List.replicate (T * 2 ^ b * b) false)) 47 (List.replicate T false)) 20
    (List.replicate b true ++ [true])


theorem run_loop3 (s : Tape.Store 48) (h42 : s 42 = []) (h43 : s 43 = []) (h44 : s 44 = []) :
    run (forN 42 15 (forN 43 14 (forN 44 20 (nop 46)))) s = s :=
  run_forN_id 42 15 _ _ h42 (run_loop3_mid s h43 h44)

theorem degS0_split (b T M Wl : ℕ) (W : List Bool) (l : ℕ) :
    exactTime degS0 (ofList (I0 0 b T M Wl W l)) =
      exactTime preU (ofList (I0 0 b T M Wl W l)) +
      (exactTime preT (Function.update (Function.update (ofList (I0 0 b T M Wl W l)) 17
        (List.replicate b true)) 14 (List.replicate (2 ^ b) true)) +
      (exactTime preTab (Function.update (Function.update (Function.update
        (ofList (I0 0 b T M Wl W l)) 17 (List.replicate b true)) 14 (List.replicate (2 ^ b) true))
        15 (List.replicate T true)) +
      (exactTime (cp (k := 48) 47 15) (Function.update (Function.update (Function.update (Function.update
        (ofList (I0 0 b T M Wl W l)) 17 (List.replicate b true)) 14 (List.replicate (2 ^ b) true))
        15 (List.replicate T true)) 33 (List.replicate (T * 2 ^ b * b) false)) +
      (exactTime (Pm (.carry zeroOp 47 47)) (Function.update (Function.update (Function.update
        (Function.update (Function.update (ofList (I0 0 b T M Wl W l)) 17 (List.replicate b true))
        14 (List.replicate (2 ^ b) true)) 15 (List.replicate T true)) 33
        (List.replicate (T * 2 ^ b * b) false)) 47 (List.replicate T true)) +
      (exactTime (cp (k := 48) 20 17) (Function.update (Function.update (Function.update
        (Function.update (Function.update (ofList (I0 0 b T M Wl W l)) 17 (List.replicate b true))
        14 (List.replicate (2 ^ b) true)) 15 (List.replicate T true)) 33
        (List.replicate (T * 2 ^ b * b) false)) 47 (List.replicate T false)) +
      (exactTime (Pm (.snoc 20 true)) (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update (ofList (I0 0 b T M Wl W l)) 17
        (List.replicate b true)) 14 (List.replicate (2 ^ b) true)) 15 (List.replicate T true)) 33
        (List.replicate (T * 2 ^ b * b) false)) 47 (List.replicate T false)) 20
        (List.replicate b true)) +
      (exactTime (forN 42 15 (forN 43 14 (forN 44 20 (nop 46)))) (X7 b T M Wl W l) +
      (exactTime (clr (k := 48) 20) (X7 b T M Wl W l) +
      exactTime (Pm (.cons 32 false)) (Function.update (X7 b T M Wl W l) 20 []))))))))) ∧
    run degS0 (ofList (I0 0 b T M Wl W l)) =
      Function.update (Function.update (X7 b T M Wl W l) 20 []) 32 [false] := by
  simp only [degS0, seqs, exactTime_seq, run_seq]
  rw [run_preU (b := b) _ rfl rfl rfl rfl rfl rfl]
  rw [run_preT _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)
    (by usimp <;> rfl)]
  rw [run_preTab _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)
    (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)]
  have e1 : run (cp (k := 48) 47 15) (Function.update (Function.update (Function.update (Function.update
        (ofList (I0 0 b T M Wl W l)) 17 (List.replicate b true)) 14 (List.replicate (2 ^ b) true))
        15 (List.replicate T true)) 33 (List.replicate (T * 2 ^ b * b) false)) =
      Function.update (Function.update (Function.update (Function.update (Function.update
        (ofList (I0 0 b T M Wl W l)) 17 (List.replicate b true)) 14 (List.replicate (2 ^ b) true))
        15 (List.replicate T true)) 33 (List.replicate (T * 2 ^ b * b) false)) 47
        (List.replicate T true) := by
    simp only [cp, run_prim, Prim.apply]; usimp
  have e2 : ∀ s : Tape.Store 48, s 47 = List.replicate T true →
      run (Pm (.carry zeroOp 47 47)) s = Function.update s 47 (List.replicate T false) := by
    intro s h; simp only [Pm, run_prim, Prim.apply, carryOp_zeroOp_snd, h, List.length_replicate]
  have e3 : ∀ s : Tape.Store 48, s 17 = List.replicate b true →
      run (cp 20 17) s = Function.update s 20 (List.replicate b true) := by
    intro s h; simp only [cp, run_prim, Prim.apply, h]
  have e4 : ∀ s : Tape.Store 48, s 20 = List.replicate b true →
      run (Pm (.snoc 20 true)) s = Function.update s 20 (List.replicate b true ++ [true]) := by
    intro s h; simp only [Pm, run_prim, Prim.apply, h]
  rw [e1, e2 _ (by usimp), e3 _ (by usimp), e4 _ (by usimp), Function.update_idem]
  rw [run_loop3 _ (by usimp; rfl) (by usimp; rfl) (by usimp; rfl)]
  have e5 : ∀ s : Tape.Store 48, run (clr 20) s = Function.update s 20 [] := by
    intro s; simp only [clr, run_prim, Prim.apply]
  have e6 : ∀ s : Tape.Store 48, s 32 = [] →
      run (Pm (.cons 32 false)) s = Function.update s 32 [false] := by
    intro s h; simp only [Pm, run_prim, Prim.apply, h]
  rw [e5, e6 _ (by usimp; rfl)]
  simp only [Function.update_idem]
  exact ⟨trivial, trivial⟩

theorem Rm_zero (b T : ℕ) : Rm 0 b T = T * (2 ^ b * (b + 1)) + 2 * T := by
  simp only [Rm, aw_zero]; ring

theorem Bm_zero (b T M Wl : ℕ) :
    Bm 0 b T M Wl = M + Wl + T + T * 2 ^ b * b + 2 ^ b + Nat.size b + 1 := by
  simp only [Bm, aw_zero, Nat.size_zero]; ring

/-- **The output length of the `S = 0` branch.** -/
theorem maxLen_degS0 (b T M Wl : ℕ) (W : List Bool) (l : ℕ) (hW : W.length = M) :
    maxLen (run degS0 (ofList (I0 0 b T M Wl W l))) ≤ Bm 0 b T M Wl := by
  rw [(degS0_split b T M Wl W l).2]
  have h0 := maxLen_I0_le 0 b T M Wl W l hW
  have hb2 : b < 2 ^ b := Nat.lt_two_pow_self
  rw [Bm_zero] at h0 ⊢
  simp only [X7]
  mlen
  all_goals simp only [List.length_replicate, List.length_append,
    List.length_nil, List.length_cons]
  all_goals omega

/-- **The time of the `S = 0` branch, from below.** -/
theorem time_degS0_ge (b T M Wl : ℕ) (W : List Bool) (l : ℕ) (hW : W.length = M) :
    Rm 0 b T * Bm 0 b T M Wl ≤ 9 * exactTime degS0 (ofList (I0 0 b T M Wl W l)) := by
  set m := M ⊔ Wl ⊔ T ⊔ T * 2 ^ b * b ⊔ 2 ^ b ⊔ Nat.size b with hm
  have hF : (X7 b T M Wl W l 15).length * ((X7 b T M Wl W l 14).length *
      ((X7 b T M Wl W l 20).length * (2 * m + 3))) ≤ exactTime degS0 (ofList (I0 0 b T M Wl W l)) := by
    refine le_trans (time_loop3_ge _ (by usimp; rfl) (by usimp; rfl) (fun a b' c => ?_)) ?_
    · have l5 := length_le_maxLen (Function.update (Function.update (Function.update
        (X7 b T M Wl W l) 42 a) 43 b') 44 c) 5
      have l6 := length_le_maxLen (Function.update (Function.update (Function.update
        (X7 b T M Wl W l) 42 a) 43 b') 44 c) 6
      have l15 := length_le_maxLen (Function.update (Function.update (Function.update
        (X7 b T M Wl W l) 42 a) 43 b') 44 c) 15
      have l33 := length_le_maxLen (Function.update (Function.update (Function.update
        (X7 b T M Wl W l) 42 a) 43 b') 44 c) 33
      have l14 := length_le_maxLen (Function.update (Function.update (Function.update
        (X7 b T M Wl W l) 42 a) 43 b') 44 c) 14
      have l1 := length_le_maxLen (Function.update (Function.update (Function.update
        (X7 b T M Wl W l) 42 a) 43 b') 44 c) 1
      simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at l5 l6 l15 l33 l14 l1
      simp only [ofList_apply, I0, Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero, List.length_replicate,
        Component.length_bitsBE, hW] at l5 l6 l15 l33 l14 l1
      simp only [hm, max_le_iff]
      omega
    · rw [(degS0_split b T M Wl W l).1]
      iterate 7 refine le_trans ?_ (Nat.le_add_left _ _)
      exact Nat.le_add_right _ _
  simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hF
  simp only [List.length_replicate, List.length_append, List.length_singleton] at hF
  rw [Rm_zero, Bm_zero]
  have hB : M + Wl + T + T * 2 ^ b * b + 2 ^ b + Nat.size b + 1 ≤ 3 * (2 * m + 3) := by
    simp only [hm]; omega
  have hW1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hX : T * (2 ^ b * (b + 1)) + 2 * T ≤ 3 * (T * (2 ^ b * (b + 1))) := by
    have : T * 1 ≤ T * (2 ^ b * (b + 1)) := Nat.mul_le_mul_left T (Nat.one_le_iff_ne_zero.mpr (by positivity))
    omega
  calc (T * (2 ^ b * (b + 1)) + 2 * T) * (M + Wl + T + T * 2 ^ b * b + 2 ^ b + Nat.size b + 1)
      ≤ (3 * (T * (2 ^ b * (b + 1)))) * (3 * (2 * m + 3)) := Nat.mul_le_mul hX hB
    _ = 9 * (T * (2 ^ b * ((b + 1) * (2 * m + 3)))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 9 hF

set_option maxHeartbeats 1000000 in
/-- **The time of the `S = 0` branch, from above.** -/
theorem time_degS0_le {T : ℕ} (hT : 0 < T) (b M Wl : ℕ) (W : List Bool) (l : ℕ)
    (hW : W.length = M) :
    exactTime degS0 (ofList (I0 0 b T M Wl W l)) ≤ 2000 * (Rm 0 b T * Bm 0 b T M Wl) := by
  have h0 := maxLen_I0_le 0 b T M Wl W l hW
  set B := Bm 0 b T M Wl with hB
  have hb2 : b < 2 ^ b := Nat.lt_two_pow_self
  have hBe := Bm_zero b T M Wl
  have hbL : 2 ^ b ≤ B := by omega
  have hTL : T ≤ B := by omega
  have hTab : T * (2 ^ b * b) ≤ B := by rw [← Nat.mul_assoc]; omega
  rw [(degS0_split b T M Wl W l).1]
  refine le_trans (Nat.add_le_add (TB_preU (b := b) _ rfl rfl rfl rfl rfl rfl h0 hbL).time
    (Nat.add_le_add (TB_preT _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)
      (by usimp <;> rfl) ?_ hTL).time
    (Nat.add_le_add (TB_preTab _ (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl)
      (by usimp <;> rfl) (by usimp <;> rfl) (by usimp <;> rfl) ?_ hTab).time
    (Nat.add_le_add (TB.prim (M := B) _ ?_).time (Nat.add_le_add (TB.prim (M := B) _ ?_).time
    (Nat.add_le_add (TB.prim (M := B) _ ?_).time (Nat.add_le_add (TB.prim (M := B) _ ?_).time
    (Nat.add_le_add (TB_loop3 (L := B) _ (by usimp <;> rfl) (by usimp <;> rfl) ?_).time
    (Nat.add_le_add (TB.prim (M := B) _ ?_).time (TB.prim (M := B) _ ?_).time))))))))) ?_
  all_goals try ((try simp only [X7]); mlen)
  all_goals try simp only [List.length_replicate, List.length_append, List.length_nil,
    List.length_cons]
  all_goals try omega
  simp only [X7, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
    Function.update_of_ne, List.length_replicate, List.length_append, List.length_cons,
    List.length_nil, List.length_singleton]
  have hQ := Rm_zero b T
  have hW1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  generalize 2 ^ b = P at *
  generalize Rm 0 b T = Q at *
  have hB1 : 1 ≤ B := by omega
  have hsb := Nat.size_le_self b
  have hsT := Nat.size_le_self T
  generalize Nat.size b = sb at *
  generalize Nat.size T = sT at *
  subst hQ
  have c1 : T * (P * (b + 1)) ≤ T * (P * (b + 1)) + 2 * T := Nat.le_add_right _ _
  have e0 : T * 1 ≤ T * (P * (b + 1)) := Nat.mul_le_mul_left T (by nlinarith)
  have f0 : 1 * (P * (b + 1)) ≤ T * (P * (b + 1)) := Nat.mul_le_mul_right _ hT
  have m := fun X (h : X ≤ T * (P * (b + 1)) + 2 * T) => Nat.mul_le_mul_right B h
  have d1 : sb + b + 1 ≤ T * (P * (b + 1)) + 2 * T := by nlinarith
  have d2 : b * P ≤ T * (P * (b + 1)) + 2 * T := by nlinarith
  have d3 : sT + T + 1 ≤ T * (P * (b + 1)) + 2 * T := by nlinarith
  have d4 : T * P * (b + 1) ≤ T * (P * (b + 1)) + 2 * T := by nlinarith
  have d5 : T * P ≤ T * (P * (b + 1)) + 2 * T := by nlinarith
  have d6 : 1 ≤ T * (P * (b + 1)) + 2 * T := by omega
  have hQB : 1 * B ≤ (T * (P * (b + 1)) + 2 * T) * B := Nat.mul_le_mul_right B d6
  nlinarith [m _ d1, m _ d2, m _ d3, m _ d4, m _ d5, m _ d6, m _ c1]

/-- The three bounds of the `S = 0` branch on the canonical store. -/
theorem degS0_bounds {T : ℕ} (hT : 0 < T) (b M Wl : ℕ) :
    exactTime degS0 (ofList (I0 0 b T M Wl (List.replicate M false) 0)) ≤
        2000 * (Rm 0 b T * Bm 0 b T M Wl) ∧
      Rm 0 b T * Bm 0 b T M Wl ≤
        9 * exactTime degS0 (ofList (I0 0 b T M Wl (List.replicate M false) 0)) ∧
      maxLen (run degS0 (ofList (I0 0 b T M Wl (List.replicate M false) 0))) ≤
        1 * Bm 0 b T M Wl :=
  ⟨time_degS0_le hT b M Wl _ 0 (List.length_replicate ..),
    time_degS0_ge b T M Wl _ 0 (List.length_replicate ..),
    (maxLen_degS0 b T M Wl _ 0 (List.length_replicate ..)).trans (Nat.le_of_eq (Nat.one_mul _).symm)⟩

end TableTM

end AdvancedCryptography.ExpLUT.Arch
