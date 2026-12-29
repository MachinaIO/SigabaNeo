import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Oracle.Sides

/-!
# The replaced oracle nodes: the answers of the channels

The answer of each channel after the query word was read, ending with the cleared scratch
buffers: channels `0` and `2` (`ch_zero`), the public key (`ch_pk`), the random oracle (`ch_ro`)
and the challenge (`ch_ch`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace SigabaNeo.Lattices.PKE.Regev.Red.OracleProof

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Ports SigabaNeo.Circuit.OracleXf

open SigabaNeo.Circuit Cslib
open Regev.Math (Public rows dim width matrixBits unif)

variable (C : Consts)

section Start

variable (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ) (st : SimState)
  (w : List Bool)

theorem f0_q : qk C (fE C p ρ il st) w "r.q" = fit C.L (bitsToNats w) := by simp [qk]
theorem f0_k : qk C (fE C p ρ il st) w "r.k" = [w.length % 2 ^ C.W] := by simp [qk]
theorem f0_other (n : String) (h1 : n ≠ "r.q") (h2 : n ≠ "r.k") :
    qk C (fE C p ρ il st) w n = fE C p ρ il st n := by
  simp [qk, Function.update_apply, h1, h2]

theorem f0_scratch : ScratchLen C (qk C (fE C p ρ il st) w) := by
  intro b hb
  simp only [scratch, cbuf, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    simp [qk, fE, ownVal, ownL, ownBuffers, scratch, cbuf, Size.eval, Function.update_apply]

theorem f0_Z : qk C (fE C p ρ il st) w "r.Z" = List.replicate C.Z 0 := by
  simp [qk, fE, ownVal, ownL, ownBuffers, scratch, cbuf, Size.eval, Function.update_apply]

theorem f0_agree : Agree C p ρ il (qk C (fE C p ρ il st) w) st := by
  intro b _ hs
  have h1 : b ≠ "r.q" := by rintro rfl; exact hs (by simp [scrNames, scratch, cbuf])
  have h2 : b ≠ "r.k" := by rintro rfl; exact hs (by simp [scrNames, scratch, cbuf])
  exact f0_other C p ρ il st w b h1 h2

end Start

theorem agree_of_eq (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ)
    {F G : String → List ℕ} {st : SimState} (h : Agree C p ρ il F st)
    (hG : ∀ n, n ∉ scrNames C → G n = F n) : Agree C p ρ il G st :=
  fun b hb hs => by rw [hG b hs, h b hb hs]

theorem run_wa_fin (A : Implementation) (kA : ℕ) (a : Algorithm) (env : String → ℕ)
    (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ)
    (F : String → List ℕ) (st : SimState) (s : Store) (outs : List (Ref × Size))
    (y k : String) (len kv : ℕ) (ans : List Bool)
    (hyo : y ∈ ownNames C) (hko : k ∈ ownNames C)
    (hylen : len ≤ (F y).length) (hyb : ∀ x ∈ F y, x < 2) (hkv : F k = [kv]) (hkv2 : kv < 2 ^ C.W)
    (hans : (natsToBits (fit len ((F y).take len))).take kv = ans) (hlen : ans.length < 2 ^ C.W)
    (hS : ScratchLen C F) (hZ : F "r.Z" = List.replicate C.Z 0) (hag : Agree C p ρ il F st) :
    (Node.run (rcircuit C A kA a) kA HB (writeAnswer C (preOuts A outs) (fr y) len (fr k)) env
        (Eg C F ++ s.prefixed ap) >>= fun s1 => Node.run (rcircuit C A kA a) kA HB (clear C) env s1) =
      WR A kA env outs s ans >>= fun s' => pure (E C p ρ il st ++ s'.prefixed ap) := by
  have hl : (F "r.l").length = 1 := hS ⟨"r.l", .const 1, .const C.W⟩ (by simp [scratch, cbuf])
  rw [run_writeAnswer C A kA a F s env outs y k len kv ans hyo hko hylen hyb hkv hkv2 hans hlen hl,
    run_fin C A kA a env p ρ il F st s outs ans hS hZ hag]

theorem ch_zero (A : Implementation) (kA : ℕ) (a : Algorithm) (env : String → ℕ)
    (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ)
    (st : SimState) (s : Store) (outs : List (Ref × Size)) (w : List Bool) (i : ℕ)
    (hi : i = 0 ∨ i = 2) (hw : WideEnough C) :
    (Node.run (rcircuit C A kA a) kA HB (answer C (jv A) i (preOuts A outs)) env
        (Eg C (qk C (fE C p ρ il st) w) ++ s.prefixed ap) >>= fun s1 =>
          Node.run (rcircuit C A kA a) kA HB (clear C) env s1) =
      WR A kA env outs s [] >>= fun s' => pure (E C p ρ il st ++ s'.prefixed ap) := by
  have hW0 : 0 < 2 ^ C.W := Nat.two_pow_pos _
  have key := run_wa_fin C A kA a env p ρ il (qk C (fE C p ρ il st) w) st s outs "r.a" "r.zero" 0 0
    [] (by simp [ownNames, ownBuffers, scratch, cbuf]) (by simp [ownNames, ownBuffers, scratch, cbuf])
    (Nat.zero_le _)
    (by intro x hx; simp [qk, fE, ownVal, ownL, ownBuffers, scratch, cbuf, Size.eval,
          Function.update_apply] at hx; omega)
    (by simp [qk, fE, ownVal, ownL, ownBuffers, scratch, cbuf, Size.eval, Function.update_apply])
    hW0 (by simp) (by simpa using hW0) (f0_scratch C p ρ il st w) (f0_Z C p ρ il st w)
    (f0_agree C p ρ il st w)
  rcases hi with rfl | rfl <;> exact key

theorem ch_pk (A : Implementation) (kA : ℕ) (a : Algorithm) (env : String → ℕ)
    (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ)
    (st : SimState) (s : Store) (outs : List (Ref × Size)) (w : List Bool)
    (hρ : ρ.length = C.κ) (hw : WideEnough C) :
    (Node.run (rcircuit C A kA a) kA HB (answer C (jv A) 3 (preOuts A outs)) env
        (Eg C (qk C (fE C p ρ il st) w) ++ s.prefixed ap) >>= fun s1 =>
          Node.run (rcircuit C A kA a) kA HB (clear C) env s1) =
      WR A kA env outs s (pkWord ρ p.2) >>= fun s' => pure (E C p ρ il st ++ s'.prefixed ap) := by
  unfold WideEnough at hw
  have hpkl : (pkWord ρ p.2).length = C.PK := by
    simp [pkWord, hρ, Consts.PK, Consts.m, Consts.K]
  have hPK : C.PK < 2 ^ C.W := by simp only [Consts.Lans] at hw; omega
  have hpk : qk C (fE C p ρ il st) w "r.pk" = bitsToNats (pkWord ρ p.2) := by
    simp [qk, fE, ownVal, Function.update_apply]
  exact run_wa_fin C A kA a env p ρ il (qk C (fE C p ρ il st) w) st s outs "r.pk" "r.PKn" C.PK C.PK
    (pkWord ρ p.2) (by simp [ownNames, ownBuffers, scratch, cbuf])
    (by simp [ownNames, ownBuffers, scratch, cbuf])
    (by rw [hpk]; simp [hpkl])
    (by rw [hpk]; intro x hx; exact lt_of_mem_bitsToNats hx)
    (by simp [qk, fE, ownVal, Function.update_apply])
    hPK (by
      have e : (bitsToNats (pkWord ρ p.2)).take C.PK = bitsToNats (pkWord ρ p.2) :=
        List.take_of_length_le (by simp [hpkl])
      rw [hpk, e, fit_bitsToNats hpkl, natsToBits_bitsToNats,
        List.take_of_length_le (by rw [hpkl])])
    (by rw [hpkl]; exact hPK) (f0_scratch C p ρ il st w) (f0_Z C p ρ il st w)
    (f0_agree C p ρ il st w)

theorem coins_bind {β : Type} (n : ℕ) (f : List Bool → NB β) :
    (HB.coins n >>= f) = (OptionT.lift (unif (Fin n → Bool)) : NB _) >>= fun v => f (List.ofFn v) := by
  apply OptionT.ext
  simp only [HB, eval_coins, runB_bind, OptionT.run_lift]
  show ((PMF.map List.ofFn (unif (Fin n → Bool))).bind fun x => PMF.pure (some x)).bind _ =
    ((unif (Fin n → Bool)).bind fun x => PMF.pure (some x)).bind _
  rw [PMF.bind_map, PMF.bind_bind, PMF.bind_bind]
  simp [PMF.pure_bind, Function.comp_def]

theorem fE_table (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ)
    {st st' : SimState} (hu : st'.used = st.used) (b : String) (h1 : b ≠ "r.keys")
    (h2 : b ≠ "r.lens") (h3 : b ≠ "r.vals") (h4 : b ≠ "r.cnt") :
    fE C p ρ il st' b = fE C p ρ il st b := by
  simp [fE, ownVal, hu, h1, h2, h3, h4]

theorem fE_used (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ)
    {st st' : SimState} (ht : st'.table = st.table) (b : String) (h1 : b ≠ "r.used") :
    fE C p ρ il st' b = fE C p ρ il st b := by
  simp [fE, ownVal, ht, h1]

theorem length_lookup {t : List (List Bool × List Bool)} {q y : List Bool}
    (hg : ∀ e ∈ t, e.1.length ≤ C.L ∧ e.2.length = C.V) (h : List.lookup q t = some y) :
    y.length = C.V := (hg _ (lookup_mem h)).2

theorem length_ansV {t : List (List Bool × List Bool)} {q c : List Bool}
    (hg : ∀ e ∈ t, e.1.length ≤ C.L ∧ e.2.length = C.V) (hc : c.length = C.V) :
    (ansV t q c).length = C.V := by
  unfold ansV; split
  · exact length_lookup C hg (by assumption)
  · exact hc

theorem ch_ro (A : Implementation) (kA : ℕ) (a : Algorithm) (env : String → ℕ)
    (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ)
    (st : SimState) (s : Store) (outs : List (Ref × Size)) (w : List Bool)
    (hwL : w.length ≤ C.L) (htQ : st.table.length < C.Q) (hG : Good C st) (hw : WideEnough C) :
    (Node.run (rcircuit C A kA a) kA HB (answer C (jv A) 1 (preOuts A outs)) env
        (Eg C (qk C (fE C p ρ il st) w) ++ s.prefixed ap) >>= fun s1 =>
          Node.run (rcircuit C A kA a) kA HB (clear C) env s1) =
      (OptionT.lift (unif (Fin C.V → Bool)) : NB _) >>= fun v =>
        WR A kA env outs s (ansV st.table w (List.ofFn v)) >>= fun s' =>
          pure (E C p ρ il { st with table := tab2 st.table w (List.ofFn v) } ++ s'.prefixed ap) := by
  obtain ⟨hL, hQ, hLans, hVA, -⟩ := wide_facts C hw
  set F0 := qk C (fE C p ρ il st) w with hF0
  have v0 : ∀ n, n ≠ "r.q" → n ≠ "r.k" → F0 n = fE C p ρ il st n := f0_other C p ρ il st w
  have hP : LkPre C F0 st.table w := by
    refine ⟨f0_q C p ρ il st w, by simp only [hF0, f0_k, Nat.mod_eq_of_lt (show w.length < 2 ^ C.W by omega)], ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hF0, qk, fE, ownVal, ownL, ownBuffers, scratch, cbuf, Size.eval, Function.update_apply]
  have hLG : LkGlob C st.table w := ⟨hwL, htQ, hG, hw⟩
  obtain ⟨FL, hrun, hFL⟩ := run_lookup C A kA a s env (jv A) hP hLG
  simp only [answer, Node.run_seq, Node.runAll_cons, Node.runAll_nil, bind_pure]
  rw [hrun, coins_bind]
  simp only [bind_assoc, pure_bind]
  refine congrArg (fun k => (OptionT.lift (unif (Fin C.V → Bool)) : NB _) >>= k) (funext fun v => ?_)
  have hc : (List.ofFn v).length = C.V := List.length_ofFn
  obtain ⟨hr, hk, hl, hv, hcnt, ha, hlen⟩ := hFL _ hc
  have hal := length_ansV C (q := w) hG hc (t := st.table)
  have hVW : C.V < 2 ^ C.W := by omega
  refine run_wa_fin C A kA a env p ρ il (FL (List.ofFn v))
    { st with table := tab2 st.table w (List.ofFn v) } s outs "r.a" "r.Vn" C.V C.V
    (ansV st.table w (List.ofFn v)) (by simp [ownNames, ownBuffers, scratch, cbuf])
    (by simp [ownNames, ownBuffers, scratch, cbuf]) (by rw [ha]; simp [hal])
    (by rw [ha]; intro x hx; simp only [List.mem_append] at hx
        rcases hx with hx | hx
        · exact lt_of_mem_bitsToNats hx
        · rw [List.eq_of_mem_replicate hx]; omega)
    (by rw [hr _ (by decide), v0 _ (by decide) (by decide)]; simp [fE, ownVal]) hVW
    (by rw [ha, List.take_left' (by simp [hal]), fit_bitsToNats hal, natsToBits_bitsToNats,
          List.take_of_length_le (by omega)])
    (by omega) ?_ (by rw [hr _ (by decide), v0 _ (by decide) (by decide)]
                      simp [fE, ownVal, ownL, ownBuffers, scratch, cbuf, Size.eval]) ?_
  · intro b hb
    by_cases hbl : b.name ∈ lkNames
    · have hne : b.name ≠ "r.keys" ∧ b.name ≠ "r.lens" ∧ b.name ≠ "r.vals" ∧ b.name ≠ "r.cnt" := by
        simp only [scratch, cbuf, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl <;> simp
      rw [hlen _ hbl hne.1 hne.2.1 hne.2.2.1 hne.2.2.2]
      exact f0_scratch C p ρ il st w b hb
    · rw [hr _ hbl]; exact f0_scratch C p ρ il st w b hb
  · intro b hb hs
    by_cases hbl : b ∈ lkNames
    · simp only [lkNames, List.mem_cons, List.not_mem_nil, or_false] at hbl
      rcases hbl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (exfalso; apply hs; simp [scrNames, scratch, cbuf]; done)
        | simp [hk, hl, hv, hcnt, fE, ownVal]
    · rw [hr _ hbl]
      have hag := f0_agree C p ρ il st w b hb hs
      rw [hF0, hag]
      simp only [lkNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hbl
      exact (fE_table C p ρ il (st := st) (st' := { st with table := tab2 st.table w (List.ofFn v) })
        rfl b hbl.2.2.2.2.2.2.2.2.2.1 hbl.2.2.2.2.2.2.2.2.2.2.1
        hbl.2.2.2.2.2.2.2.2.2.2.2.1 hbl.2.2.2.2.2.2.2.2.2.2.2.2).symm

/-- The answer of the challenge. -/
def chAns (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (w : List Bool) (u : Bool)
    (cc : Regev.Math.Coins (rows C.κ)) : List Bool :=
  match decodeLR w, u with
  | some (x, y), false => ctWord (Regev.Math.encrypt p (if C.bit then y else x) cc)
  | _, _ => []

/-- Whether the challenge was answered after the query `w`. -/
def chUsed (w : List Bool) (u : Bool) : Bool :=
  match decodeLR w, u with
  | some _, false => true
  | _, _ => u

theorem decOut_used (d : Option (Bool × Bool)) (u b : Bool) :
    (decOut d u b).2.2 = (match d, u with | some _, false => true | _, _ => u).toNat := by
  rcases d with _ | ⟨x, y⟩ <;> cases u <;> rfl

theorem ch_ch (A : Implementation) (kA : ℕ) (a : Algorithm) (env : String → ℕ)
    (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ)
    (st : SimState) (s : Store) (outs : List (Ref × Size)) (w : List Bool)
    (hwL : w.length ≤ C.L) (hw : WideEnough C) :
    (Node.run (rcircuit C A kA a) kA HB (answer C (jv A) 4 (preOuts A outs)) env
        (Eg C (qk C (fE C p ρ il st) w) ++ s.prefixed ap) >>= fun s1 =>
          Node.run (rcircuit C A kA a) kA HB (clear C) env s1) =
      (OptionT.lift (unif (Fin (rows C.κ) → Bool)) : NB _) >>= fun cc =>
        WR A kA env outs s (chAns C p w st.used cc) >>= fun s' =>
          pure (E C p ρ il { st with used := chUsed w st.used } ++ s'.prefixed ap) := by
  have hwide := hw
  unfold WideEnough at hw
  have hLans : C.CT ≤ C.Lans := by simp [Consts.Lans]
  have hCTW : C.CT < 2 ^ C.W := by omega
  set F0 := qk C (fE C p ρ il st) w with hF0
  have v0 : ∀ n, n ≠ "r.q" → n ≠ "r.k" → F0 n = fE C p ρ il st n := f0_other C p ρ il st w
  obtain ⟨FC, hrun, hFC⟩ := run_challenge C A kA a F0 s env p w st.used (f0_q C p ρ il st w)
    (by simp only [hF0, f0_k, Nat.mod_eq_of_lt (show w.length < 2 ^ C.W by omega)]) hwL
    (by simp [hF0, qk, fE, ownVal, Function.update_apply])
    (by simp [hF0, qk, fE, ownVal, Function.update_apply])
    (by simp [hF0, qk, fE, ownVal, Function.update_apply]; rfl)
    (by simp [hF0, qk, fE, ownVal, Function.update_apply]; rfl)
    (by simp [hF0, qk, fE, ownVal, Function.update_apply])
    (by simp [hF0, qk, fE, ownVal, ownL, ownBuffers, scratch, cbuf, Size.eval, Function.update_apply])
    (by simp [hF0, qk, fE, ownVal, ownL, ownBuffers, scratch, cbuf, Size.eval, Function.update_apply])
    (by simp [hF0, qk, fE, ownVal, ownL, ownBuffers, scratch, cbuf, Size.eval, Function.update_apply])
    (by simp [hF0, qk, fE, ownVal, ownL, ownBuffers, scratch, cbuf, Size.eval, Function.update_apply])
    (by simp [hF0, qk, fE, ownVal, ownL, ownBuffers, scratch, cbuf, Size.eval, Function.update_apply])
    (by simp [hF0, qk, fE, ownVal, ownL, ownBuffers, scratch, cbuf, Size.eval, Function.update_apply])
    (by simp [hF0, qk, fE, ownVal, ownL, ownBuffers, scratch, cbuf, Size.eval, Function.update_apply])
    (by intro x hx
        simp [hF0, qk, fE, ownVal, ownL, ownBuffers, scratch, cbuf, Size.eval,
          Function.update_apply] at hx
        omega)
    (by simp [hF0, qk, fE, ownVal, ownL, ownBuffers, scratch, cbuf, Size.eval, Function.update_apply])
    hwide
  simp only [answer, Node.run_seq, Node.runAll_cons, Node.runAll_nil, bind_pure]
  rw [hrun, coins_bind]
  simp only [bind_assoc, pure_bind]
  refine congrArg (fun k => (OptionT.lift (unif (Fin C.m → Bool)) : NB _) >>= k)
    (funext fun cc => ?_)
  obtain ⟨hr, hused, hal, hlen, hab, hct⟩ := hFC (List.ofFn cc)
  have hla : (FC (List.ofFn cc) "r.a").length = C.Lans := by
    rw [hlen "r.a" (by simp [chNames]) (by decide)]
    simp [hF0, qk, fE, ownVal, ownL, ownBuffers, scratch, cbuf, Size.eval, Function.update_apply]
  have hctl : ∀ μ, (ctWord (Regev.Math.encrypt p μ cc)).length = C.CT := by
    intro μ; simp [ctWord, zword, Consts.CT, Consts.n, Consts.K]
  have hansl : (chAns C p w st.used cc).length ≤ C.CT := by
    unfold chAns; split
    · rw [hctl]
    · simp
  refine run_wa_fin C A kA a env p ρ il (FC (List.ofFn cc)) { st with used := chUsed w st.used } s
    outs "r.a" "r.al" C.CT _ (chAns C p w st.used cc) (by simp [ownNames, ownBuffers, scratch, cbuf])
    (by simp [ownNames, ownBuffers, scratch, cbuf]) (by rw [hla]; exact hLans) hab hal
    (by split <;> omega) ?_ (by omega) ?_ (by
      rw [hr _ (by simp [chNames]), v0 _ (by decide) (by decide)]
      simp [fE, ownVal, ownL, ownBuffers, scratch, cbuf, Size.eval]) ?_
  · unfold chAns
    rcases hd : decodeLR w with _ | ⟨x, y⟩ <;> cases hu : st.used
    · simp [decOut]
    · simp [decOut]
    · have e := hct cc x y rfl hd hu
      simp only [decOut, if_false, one_ne_zero]
      rw [e]
      have key : ∀ X : List Bool, X.length = C.CT →
          (natsToBits (fit C.CT (bitsToNats X))).take C.CT = X := by
        intro X hX
        rw [fit_bitsToNats hX, natsToBits_bitsToNats, List.take_of_length_le (by rw [hX])]
      exact key _ (hctl _)
    · simp [decOut]
  · intro b hb
    by_cases hbl : b.name ∈ chNames
    · have hne : b.name ≠ "r.used" := by
        simp only [scratch, cbuf, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl <;> simp
      rw [hlen _ hbl hne]
      exact f0_scratch C p ρ il st w b hb
    · rw [hr _ hbl]; exact f0_scratch C p ρ il st w b hb
  · intro b hb hs
    by_cases hbu : b = "r.used"
    · subst hbu
      rw [hused, decOut_used]
      simp [fE, ownVal, chUsed]
    · have hbl : b ∉ chNames := by
        intro hm
        simp only [chNames, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact hbu rfl
          | (apply hs; simp [scrNames, scratch, cbuf]; done)
      rw [hr _ hbl, hF0, f0_agree C p ρ il st w b hb hs]
      exact (fE_used C p ρ il (st := st) (st' := { st with used := chUsed w st.used }) rfl b hbu).symm

end SigabaNeo.Lattices.PKE.Regev.Red.OracleProof
