import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Oracle.Lookup
import SigabaNeoStd.Lattices.PKE.Regev.GameWords

/-!
# The replaced oracle nodes: the challenge

`run_challenge`: the node `Red.challenge` decodes a left-or-right query, draws the coins of the
encryption and leaves the ciphertext word in `r.a` and its length in `r.al`.
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace SigabaNeo.Lattices.PKE.Regev.Red.OracleProof

open SigabaNeo.Circuit.PowerOfTwo

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Ports SigabaNeo.Circuit.OracleXf

open SigabaNeo.Circuit

variable (C : Consts)

/-- The outputs `(ok, μ, used')` of `DecodeLR`. -/
def decOut (d : Option (Bool × Bool)) (u b : Bool) : ℕ × ℕ × ℕ :=
  match d, u with
  | some (x, y), false => (1, (if b then y else x).toNat, 1)
  | _, _ => (0, 0, u.toNat)

theorem stepDec (A : Implementation) (kA : ℕ) (a : Algorithm) (F : String → List ℕ) (s : Store)
    (env : String → ℕ) (kk : ℕ) (u b : Bool) (d : Option (Bool × Bool))
    (hq : (F "r.q").length = C.L) (hqb : ∀ x ∈ F "r.q", x ≤ 1) (hk : F "r.k" = [kk])
    (hkk : kk < 2 ^ C.W) (hu : F "r.used" = [u.toNat]) (hb : F "r.bit" = [b.toNat])
    (hd : decodeLR (queryWord C.L (F "r.q") kk) = d)
    (hok : (F "r.ok").length = 1) (hmu : (F "r.mu").length = 1) :
    Node.run (rcircuit C A kA a) kA HB (.call oDec [cs C.L, cs C.W]
      [fr "r.q", fr "r.k", fr "r.used", fr "r.bit"] [fr "r.ok", fr "r.mu", fr "r.used"]) env
      (Eg C F ++ s.prefixed ap) = pure (Eg C (Function.update (Function.update
        (Function.update F "r.ok" [(decOut d u b).1]) "r.mu" [(decOut d u b).2.1]) "r.used"
          [(decOut d u b).2.2]) ++ s.prefixed ap) := by
  have hqb' := eq_true hqb
  have hqt : (F "r.q").take C.L = F "r.q" := List.take_of_length_le (by omega)
  have t1 : (F "r.ok").tail = [] := by
    match h : F "r.ok", hok with | [_], _ => rfl
  have t2 : (F "r.mu").tail = [] := by
    match h : F "r.mu", hmu with | [_], _ => rfl
  rcases d with _ | ⟨x, y⟩ <;> cases u <;> cases b <;>
    simp (maxDischargeDepth := 6) [Node.run, oDec, DecodeLR, forall_fit_lt, decOut, hqt,
      pt, Component.env, Component.randAt, fr, frj, Size.eval, cs, readRef_Eg, ownNames, ownBuffers, scratch, cbuf,
      Index.eval, elem, port, par, List.getD, HB_coins_zero, writeRef_rg, ownW, bindVar, Function.update_apply,
        Bool.toNat_le, Nat.mod_eq_of_lt, List.lookup, guardM, forall_take, forall_drop, ite_fit, forall_mem_ite, forall_fit_le, *]

/-- The entries of `Aᵀ r` modulo `2^K`. -/
def tmv (m n K : ℕ) (r A : List ℕ) : List ℕ :=
  (List.range n).map fun j => (sumRange m fun i => r[i]?.getD 0 * A[i * n + j]?.getD 0) % 2 ^ K

/-- `⟨b, r⟩ + μ ⌊2^K / 2⌋` modulo `2^K`. -/
def mdot (m K : ℕ) (r b : List ℕ) (mu : ℕ) : ℕ :=
  ((sumRange m fun i => r[i]?.getD 0 * b[i]?.getD 0) + mu * (2 ^ K / 2)) % 2 ^ K

theorem stepEnc (A : Implementation) (kA : ℕ) (a : Algorithm) (F : String → List ℕ) (s : Store)
    (env : String → ℕ) (mu : ℕ)
    (hA : (F "r.A").length = C.m * C.n) (hAb : ∀ x ∈ F "r.A", x < 2 ^ C.K)
    (hb : (F "r.b").length = C.m) (hbb : ∀ x ∈ F "r.b", x < 2 ^ C.K)
    (hmu : F "r.mu" = [mu]) (hmu1 : mu ≤ 1)
    (hr : (F "r.r").length = C.m) (hU : (F "r.U").length = C.n) (hv : (F "r.v").length = 1)
    (ha : (F "r.a").length = C.Lans) :
    Node.run (rcircuit C A kA a) kA HB (.seq [
      .call oUnif [cs C.m, cs 1] [] [fr "r.r"],
      .call oTMV [cs C.m, cs C.n, cs C.K] [fr "r.A", fr "r.r"] [fr "r.U"],
      .call oMD [cs C.m, cs C.K] [fr "r.b", fr "r.r", fr "r.mu"] [fr "r.v"],
      .call oUnpack [cs C.n, cs C.K] [fr "r.U"] [fr "r.a"],
      .call oUnpack [cs 1, cs C.K] [fr "r.v"] [frc "r.a" (C.n * C.K)]]) env
      (Eg C F ++ s.prefixed ap) = (HB.coins C.m >>= fun c => pure (Eg C (Function.update
        (Function.update (Function.update (Function.update F "r.r" (chunks C.m 1 c)) "r.U"
          (tmv C.m C.n C.K (chunks C.m 1 c) (F "r.A"))) "r.v"
            [mdot C.m C.K (chunks C.m 1 c) (F "r.b") mu]) "r.a"
        (fit (C.n * C.K) (bitsToNats (unchunk C.K (tmv C.m C.n C.K (chunks C.m 1 c) (F "r.A")))) ++
          fit C.K (bitsToNats (unchunk C.K [mdot C.m C.K (chunks C.m 1 c) (F "r.b") mu])) ++
          (F "r.a").drop (C.n * C.K + C.K))) ++ s.prefixed ap)) := by
  have hAb' := eq_true hAb
  have hbb' := eq_true hbb
  have hCT : C.n * C.K + C.K ≤ C.Lans := by simp [Consts.Lans, Consts.CT]
  have hW0 : 0 < 2 ^ C.K := Nat.two_pow_pos _
  have hnK : C.n * C.K ≤ C.Lans := by omega
  have hv' : (F "r.v").tail = [] := tail_of_length_one hv
  have hAt : (F "r.A").take (C.m * C.n) = F "r.A" := List.take_of_length_le (by omega)
  have hbt : (F "r.b").take C.m = F "r.b" := List.take_of_length_le (by omega)
  have hrd : (F "r.r").drop C.m = [] := List.drop_eq_nil_of_le (by omega)
  have hUd : (F "r.U").drop C.n = [] := List.drop_eq_nil_of_le (by omega)
  simp (maxDischargeDepth := 6) [Node.run, oUnif, Uniform, oTMV, TMatVec, oMD, MaskDot, oUnpack,
      Unpack, forall_fit_lt, forall_lt_chunks, forall_le_one_chunks, forall_lt_two_chunks, Nat.mod_lt,
      pt, Component.env, Component.randAt, fr, frc, frj, Size.eval, cs, readRef_Eg, ownNames, ownBuffers, scratch, cbuf,
      Index.eval, elem, port, par, List.getD, HB_coins_zero, writeRef_rg, ownW, bindVar, Function.update_apply,
        Bool.toNat_le, Nat.mod_eq_of_lt, List.lookup, guardM, forall_take, forall_drop, ite_fit, forall_mem_ite, forall_fit_le, *]
  have e1 : ∀ c, (chunks C.m 1 c).take C.m = chunks C.m 1 c :=
    fun c => List.take_of_length_le (by simp)
  have e2 : ∀ X : List ℕ, (fit (C.n * C.K) X ++ (F "r.a").drop (C.n * C.K)).drop (C.n * C.K + C.K) =
      (F "r.a").drop (C.n * C.K + C.K) := by
    intro X
    rw [List.drop_append, length_fit, show C.n * C.K + C.K - C.n * C.K = C.K by omega,
      List.drop_eq_nil_of_le (by simp), List.nil_append, List.drop_drop]
  simp only [e1, e2, tmv, mdot, List.take_of_length_le (by simp : (List.map _ (List.range C.n)).length ≤ C.n)]

theorem stepSel (A : Implementation) (kA : ℕ) (a : Algorithm) (F : String → List ℕ) (s : Store)
    (env : String → ℕ) (o : ℕ) (hok : F "r.ok" = [o]) (hct : F "r.CTn" = [C.CT])
    (hz : F "r.zero" = [0]) (hal : (F "r.al").length = 1) (hCTW : C.CT < 2 ^ C.W) :
    Node.run (rcircuit C A kA a) kA HB (.select (fr "r.al") (fr "r.ok") (fr "r.CTn") (fr "r.zero"))
      env (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F "r.al" [if o = 0 then 0 else C.CT]) ++ s.prefixed ap) := by
  have hal' : (F "r.al").tail = [] := tail_of_length_one hal
  have hW0 : 0 < 2 ^ C.W := Nat.two_pow_pos _
  by_cases ho : o = 0 <;>
  simp (maxDischargeDepth := 6) [Node.run, ho,
      pt, Component.env, Component.randAt, fr, frc, frj, Size.eval, cs, readRef_Eg, ownNames, ownBuffers, scratch, cbuf,
      Index.eval, elem, port, par, List.getD, HB_coins_zero, writeRef_rg, ownW, bindVar, Function.update_apply,
        Bool.toNat_le, Nat.mod_eq_of_lt, List.lookup, guardM, forall_take, forall_drop, ite_fit, forall_mem_ite, forall_fit_le, *]

theorem flatMap_flatten'' {α β : Type} (g : α → List β) (L : List (List α)) :
    L.flatten.flatMap g = (L.map (·.flatMap g)).flatten := by
  induction L with
  | nil => rfl
  | cons l L ih => simp [List.flatMap_append, ih]

theorem unchunk_matEntries' {m n K : ℕ} (M : Regev.Math.Mat m n K) :
    unchunk K (matEntries M) = matWord M := by
  simp only [unchunk, matEntries, matWord, flatMap_flatten'', List.map_ofFn, Function.comp_def]
  congr 1
  apply congrArg List.ofFn
  funext i
  rw [show (List.ofFn fun x => ZMod.val (M i x)) = (List.ofFn (M i)).map ZMod.val from
    List.map_ofFn.symm]
  simp only [vecWord, List.flatMap_map]
  rfl

theorem length_matEntries' {m n K : ℕ} (M : Regev.Math.Mat m n K) :
    (matEntries M).length = m * n := by
  simp [matEntries, List.length_flatten, List.sum_ofFn, Nat.mul_comm]

theorem lt_of_mem_matEntries' {m n K : ℕ} (M : Regev.Math.Mat m n K) :
    ∀ x ∈ matEntries M, x < 2 ^ K := by
  intro x hx
  simp only [matEntries, List.mem_flatten, List.mem_ofFn] at hx
  obtain ⟨l, ⟨i, rfl⟩, hx⟩ := hx
  simp only [List.mem_map, List.mem_ofFn] at hx
  obtain ⟨y, ⟨j, rfl⟩, rfl⟩ := hx
  exact ZMod.val_lt _

theorem chunks_matWord {m n K : ℕ} (M : Regev.Math.Mat m n K) :
    chunks (m * n) K (matWord M) = matEntries M := by
  rw [← unchunk_matEntries']
  exact chunks_unchunk _ _ _ (length_matEntries' M) (lt_of_mem_matEntries' M)

theorem ct_eq {m n K : ℕ} (p : Regev.Math.Public m n K) (μ : Bool) (c : Regev.Math.Coins m) :
    fit (n * K) (bitsToNats (unchunk K (tmv m n K (chunks m 1 (List.ofFn c)) (matEntries p.1)))) ++
      fit K (bitsToNats (unchunk K [mdot m K (chunks m 1 (List.ofFn c))
        ((List.ofFn p.2).map ZMod.val) μ.toNat])) =
      bitsToNats (ctWord (Regev.Math.encrypt p μ c)) := by
  have h1 := tmatVec_entries (K := K) (d := n) (matWord p.1) c
  have h2 := maskDot_entry (K := K) c p.2 μ
  rw [chunks_matWord, matOf_matWord] at h1
  simp only [List.getD_eq_getElem?_getD] at h1 h2
  have hu : ∀ (K v : ℕ), unchunk K [v] = Component.bitsBE K v := fun K v => by simp [unchunk]
  simp only [tmv, mdot, h1, h2, ← vecWord_eq_unchunk, hu, ctWord, zword,
    Regev.Math.encrypt, Regev.Math.shift, Regev.Math.mask, fit_bitsToNats (length_vecWord _),
    fit_bitsToNats (length_bitsBE _ _), bitsToNats_append]

theorem decOut_mu_le (d : Option (Bool × Bool)) (u b : Bool) : (decOut d u b).2.1 ≤ 1 := by
  rcases d with _ | ⟨x, y⟩ <;> cases u <;> cases b <;> simp [decOut, Bool.toNat_le]

/-- The names the challenge writes. -/
def chNames : List String := ["r.ok", "r.mu", "r.used", "r.r", "r.U", "r.v", "r.a", "r.al"]

theorem challenge_eq : challenge C = .seq ([.call oDec [cs C.L, cs C.W]
      [fr "r.q", fr "r.k", fr "r.used", fr "r.bit"] [fr "r.ok", fr "r.mu", fr "r.used"]] ++
    ([.call oUnif [cs C.m, cs 1] [] [fr "r.r"],
      .call oTMV [cs C.m, cs C.n, cs C.K] [fr "r.A", fr "r.r"] [fr "r.U"],
      .call oMD [cs C.m, cs C.K] [fr "r.b", fr "r.r", fr "r.mu"] [fr "r.v"],
      .call oUnpack [cs C.n, cs C.K] [fr "r.U"] [fr "r.a"],
      .call oUnpack [cs 1, cs C.K] [fr "r.v"] [frc "r.a" (C.n * C.K)]] ++
    [.select (fr "r.al") (fr "r.ok") (fr "r.CTn") (fr "r.zero")])) := rfl

theorem run_challenge (A : Implementation) (kA : ℕ) (a : Algorithm) (F : String → List ℕ)
    (s : Store) (env : String → ℕ) (p : Regev.Math.Public C.m C.n C.K)
    (w : List Bool) (u : Bool)
    (hq : F "r.q" = fit C.L (bitsToNats w)) (hk : F "r.k" = [w.length]) (hwL : w.length ≤ C.L)
    (hu : F "r.used" = [u.toNat]) (hbit : F "r.bit" = [C.bit.toNat])
    (hA : F "r.A" = matEntries p.1) (hb : F "r.b" = (List.ofFn p.2).map ZMod.val)
    (hCTn : F "r.CTn" = [C.CT]) (hzero : F "r.zero" = [0])
    (hok : (F "r.ok").length = 1) (hmu : (F "r.mu").length = 1) (hr : (F "r.r").length = C.m)
    (hU : (F "r.U").length = C.n) (hv : (F "r.v").length = 1) (ha : (F "r.a").length = C.Lans)
    (hab : ∀ x ∈ F "r.a", x < 2) (hal : (F "r.al").length = 1) (hw : WideEnough C) :
    ∃ FC : List Bool → String → List ℕ,
      Node.run (rcircuit C A kA a) kA HB (challenge C) env (Eg C F ++ s.prefixed ap) =
        (HB.coins C.m >>= fun c => pure (Eg C (FC c) ++ s.prefixed ap)) ∧
      ∀ c, (∀ n, n ∉ chNames → FC c n = F n) ∧
        FC c "r.used" = [(decOut (decodeLR w) u C.bit).2.2] ∧
        FC c "r.al" = [if (decOut (decodeLR w) u C.bit).1 = 0 then 0 else C.CT] ∧
        (∀ n ∈ chNames, n ≠ "r.used" → (FC c n).length = (F n).length) ∧
        (∀ x ∈ FC c "r.a", x < 2) ∧
        (∀ (cc : Regev.Math.Coins C.m) (x y : Bool), c = List.ofFn cc → decodeLR w = some (x, y) →
          u = false → (FC c "r.a").take C.CT =
            bitsToNats (ctWord (Regev.Math.encrypt p (if C.bit then y else x) cc))) := by
  have hwide := hw
  unfold WideEnough at hw
  have hLans : C.CT ≤ C.Lans := by simp [Consts.Lans]
  have hCTW : C.CT < 2 ^ C.W := by omega
  have hwW : w.length < 2 ^ C.W := by omega
  set d := decodeLR w with hd
  set F1 := Function.update (Function.update (Function.update F "r.ok" [(decOut d u C.bit).1])
    "r.mu" [(decOut d u C.bit).2.1]) "r.used" [(decOut d u C.bit).2.2] with hF1
  have hmu1 : (decOut d u C.bit).2.1 ≤ 1 := decOut_mu_le _ _ _
  have e1 : ∀ n, n ≠ "r.ok" → n ≠ "r.mu" → n ≠ "r.used" → F1 n = F n := by
    intro n n1 n2 n3; simp [hF1, Function.update_apply, n1, n2, n3]
  let FE : List Bool → String → List ℕ := fun c => Function.update
        (Function.update (Function.update (Function.update F1 "r.r" (chunks C.m 1 c)) "r.U"
          (tmv C.m C.n C.K (chunks C.m 1 c) (F1 "r.A"))) "r.v"
            [mdot C.m C.K (chunks C.m 1 c) (F1 "r.b") (decOut d u C.bit).2.1]) "r.a"
        (fit (C.n * C.K) (bitsToNats (unchunk C.K (tmv C.m C.n C.K (chunks C.m 1 c) (F1 "r.A")))) ++
          fit C.K (bitsToNats (unchunk C.K [mdot C.m C.K (chunks C.m 1 c) (F1 "r.b")
            (decOut d u C.bit).2.1])) ++ (F1 "r.a").drop (C.n * C.K + C.K))
  refine ⟨fun c => Function.update (FE c) "r.al"
    [if (decOut d u C.bit).1 = 0 then 0 else C.CT], ?_, ?_⟩
  · rw [challenge_eq]
    have single : ∀ (n : Node) (s : Store), Node.runAll (rcircuit C A kA a) kA HB [n] env s =
        Node.run (rcircuit C A kA a) kA HB n env s := by
      intro n s; simp
    simp only [Node.run_seq, Node.runAll_append, single]
    have qt : queryWord C.L (F "r.q") w.length = w := by rw [hq]; exact queryWord_fit hwL
    rw [stepDec C A kA a F s env w.length u C.bit d (by rw [hq]; simp) (by rw [hq]; simp) hk hwW
      hu hbit (by rw [qt]) hok hmu, pure_bind]
    have hE := stepEnc C A kA a F1 s env (decOut d u C.bit).2.1
      (by rw [e1 _ (by decide) (by decide) (by decide), hA, length_matEntries'])
      (by rw [e1 _ (by decide) (by decide) (by decide), hA]; exact lt_of_mem_matEntries' _)
      (by rw [e1 _ (by decide) (by decide) (by decide), hb]; simp [Consts.m])
      (by rw [e1 _ (by decide) (by decide) (by decide), hb]; intro x hx
          simp only [List.mem_map, List.mem_ofFn] at hx
          obtain ⟨y, ⟨j, rfl⟩, rfl⟩ := hx; exact ZMod.val_lt _)
      (by simp [hF1, Function.update_apply]) hmu1
      (by rw [e1 _ (by decide) (by decide) (by decide), hr])
      (by rw [e1 _ (by decide) (by decide) (by decide), hU])
      (by rw [e1 _ (by decide) (by decide) (by decide), hv])
      (by rw [e1 _ (by decide) (by decide) (by decide), ha])
    rw [Node.run_seq] at hE
    rw [hE, bind_assoc]
    congr 1; funext c
    rw [pure_bind, stepSel C A kA a (FE c) s env (decOut d u C.bit).1
      (by simp [FE, hF1, Function.update_apply])
      (by simp [FE, Function.update_apply]; rw [e1 _ (by decide) (by decide) (by decide), hCTn])
      (by simp [FE, Function.update_apply]; rw [e1 _ (by decide) (by decide) (by decide), hzero])
      (by simp [FE, Function.update_apply]; rw [e1 _ (by decide) (by decide) (by decide), hal])
      hCTW]
  · intro c
    have fA : F1 "r.A" = matEntries p.1 := by rw [e1 _ (by decide) (by decide) (by decide), hA]
    have fb : F1 "r.b" = (List.ofFn p.2).map ZMod.val := by
      rw [e1 _ (by decide) (by decide) (by decide), hb]
    have fa : F1 "r.a" = F "r.a" := e1 _ (by decide) (by decide) (by decide)
    have lX : (fit (C.n * C.K) (bitsToNats (unchunk C.K (tmv C.m C.n C.K (chunks C.m 1 c)
        (F1 "r.A")))) ++ fit C.K (bitsToNats (unchunk C.K [mdot C.m C.K (chunks C.m 1 c) (F1 "r.b")
          (decOut d u C.bit).2.1]))).length = C.CT := by simp [Consts.CT]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn
      simp only [chNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hn
      simp only [FE, Function.update_apply, n4, n5, n6, n7, n8, if_false]
      exact e1 n n1 n2 n3
    · simp [FE, hF1, Function.update_apply]
    · simp [FE, Function.update_apply]
    · intro n hn hne
      simp only [chNames, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [FE, hF1, Function.update_apply, hok]
      · simp [FE, hF1, Function.update_apply, hmu]
      · exact absurd rfl hne
      · simp [FE, Function.update_apply, hr]
      · simp [FE, Function.update_apply, hU, tmv]
      · simp [FE, Function.update_apply, hv]
      · simp only [FE, Function.update_apply, if_true, show ("r.a" = "r.al") = False by decide,
          if_false, List.length_append, length_fit, List.length_drop, fa, ha]
        have hCT' : C.CT = C.n * C.K + C.K := rfl
        omega
      · simp [FE, Function.update_apply, hal]
    · simp only [FE, Function.update_apply, show ("r.a" = "r.al") = False by decide, if_false,
        if_true, fa]
      intro x hx
      simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact all_fit (by norm_num) (fun _ h => lt_of_mem_bitsToNats h) x hx
      · exact all_fit (by norm_num) (fun _ h => lt_of_mem_bitsToNats h) x hx
      · exact hab x (List.mem_of_mem_drop hx)
    · intro cc x y hc hdx hu0
      subst hc hu0
      simp only [FE, Function.update_apply, show ("r.a" = "r.al") = False by decide, if_false,
        if_true]
      rw [List.take_append_of_le_length (by rw [lX]), List.take_of_length_le (by rw [lX]), fA, fb]
      have hm : (decOut d false C.bit).2.1 = (if C.bit then y else x).toNat := by
        rw [hdx]; rfl
      rw [hm]
      exact ct_eq p _ cc

end SigabaNeo.Lattices.PKE.Regev.Red.OracleProof
