import PE.ExpLUT.RunKeyGenC2Steps

/-!
# The tests of `keyMidC2`

After the first loop, `InBox` tests the last columns of the key and the second loop the short
coordinates of every block `β_i`; `bok` ends with the conjunction of the tests (`run_tests`).
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGC2

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim AdvancedCryptography.ExpLUT.Arch
open Classical

/-- A one-element buffer written whole. -/
theorem bit_write {impl : Implementation} {κ : ℕ} {env : String → ℕ} {s s' : Store} {nm : String}
    {w : Size} {v : ℕ} (hs : Fits impl κ env s) (hb : impl.buffer? nm = some ⟨nm, 1, w⟩)
    (h' : ∀ a, s.lookup nm = some a → s'.lookup nm = some (wr a 0 [v])) :
    s'.lookup nm = some #[v] := by
  obtain ⟨a, ha, hz, -⟩ := hs nm _ hb
  rw [h' a ha, wr_all _ _ (by rw [hz]; rfl)]

theorem rdRef_bit {κ : ℕ} {s : Store} {env : String → ℕ} {nm : String} {v : ℕ}
    (h : s.lookup nm = some #[v]) :
    rdRef κ s env { buf := nm, idx := { base := 0, terms := [] } } 1 = [v] := by
  simp [rdRef, h, Index.eval]

/-- The conjunction of the tests after `k` blocks. -/
def Qk (S κ : ℕ) (msk : MSKt (dims S κ) κ) (F : BP (Pos κ))
    (p : Samplers.PI (dims S κ) → Rg (dims S κ)) (k : ℕ) : Prop :=
  BoxOK (N := (dims S κ).N) (K := (dims S κ).K) (2 ^ (boxBits S κ - 1) - 1 - 2 ^ shiftBits S κ)
      (2 ^ (dims S κ).b * (2 * (dims S κ).b) * (2 * (dims S κ).K) + 2 * (dims S κ).K)
      (2 ^ (dims S κ).b * ((dims S κ).mb + (dims S κ).K))
      (keyF (dims S κ) (assemble (p - realTrap msk.T (zOf S κ msk F p)) (zOf S κ msk F p))) ∧
    ∀ i < k, BoxOK (N := (dims S κ).N) (K := (dims S κ).K)
      (2 ^ (boxBits S κ - 1) - 1 - 2 ^ shiftBits S κ) (dims S κ).mb
      (i * ((dims S κ).mb + (dims S κ).K))
      (keyF (dims S κ) (assemble (p - realTrap msk.T (zOf S κ msk F p)) (zOf S κ msk F p)))

theorem qk_succ (S κ : ℕ) (msk : MSKt (dims S κ) κ) (F : BP (Pos κ))
    (p : Samplers.PI (dims S κ) → Rg (dims S κ)) (k : ℕ) :
    Qk S κ msk F p (k + 1) ↔ Qk S κ msk F p k ∧
      BoxOK (N := (dims S κ).N) (K := (dims S κ).K)
        (2 ^ (boxBits S κ - 1) - 1 - 2 ^ shiftBits S κ) (dims S κ).mb
        (k * ((dims S κ).mb + (dims S κ).K))
        (keyF (dims S κ) (assemble (p - realTrap msk.T (zOf S κ msk F p)) (zOf S κ msk F p))) := by
  unfold Qk
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun i hi => h2 i (by omega)⟩, h2 k (by omega)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact h2 i h
    · exact h3

theorem sel_val (P Q P' : Prop) (h : P' ↔ P ∧ Q) :
    wr #[(if P then 1 else 0 : ℕ)] 0
        (if [(if Q then 1 else 0 : ℕ)].headD 0 ≠ 0 then [(if P then 1 else 0 : ℕ)]
          else [(if Q then 1 else 0 : ℕ)]) = #[if P' then 1 else 0] := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ, h, wr]

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))
variable (msk : MSKt (dims S κ) κ) (F : BP (Pos κ)) (p : Samplers.PI (dims S κ) → Rg (dims S κ))

include hc in
/-- **The test of the last columns.** -/
theorem run_inboxE {s : Store} (hfit : Fits (explutCircuit S) κ (envG S κ) s)
    (hkey : HasR (dims S κ).N (dims S κ).K s "key" (envG S κ "KC")
      (keyF (dims S κ) (assemble (p - realTrap msk.T (zOf S κ msk F p)) (zOf S κ msk F p)))) :
    Good NF (fun s' => Fits (explutCircuit S) κ (envG S κ) s' ∧
        (∀ c, c ≠ "bok" → s'.lookup c = s.lookup c) ∧
        s'.lookup "bok" = some #[if Qk S κ msk F p 0 then 1 else 0])
      (Node.run (explutCircuit S) κ H inboxE (envG S κ) s) := by
  have hsafe : Safe (explutCircuit S) κ inboxE (envG S κ) := by
    have := safe_C2 S κ
    rw [keyMidC2_eq] at this
    exact this.2.1
  have hN := envD_N S κ
  have hK := envD_K S κ
  have hbx := envD_bxB S κ
  have hsh := envD_shB S κ
  have hnE := hnE S κ
  have hkE := hkE S κ
  have hKC := hKC S κ
  rw [hKC] at hkey
  have hK0 := (dims S κ).K_pos
  refine good_mono NF ?_ (call1_vals (explutCircuit S) κ H NF hc hsafe hfit
    (Y := [if Qk S κ msk F p 0 then 1 else 0]) fun cs => ?_)
  · rintro s' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, bit_write hfit (bufsf_bok S) fun a ha => by
      rw [h3 a ha]; simp [Index.eval]⟩
  · simp only [List.map_cons, List.map_nil, Size.eval, hnE, hN, hK, hbx, hsh]
    show InBox.meaning _ ((InBox.inputs.zip _).map _) cs = _
    rw [reads_InBox, rdRef_hasR (o := 2 ^ (dims S κ).b * ((dims S κ).mb + (dims S κ).K)) hkey
      (by simp [Index.eval, Size.eval, hkE, hN]) (by omega), meaning_InBox hK0, toNat_decide_boxOK]
    congr 3
    simp only [Qk, Nat.not_lt_zero, false_imp_iff, implies_true, and_true]

/-- The invariant of the second loop after `k` blocks, from the store `sb`. -/
def I2 (sb : Store) (k : ℕ) (s : Store) : Prop :=
  Fits (explutCircuit S) κ (envG S κ) s ∧ (∀ c, c ≠ "bok" → c ≠ "tok" → s.lookup c = sb.lookup c) ∧
  s.lookup "bok" = some #[if Qk S κ msk F p k then 1 else 0]

include hc in
/-- **One round of the second loop.** -/
theorem body2_step (sb : Store)
    (hkey : HasR (dims S κ).N (dims S κ).K sb "key" (envG S κ "KC")
      (keyF (dims S κ) (assemble (p - realTrap msk.T (zOf S κ msk F p)) (zOf S κ msk F p))))
    (hsafe : Safe (explutCircuit S) κ (.loop "i" "W" body2) (envG S κ))
    (k : ℕ) (hk : k < envG S κ "W") (s : Store) (hI : I2 S κ msk F p sb k s) :
    Good NF (I2 S κ msk F p sb (k + 1))
      (Node.run (explutCircuit S) κ H body2 (bindVar (envG S κ) "i" k) s) := by
  obtain ⟨hfit, hfr, hbok⟩ := hI
  have hsb : Safe (explutCircuit S) κ body2 (bindVar (envG S κ) "i" k) := hsafe.2 k hk
  obtain ⟨hs1, hs2, -⟩ := hsb
  have hN := envD_N S κ
  have hK := envD_K S κ
  have hmb := envD_mb S κ
  have hW := envD_W S κ
  have hbx := envD_bxB S κ
  have hsh := envD_shB S κ
  have hBC := hBC S κ
  have hKC := hKC S κ
  rw [hW] at hk
  have hkey' := hasR_frame hkey (hfr "key" (by decide) (by decide))
  rw [hKC] at hkey'
  have hbk := blk_le hk ((dims S κ).mb + (dims S κ).K)
  have hK0 := (dims S κ).K_pos
  have hfit' := (fits_bindVar (explutCircuit S) κ k (noBufVar_i S) s).mpr hfit
  have e4 : ({ base := 0, terms := [("i", (.mul "BC" "N"))] } : Index).eval κ
      (bindVar (envG S κ) "i" k) = (k * ((dims S κ).mb + (dims S κ).K)) * (dims S κ).N := by
    simp only [Index.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Size.eval, bindVar]
    simp (config := {decide := true}) only [ite_true, ite_false, hN, hBC]
    ring
  rw [body2, Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  refine good_bind NF (call1_vals (explutCircuit S) κ H NF hc hs1 hfit'
    (Y := [if BoxOK (N := (dims S κ).N) (K := (dims S κ).K)
      (2 ^ (boxBits S κ - 1) - 1 - 2 ^ shiftBits S κ) (dims S κ).mb
      (k * ((dims S κ).mb + (dims S κ).K))
      (keyF (dims S κ) (assemble (p - realTrap msk.T (zOf S κ msk F p)) (zOf S κ msk F p)))
      then 1 else 0]) fun cs => ?_) fun s1 ⟨hf1, hk1, hw1⟩ => ?_
  · simp only [List.map_cons, List.map_nil, Size.eval, bindVar]
    simp (config := {decide := true}) only [ite_false, hN, hK, hmb, hbx, hsh]
    show InBox.meaning _ ((InBox.inputs.zip _).map _) cs = _
    rw [reads_InBox, rdRef_hasR hkey' e4 (by omega), meaning_InBox hK0, toNat_decide_boxOK]
  have htok : s1.lookup "tok" = some #[if BoxOK (N := (dims S κ).N) (K := (dims S κ).K)
      (2 ^ (boxBits S κ - 1) - 1 - 2 ^ shiftBits S κ) (dims S κ).mb
      (k * ((dims S κ).mb + (dims S κ).K))
      (keyF (dims S κ) (assemble (p - realTrap msk.T (zOf S κ msk F p)) (zOf S κ msk F p)))
      then 1 else 0] :=
    bit_write hfit' (bufsf_tok S) fun a ha => by rw [hw1 a ha]; simp [Index.eval]
  have hbok1 := (hk1 "bok" (by decide)).trans hbok
  refine good_mono NF ?_ (good_select_val (explutCircuit S) κ H NF hc hs2 hf1)
  rintro s2 ⟨hf2, hk2, ad, had, hw2⟩
  rw [hbok1] at had
  cases had
  refine ⟨(fits_bindVar (explutCircuit S) κ k (noBufVar_i S) s2).mp hf2,
    fun c h1 h2 => by rw [hk2 c h1, hk1 c h2, hfr c h1 h2], ?_⟩
  rw [hw2, rdRef_bit htok, rdRef_bit hbok1, show ({ base := 0, terms := [] } : Index).eval κ
    (bindVar (envG S κ) "i" k) = 0 by simp [Index.eval], sel_val _ _ _ (qk_succ S κ msk F p k)]

include hc in
/-- **The tests**: after the second loop, `bok` holds the conjunction of the tests. -/
theorem run_loop2 (sb : Store) (hfit : Fits (explutCircuit S) κ (envG S κ) sb)
    (hkey : HasR (dims S κ).N (dims S κ).K sb "key" (envG S κ "KC")
      (keyF (dims S κ) (assemble (p - realTrap msk.T (zOf S κ msk F p)) (zOf S κ msk F p))))
    (hbok : sb.lookup "bok" = some #[if Qk S κ msk F p 0 then 1 else 0]) :
    Good NF (fun s => Fits (explutCircuit S) κ (envG S κ) s ∧
        (∀ c, c ≠ "bok" → c ≠ "tok" → s.lookup c = sb.lookup c) ∧
        s.lookup "bok" = some #[if Qk S κ msk F p (2 ^ (dims S κ).b) then 1 else 0])
      (Node.run (explutCircuit S) κ H (.loop "i" "W" body2) (envG S κ) sb) := by
  have hsafe : Safe (explutCircuit S) κ (.loop "i" "W" body2) (envG S κ) := by
    have := safe_C2 S κ
    rw [keyMidC2_eq] at this
    exact this.2.2.1
  have e : (Size.var "W").eval κ (envG S κ) = 2 ^ (dims S κ).b := envD_W S κ
  rw [← e]
  exact good_loop (explutCircuit S) κ H NF (I2 S κ msk F p sb)
    (fun k hk s hs => body2_step S κ H NF hc msk F p sb hkey hsafe k hk s hs)
    ⟨hfit, fun _ _ _ => rfl, hbok⟩

end Run

end AdvancedCryptography.ExpLUT.Arch.KGC2
