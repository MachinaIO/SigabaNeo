import PE.ExpLUT.RunCall
import PE.ExpLUT.RunLaw

/-! Shared buffer operations, initialization and ciphertext distribution lemmas. -/

set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit Cslib Cslib.Probability Dim

variable (S κ : ℕ)

theorem buffer?_ct : (explutCircuit S).buffer? "ct" = some ⟨"ct", .mul "Cc" "N", "K"⟩ := rfl
theorem buffer?_wC : (explutCircuit S).buffer? "wC" = some ⟨"wC", "Lct", 1⟩ := rfl
theorem buffer?_eout :
    (explutCircuit S).buffer? "eout" = some ⟨"eout", .add (.mul 2 "Lct") 1, 1⟩ := rfl
theorem buffer?_sin : (explutCircuit S).buffer? "sin" = some ⟨"sin", 1, 1⟩ := rfl

theorem lookup_buffers (b : String) :
    ((explutCircuit S).buffers.map fun x => (x.name, Array.replicate (x.length.eval κ (envG S κ)) 0)).lookup b =
      ((explutCircuit S).buffer? b).map fun x => Array.replicate (x.length.eval κ (envG S κ)) 0 := by
  simp only [Implementation.buffer?]
  induction (explutCircuit S).buffers with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.lookup, List.find?_cons]
    by_cases h : b = x.name
    · subst h; simp
    · have h1 : (b == x.name) = false := by simp [h]
      have h2 : (x.name == b) = false := by simp [Ne.symm h]
      simp [h1, h2, ih]

theorem all_lt_wr {a : Array ℕ} {i B : ℕ} {ys : List ℕ} (ha : ∀ x ∈ a.toList, x < B)
    (hy : ∀ y ∈ ys, y < B) : ∀ x ∈ (wr a i ys).toList, x < B := by
  intro x hx
  simp only [wr, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact ha x (List.mem_of_mem_take hx)
  · exact hy x hx
  · exact ha x (List.mem_of_mem_drop hx)

theorem length_sampleCoefs (N K n c : ℕ) (f : List Bool → ZMod (modQ K)) (cs : List Bool) :
    (sampleCoefs N K n c f cs).length = n * N := by
  simp [sampleCoefs]

theorem sampleCoefs_lt (N K n c : ℕ) (f : List Bool → ZMod (modQ K)) (cs : List Bool) :
    ∀ y ∈ sampleCoefs N K n c f cs, y < 2 ^ K := by
  intro y hy
  simp only [sampleCoefs, List.mem_map] at hy
  obtain ⟨k, -, rfl⟩ := hy
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (H : Handler m) (hH0 : H.coins 0 = pure [])

/-- `SampleU` into the ciphertext buffer. -/
theorem run_sampleU (n off : Size) {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} {a : Array ℕ} (ha : s.lookup "ct" = some a)
    (hb : off.eval κ (envG S κ) + n.eval κ (envG S κ) * N ≤ a.size) :
    Node.run (explutCircuit S) κ H (.call ⟨SampleU, SampleU.tm⟩ [n, "N", "K"] []
        [{ buf := "ct", idx := { base := off } }]) (envG S κ) s =
      H.coins (n.eval κ (envG S κ) * N * K) >>= fun cs =>
        pure (s.put "ct" (wr a (off.eval κ (envG S κ))
          (sampleCoefs N K (n.eval κ (envG S κ)) K (uCoef K) cs))) := by
  have hpv : pvOf κ (envG S κ) [n, "N", "K"] = [n.eval κ (envG S κ), N, K] := by
    simp [pvOf, Size.eval, hN, hK]
  have := run_call_0_1 (explutCircuit S) κ H (op := ⟨SampleU, SampleU.tm⟩) (ps := [n, "N", "K"])
    (r := { buf := "ct", idx := { base := off } }) (s := s) (env := envG S κ)
    (Y := fun cs => sampleCoefs N K (n.eval κ (envG S κ)) K (uCoef K) cs) (a := a)
    (b := ⟨"ct", .mul "Cc" "N", "K"⟩) rfl rfl rfl
    (fun cs => by rw [hpv]; rfl) ha (buffer?_ct S)
    (fun cs => by simp only [length_sampleCoefs, Index.eval, List.map_nil, List.sum_nil,
      Nat.add_zero]; exact hb)
    (fun cs y hy => by simpa [Size.eval, hK] using sampleCoefs_lt _ _ _ _ _ cs y hy)
  have hr : SampleU.randAt (pvOf κ (envG S κ) [n, "N", "K"]) = n.eval κ (envG S κ) * N * K := by
    rw [hpv]; rfl
  simp only [Index.eval, List.map_nil, List.sum_nil, Nat.add_zero] at this
  rw [this, hr]


include hH0 in
/-- `Unpack` of the ciphertext buffer into `wC`. -/
theorem run_unpackCt {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} {a w : Array ℕ} (ha : s.lookup "ct" = some a) (hw : s.lookup "wC" = some w)
    (hsa : a.size = envG S κ "Cc" * N) (hlt : ∀ x ∈ a.toList, x < 2 ^ K)
    (hsw : envG S κ "Cc" * N * K ≤ w.size) :
    Node.run (explutCircuit S) κ H (.call ⟨Unpack, Unpack.tm⟩ [.mul "Cc" "N", "K"] [{ buf := "ct" }]
        [{ buf := "wC" }]) (envG S κ) s =
      pure (s.put "wC" (wr w 0 (fit (envG S κ "Cc" * N * K) (bitsToNats (unchunk K a.toList))))) := by
  have hpv : pvOf κ (envG S κ) [.mul "Cc" "N", "K"] = [envG S κ "Cc" * N, K] := by
    simp [pvOf, Size.eval, hN, hK]
  have hcnt : (pt "y" "n" "w").count.eval 0 (Unpack.env (pvOf κ (envG S κ) [.mul "Cc" "N", "K"])) =
      envG S κ "Cc" * N := by rw [hpv]; rfl
  have hwd : (pt "y" "n" "w").width.eval 0 (Unpack.env (pvOf κ (envG S κ) [.mul "Cc" "N", "K"])) =
      K := by rw [hpv]; rfl
  have hread : (a.toList.drop (({ buf := "ct" } : Ref).idx.eval κ (envG S κ))).take
      ((pt "y" "n" "w").count.eval 0 (Unpack.env (pvOf κ (envG S κ) [.mul "Cc" "N", "K"]))) =
      a.toList := by
    rw [hcnt]; simp [Index.eval, Size.eval, ← hsa]
  have := run_call_1_1 (explutCircuit S) κ H (op := ⟨Unpack, Unpack.tm⟩) (ps := [.mul "Cc" "N", "K"])
    (r0 := { buf := "ct" }) (r := { buf := "wC" }) (s := s) (env := envG S κ) (p0 := pt "y" "n" "w")
    (Y := fun _ => fit (envG S κ "Cc" * N * K) (bitsToNats (unchunk K a.toList))) (a0 := a) (a := w)
    (b := ⟨"wC", "Lct", 1⟩) rfl rfl ha
    (by rw [hcnt]; simp [Index.eval, Size.eval, hsa])
    (by rw [hread, hwd]; exact hlt) rfl
    (fun cs => by rw [hread, hpv]; rfl) hw (buffer?_wC S)
    (fun cs => by simp [Index.eval, Size.eval, hsw])
    (fun cs y hy => by
      simp only [Size.eval]
      exact all_fit (by norm_num) (fun x hx => by simpa using lt_of_mem_bitsToNats hx) y hy)
  have hr : Unpack.randAt (pvOf κ (envG S κ) [.mul "Cc" "N", "K"]) = 0 := by rw [hpv]; rfl
  rw [this, hr]
  simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hH0, pure_bind,
    LawfulFailure.pure_eq]


include hH0 in
/-- `Frame` of `wC` into `eout`. -/
theorem run_frameCt {s : Store} {w e : Array ℕ} (hw : s.lookup "wC" = some w)
    (he : s.lookup "eout" = some e) (hsw : w.size = envG S κ "Lct") (hlt : ∀ x ∈ w.toList, x < 2)
    (hse : 2 * envG S κ "Lct" + 1 ≤ e.size) :
    Node.run (explutCircuit S) κ H (.call ⟨Frame, Frame.tm⟩ ["Lct"] [{ buf := "wC" }]
        [{ buf := "eout" }]) (envG S κ) s =
      pure (s.put "eout" (wr e 0 (bitsToNats (frameBits (natsToBits (fit (envG S κ "Lct")
        w.toList)))))) := by
  have hpv : pvOf κ (envG S κ) ["Lct"] = [envG S κ "Lct"] := by simp [pvOf, Size.eval]
  have hcnt : (pt "x" "n" 1).count.eval 0 (Frame.env (pvOf κ (envG S κ) ["Lct"])) =
      envG S κ "Lct" := by rw [hpv]; rfl
  have hwd : (pt "x" "n" 1).width.eval 0 (Frame.env (pvOf κ (envG S κ) ["Lct"])) = 1 := by
    rw [hpv]; rfl
  have hread : (w.toList.drop (({ buf := "wC" } : Ref).idx.eval κ (envG S κ))).take
      ((pt "x" "n" 1).count.eval 0 (Frame.env (pvOf κ (envG S κ) ["Lct"]))) = w.toList := by
    rw [hcnt]; simp [Index.eval, Size.eval, ← hsw]
  have := run_call_1_1 (explutCircuit S) κ H (op := ⟨Frame, Frame.tm⟩) (ps := ["Lct"])
    (r0 := { buf := "wC" }) (r := { buf := "eout" }) (s := s) (env := envG S κ) (p0 := pt "x" "n" 1)
    (Y := fun _ => bitsToNats (frameBits (natsToBits (fit (envG S κ "Lct") w.toList)))) (a0 := w)
    (a := e) (b := ⟨"eout", .add (.mul 2 "Lct") 1, 1⟩) rfl rfl hw
    (by rw [hcnt]; simp [Index.eval, Size.eval, hsw])
    (by rw [hread, hwd]; simpa using hlt) rfl
    (fun cs => by rw [hread, hpv]; rfl) he (buffer?_eout S)
    (fun cs => by simp [Index.eval, Size.eval, hse])
    (fun cs y hy => by simpa [Size.eval] using lt_of_mem_bitsToNats hy)
  have hr : Frame.randAt (pvOf κ (envG S κ) ["Lct"]) = 0 := by rw [hpv]; rfl
  rw [this, hr]
  simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hH0, pure_bind,
    LawfulFailure.pure_eq]


/-- The layout of the ciphertext buffer, in terms of the block sizes. -/
theorem ct_layout :
    envG S κ "ch" = envG S κ "BC" ∧
    envG S κ "cca" = envG S κ "BC" + envG S κ "J2" * envG S κ "C2" ∧
    envG S κ "ccb" = envG S κ "BC" + envG S κ "J2" * envG S κ "C2" + envG S κ "b" * envG S κ "CD" ∧
    envG S κ "cci" = envG S κ "BC" + envG S κ "J2" * envG S κ "C2" + envG S κ "b" * envG S κ "CD" +
      κ * envG S κ "C2" ∧
    envG S κ "cc0" = envG S κ "BC" + envG S κ "J2" * envG S κ "C2" + envG S κ "b" * envG S κ "CD" +
      κ * envG S κ "C2" + κ * envG S κ "CD" ∧
    envG S κ "ccm" = envG S κ "BC" + envG S κ "J2" * envG S κ "C2" + envG S κ "b" * envG S κ "CD" +
      κ * envG S κ "C2" + κ * envG S κ "CD" + envG S κ "C2" ∧
    envG S κ "Cc" = envG S κ "BC" + envG S κ "J2" * envG S κ "C2" + envG S κ "b" * envG S κ "CD" +
      κ * envG S κ "C2" + κ * envG S κ "CD" + envG S κ "C2" + 1 := by
  refine ⟨env_ch S κ, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [env_Cc, env_ccm, env_cc0, env_cci, env_ccb, env_cca, env_ch]

end Run

/-! ### The program -/

theorem eval_coins' (n : ℕ) : ProbComp.eval (Program.coins n) = Samplers.coins n := by
  rw [eval_coins]; rfl

theorem handler_coins_zero {ops : ℕ} :
    (Program.handler (ops := ops)).coins 0 = (pure [] : OptionT (ProbOracleComp (Program.Spec ops)) _) := by
  simp [Program.handler, coins_zero, ProbOracleComp.sample_pure]

theorem initStore_lookup (x : Array ℕ) (b : String) (hb : b ≠ "sin") :
    ((explutCircuit S).initStore κ ["sin"] [x]).lookup b =
      ((explutCircuit S).buffer? b).map fun bf => Array.replicate (bf.length.eval κ (envG S κ)) 0 := by
  simp only [Implementation.initStore, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil]
  rw [lookup_put_ne' _ _ _ _ hb]
  exact lookup_buffers S κ b

theorem shapes_sin : Program.shapes (explutCircuit S) κ ["sin"] = [(1, 1)] := by
  rw [Program.shapes_eq, List.map_cons, List.map_nil, buffer?_sin]; rfl

theorem shapes_eoutSim :
    Program.shapes (explutCircuit S) κ ["eout"] = [(2 * envG S κ "Lct" + 1, 1)] := by
  rw [Program.shapes_eq, List.map_cons, List.map_nil, buffer?_eout]; rfl

/-! ### The law of a ciphertext word -/

section Law

variable (D : Dims)

/-- `n` ring elements `unifRing` from `m = n N K` coins. -/
theorem coins_law (n m : ℕ) (h : m = n * (D.N * D.K)) :
    (Samplers.coins m).map
        (fun cs => (List.range n).map fun r => Samplers.unifRing D (Samplers.block (D.N * D.K) cs r)) =
      lawL (Samplers.unifRingLaw D) n := by
  subst h
  exact coins_unifRings D n

variable (U : PMF (Rg D))

theorem law_b (n : ℕ) (hn : D.mb + D.K = n) :
    (fam U (BCol (Wb D) (setting D).τ)).map (fun b => (bcols D).map b) = lawL U n :=
  lawL_enum U (enumBcols D) (by rw [← hn]; show (bcolsOf _ _).length = _; simp) _ fun _ => rfl

theorem law_h (n : ℕ) (hn : 2 * D.b * (2 * D.K) = n) :
    (fam (fam U (Col (setting D).τ)) (Jh D)).map
        (fun h => (jhs D).flatMap fun k => rowL (h k)) = lawL U n := by
  rw [map_pi_pi]
  exact lawL_enum U ((enumJhs D).prod (enumCols _))
    (by rw [← hn]; simp only [Enum.prod, enumJhs, enumCols]; rw [length_sprod]; simp) _
    fun v => by simp only [rowL, flatMap_product]; rfl

theorem law_rows {ι : Type} [Fintype ι] [DecidableEq ι] (E : Enum ι) (n : ℕ)
    (hn : E.l.length * (2 * D.K) = n) :
    (fam (fam U (Col (setting D).τ)) ι).map
        (fun h => E.l.flatMap fun k => rowL (h k)) = lawL U n := by
  rw [map_pi_pi]
  exact lawL_enum U (E.prod (enumCols _))
    (by rw [← hn]; simp only [Enum.prod, enumCols]; rw [length_sprod]; simp) _
    fun v => by simp only [rowL, flatMap_product]; rfl

theorem law_row (n : ℕ) (hn : 2 * D.K = n) :
    (fam U (Col (setting D).τ)).map (fun c => rowL c) = lawL U n :=
  lawL_enum U (enumCols _) (by rw [← hn]; simp [enumCols]) _ fun _ => rfl

theorem law_digs {ι : Type} [Fintype ι] [DecidableEq ι] (E : Enum ι) (n : ℕ)
    (hn : E.l.length * (8 * D.K * D.K * D.K) = n) :
    (fam (fam (fam U (Col (setting D).τ)) (Dig (setting D).τ)) ι).map
        (fun c => E.l.flatMap fun t => cdL (c t)) = lawL U n := by
  rw [map_pi_pi_pi]
  refine lawL_enum U (E.prod ((enumDig _).prod (enumCols _))) ?_ _ fun v => ?_
  · rw [← hn]
    simp only [Enum.prod, enumCols, enumDig, Enum.map]
    rw [length_sprod, length_sprod, List.length_map, length_sprod]
    simp only [length_cols, setting_τ]
    ring
  · simp only [cdL_eq, flatMap_product]
    rfl

end Law

end AdvancedCryptography.ExpLUT.Arch
