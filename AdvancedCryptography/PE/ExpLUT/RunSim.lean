import PE.ExpLUT.RunCall
import PE.ExpLUT.RunLaw

/-!
# The run of the simulator

`simSpec : SimSpec`: the algorithm `Sim` of the circuit draws seven blocks of `unifRing` ring
elements into the ciphertext buffer (in the order of `ctUU`), unpacks and frames it.
-/

set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit Cslib Cslib.Probability Dim

/-- The body of `Sim`. -/
noncomputable def simBody : Node := .seq [
  .call ⟨SampleU, SampleU.tm⟩ ["BC", "N", "K"] [] [{ buf := "ct" }],
  .call ⟨SampleU, SampleU.tm⟩ [.mul "J2" "C2", "N", "K"] []
    [{ buf := "ct", idx := { base := .mul "ch" "N" } }],
  .call ⟨SampleU, SampleU.tm⟩ [1, "N", "K"] [] [{ buf := "ct", idx := { base := .mul "ccm" "N" } }],
  .call ⟨SampleU, SampleU.tm⟩ [.mul .kappa "C2", "N", "K"] []
    [{ buf := "ct", idx := { base := .mul "ccb" "N" } }],
  .call ⟨SampleU, SampleU.tm⟩ ["C2", "N", "K"] [] [{ buf := "ct", idx := { base := .mul "cc0" "N" } }],
  .call ⟨SampleU, SampleU.tm⟩ [.mul .kappa "CD", "N", "K"] []
    [{ buf := "ct", idx := { base := .mul "cci" "N" } }],
  .call ⟨SampleU, SampleU.tm⟩ [.mul "b" "CD", "N", "K"] []
    [{ buf := "ct", idx := { base := .mul "cca" "N" } }],
  .call ⟨Unpack, Unpack.tm⟩ [.mul "Cc" "N", "K"] [{ buf := "ct" }] [{ buf := "wC" }],
  .call ⟨Frame, Frame.tm⟩ ["Lct"] [{ buf := "wC" }] [{ buf := "eout" }]]

/-- The algorithm `Sim`. -/
noncomputable def simAlg : Algorithm := ⟨"Sim", ["sin"], ["eout"], simBody⟩

variable (S κ : ℕ)

theorem algorithm?_sim : (explutCircuit S).algorithm? "Sim" = some simAlg := rfl
theorem body_sim : (explutCircuit S).body simAlg = simBody := rfl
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

include hH0 in
/-- **The run of `Sim`**, on a store with a zero ciphertext buffer. -/
theorem run_simBody {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    (hRB : envG S κ "Lct" = envG S κ "Cc" * N * K)
    {s : Store} {w e : Array ℕ}
    (hct : s.lookup "ct" = some (List.replicate (envG S κ "Cc" * N) 0).toArray)
    (hw : s.lookup "wC" = some w) (he : s.lookup "eout" = some e)
    (hsw : w.size = envG S κ "Lct") (hse : e.size = 2 * envG S κ "Lct" + 1) :
    (Node.run (explutCircuit S) κ H simBody (envG S κ) s >>= fun s' =>
        ["eout"].mapM (Store.get s')) =
      H.coins (envG S κ "BC" * N * K) >>= fun c1 =>
      H.coins (envG S κ "J2" * envG S κ "C2" * N * K) >>= fun c2 =>
      H.coins (1 * N * K) >>= fun c3 =>
      H.coins (κ * envG S κ "C2" * N * K) >>= fun c4 =>
      H.coins (envG S κ "C2" * N * K) >>= fun c5 =>
      H.coins (κ * envG S κ "CD" * N * K) >>= fun c6 =>
      H.coins (envG S κ "b" * envG S κ "CD" * N * K) >>= fun c7 =>
        pure [(bitsToNats (frameBits (unchunk K
          (sampleCoefs N K (envG S κ "BC") K (uCoef K) c1 ++
           sampleCoefs N K (envG S κ "J2" * envG S κ "C2") K (uCoef K) c2 ++
           sampleCoefs N K (envG S κ "b" * envG S κ "CD") K (uCoef K) c7 ++
           sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c4 ++
           sampleCoefs N K (κ * envG S κ "CD") K (uCoef K) c6 ++
           sampleCoefs N K (envG S κ "C2") K (uCoef K) c5 ++
           sampleCoefs N K 1 K (uCoef K) c3)))).toArray] := by
  obtain ⟨hch, hcca, hccb, hcci, hcc0, hccm, hCc⟩ := ct_layout S κ
  have eval_one : ∀ env : String → ℕ, (1 : Size).eval κ env = 1 := fun _ => rfl
  have hlay := And.intro hch (And.intro hcca (And.intro hccb (And.intro hcci (And.intro hcc0
    (And.intro hccm hCc)))))
  have hsome : (s.lookup "ct").isSome := by rw [hct]; rfl
  have hct' : ∀ A, (s.put "ct" A).lookup "ct" = some A := fun A => lookup_put_self' s "ct" A hsome
  have hzero : List.replicate (envG S κ "Cc" * N) 0 =
      List.replicate (envG S κ "BC" * N) 0 ++ List.replicate (envG S κ "J2" * envG S κ "C2" * N) 0 ++
        List.replicate (envG S κ "b" * envG S κ "CD" * N) 0 ++
        List.replicate (κ * envG S κ "C2" * N) 0 ++ List.replicate (κ * envG S κ "CD" * N) 0 ++
        List.replicate (envG S κ "C2" * N) 0 ++ List.replicate (1 * N) 0 := by
    simp only [← List.replicate_add, hCc, add_mul]
  simp only [simBody, Node.run_seq, Node.runAll_cons, Node.runAll_nil, bind_assoc]
  -- the seven samples
  rw [run_sampleU S κ H (.var "BC") 0 hN hK hct (by simp [Size.eval, hCc, add_mul]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, Size.eval]
  congr 1; funext c1
  rw [wr_mid' (i := 0) (P := []) (Z := List.replicate (envG S κ "BC" * N) 0)
    (Q := List.replicate (envG S κ "J2" * envG S κ "C2" * N) 0 ++
        List.replicate (envG S κ "b" * envG S κ "CD" * N) 0 ++
        List.replicate (κ * envG S κ "C2" * N) 0 ++ List.replicate (κ * envG S κ "CD" * N) 0 ++
        List.replicate (envG S κ "C2" * N) 0 ++ List.replicate (1 * N) 0)
    (by rw [hzero]; simp only [List.append_assoc, List.nil_append]) rfl
    (by simp [length_sampleCoefs])]
  rw [run_sampleU S κ H (.mul "J2" "C2") (.mul "ch" "N") hN hK (hct' _)
    (by simp [Size.eval, hN, hlay, length_sampleCoefs, add_mul]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, Size.eval, put_put', eval_one]
  congr 1; funext c2
  rw [wr_mid' (i := envG S κ "ch" * envG S κ "N") (P := sampleCoefs N K (envG S κ "BC") K (uCoef K) c1) (Z := List.replicate (envG S κ "J2" * envG S κ "C2" * N) 0) (Q := List.replicate (envG S κ "b" * envG S κ "CD" * N) 0 ++ List.replicate (κ * envG S κ "C2" * N) 0 ++ List.replicate (κ * envG S κ "CD" * N) 0 ++ List.replicate (envG S κ "C2" * N) 0 ++ List.replicate (1 * N) 0)
    (by simp only [List.append_assoc, List.nil_append, List.append_nil])
    (by simp [hN, hlay, length_sampleCoefs, add_mul]; try ring)
    (by simp [length_sampleCoefs])]
  rw [run_sampleU S κ H 1 (.mul "ccm" "N") hN hK (hct' _)
    (by simp [Size.eval, hN, hlay, length_sampleCoefs, add_mul]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, Size.eval, put_put', eval_one]
  congr 1; funext c3
  rw [wr_mid' (i := envG S κ "ccm" * envG S κ "N") (P := sampleCoefs N K (envG S κ "BC") K (uCoef K) c1 ++ sampleCoefs N K (envG S κ "J2" * envG S κ "C2") K (uCoef K) c2 ++ List.replicate (envG S κ "b" * envG S κ "CD" * N) 0 ++ List.replicate (κ * envG S κ "C2" * N) 0 ++ List.replicate (κ * envG S κ "CD" * N) 0 ++ List.replicate (envG S κ "C2" * N) 0) (Z := List.replicate (1 * N) 0) (Q := [])
    (by simp only [List.append_assoc, List.nil_append, List.append_nil])
    (by simp [hN, hlay, length_sampleCoefs, add_mul]; try ring)
    (by simp [length_sampleCoefs])]
  rw [run_sampleU S κ H (.mul .kappa "C2") (.mul "ccb" "N") hN hK (hct' _)
    (by simp [Size.eval, hN, hlay, length_sampleCoefs, add_mul]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, Size.eval, put_put', eval_one]
  congr 1; funext c4
  rw [wr_mid' (i := envG S κ "ccb" * envG S κ "N") (P := sampleCoefs N K (envG S κ "BC") K (uCoef K) c1 ++ sampleCoefs N K (envG S κ "J2" * envG S κ "C2") K (uCoef K) c2 ++ List.replicate (envG S κ "b" * envG S κ "CD" * N) 0) (Z := List.replicate (κ * envG S κ "C2" * N) 0) (Q := List.replicate (κ * envG S κ "CD" * N) 0 ++ List.replicate (envG S κ "C2" * N) 0 ++ sampleCoefs N K (1) K (uCoef K) c3)
    (by simp only [List.append_assoc, List.nil_append, List.append_nil])
    (by simp [hN, hlay, length_sampleCoefs, add_mul]; try ring)
    (by simp [length_sampleCoefs])]
  rw [run_sampleU S κ H (.var "C2") (.mul "cc0" "N") hN hK (hct' _)
    (by simp [Size.eval, hN, hlay, length_sampleCoefs, add_mul]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, Size.eval, put_put', eval_one]
  congr 1; funext c5
  rw [wr_mid' (i := envG S κ "cc0" * envG S κ "N") (P := sampleCoefs N K (envG S κ "BC") K (uCoef K) c1 ++ sampleCoefs N K (envG S κ "J2" * envG S κ "C2") K (uCoef K) c2 ++ List.replicate (envG S κ "b" * envG S κ "CD" * N) 0 ++ sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c4 ++ List.replicate (κ * envG S κ "CD" * N) 0) (Z := List.replicate (envG S κ "C2" * N) 0) (Q := sampleCoefs N K (1) K (uCoef K) c3)
    (by simp only [List.append_assoc, List.nil_append, List.append_nil])
    (by simp [hN, hlay, length_sampleCoefs, add_mul]; try ring)
    (by simp [length_sampleCoefs])]
  rw [run_sampleU S κ H (.mul .kappa "CD") (.mul "cci" "N") hN hK (hct' _)
    (by simp [Size.eval, hN, hlay, length_sampleCoefs, add_mul]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, Size.eval, put_put', eval_one]
  congr 1; funext c6
  rw [wr_mid' (i := envG S κ "cci" * envG S κ "N") (P := sampleCoefs N K (envG S κ "BC") K (uCoef K) c1 ++ sampleCoefs N K (envG S κ "J2" * envG S κ "C2") K (uCoef K) c2 ++ List.replicate (envG S κ "b" * envG S κ "CD" * N) 0 ++ sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c4) (Z := List.replicate (κ * envG S κ "CD" * N) 0) (Q := sampleCoefs N K (envG S κ "C2") K (uCoef K) c5 ++ sampleCoefs N K (1) K (uCoef K) c3)
    (by simp only [List.append_assoc, List.nil_append, List.append_nil])
    (by simp [hN, hlay, length_sampleCoefs, add_mul]; try ring)
    (by simp [length_sampleCoefs])]
  rw [run_sampleU S κ H (.mul "b" "CD") (.mul "cca" "N") hN hK (hct' _)
    (by simp [Size.eval, hN, hlay, length_sampleCoefs, add_mul]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, Size.eval, put_put', eval_one]
  congr 1; funext c7
  rw [wr_mid' (i := envG S κ "cca" * envG S κ "N") (P := sampleCoefs N K (envG S κ "BC") K (uCoef K) c1 ++ sampleCoefs N K (envG S κ "J2" * envG S κ "C2") K (uCoef K) c2) (Z := List.replicate (envG S κ "b" * envG S κ "CD" * N) 0) (Q := sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c4 ++ sampleCoefs N K (κ * envG S κ "CD") K (uCoef K) c6 ++ sampleCoefs N K (envG S κ "C2") K (uCoef K) c5 ++ sampleCoefs N K (1) K (uCoef K) c3)
    (by simp only [List.append_assoc, List.nil_append, List.append_nil])
    (by simp [hN, hlay, length_sampleCoefs, add_mul]; try ring)
    (by simp [length_sampleCoefs])]
  -- unpack and frame
  simp only [List.append_assoc]
  set L7 := sampleCoefs N K (envG S κ "BC") K (uCoef K) c1 ++
    (sampleCoefs N K (envG S κ "J2" * envG S κ "C2") K (uCoef K) c2 ++
    (sampleCoefs N K (envG S κ "b" * envG S κ "CD") K (uCoef K) c7 ++
    (sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c4 ++
    (sampleCoefs N K (κ * envG S κ "CD") K (uCoef K) c6 ++
    (sampleCoefs N K (envG S κ "C2") K (uCoef K) c5 ++ sampleCoefs N K 1 K (uCoef K) c3))))) with hL7
  have hlen7 : L7.length = envG S κ "Cc" * N := by
    simp only [hL7, List.length_append, length_sampleCoefs, hCc]; ring
  have hlt7 : ∀ x ∈ L7.toArray.toList, x < 2 ^ K := by
    intro x hx
    simp only [List.toList_toArray, hL7, List.mem_append] at hx
    rcases hx with h | h | h | h | h | h | h <;> exact sampleCoefs_lt _ _ _ _ _ _ x h
  have hwC : (s.put "ct" L7.toArray).lookup "wC" = some w := by
    rw [lookup_put_ne' _ _ _ _ (by decide)]; exact hw
  rw [run_unpackCt S κ H hH0 hN hK (hct' _) hwC (by simpa using hlen7) hlt7 (by rw [hsw, hRB])]
  simp only [LawfulFailure.pure_eq, pure_bind]
  have hX : (bitsToNats (unchunk K L7.toArray.toList)).length = envG S κ "Cc" * N * K := by
    simp [hlen7]
  rw [fit_of_length hX, wr_all w _ (by rw [hX, hsw, hRB])]
  have hW : ((s.put "ct" L7.toArray).put "wC" (bitsToNats (unchunk K L7.toArray.toList)).toArray).lookup
      "wC" = some (bitsToNats (unchunk K L7.toArray.toList)).toArray :=
    lookup_put_self' _ _ _ (isSome_lookup_put s "ct" "wC" _ (by rw [hw]; rfl))
  have hE : ((s.put "ct" L7.toArray).put "wC" (bitsToNats (unchunk K L7.toArray.toList)).toArray).lookup
      "eout" = some e := by
    rw [lookup_put_ne' _ _ _ _ (by decide), lookup_put_ne' _ _ _ _ (by decide)]; exact he
  rw [run_frameCt S κ H hH0 hW hE (by simp [hX, hRB])
    (fun x hx => lt_of_mem_bitsToNats (by simpa using hx)) (by rw [hse])]
  simp only [LawfulFailure.pure_eq, pure_bind, List.toList_toArray]
  rw [fit_of_length (by rw [length_bitsToNats, length_unchunk, hlen7, hRB]),
    natsToBits_bitsToNats, wr_all e _ (by simp [hse, hlen7, hRB])]
  have hsome' : (((s.put "ct" L7.toArray).put "wC" (bitsToNats (unchunk K L7)).toArray).lookup
      "eout").isSome := by
    rw [lookup_put_ne' _ _ _ _ (by decide), lookup_put_ne' _ _ _ _ (by decide), he]; rfl
  simp only [List.mapM_cons, List.mapM_nil, Store.get, lookup_put_self' _ _ _ hsome',
    LawfulFailure.pure_eq, pure_bind]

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

/-- **The law of `Sim`**, from its coins. -/
theorem run_sim {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K) (x : List Bool) :
    (⟨explutCircuit S, "Sim", κ⟩ : Program).run x =
      (Samplers.coins (envG S κ "BC" * N * K)).bind fun c1 =>
      (Samplers.coins (envG S κ "J2" * envG S κ "C2" * N * K)).bind fun c2 =>
      (Samplers.coins (1 * N * K)).bind fun c3 =>
      (Samplers.coins (κ * envG S κ "C2" * N * K)).bind fun c4 =>
      (Samplers.coins (envG S κ "C2" * N * K)).bind fun c5 =>
      (Samplers.coins (κ * envG S κ "CD" * N * K)).bind fun c6 =>
      (Samplers.coins (envG S κ "b" * envG S κ "CD" * N * K)).map fun c7 =>
        encodeTuple [unchunk K
          (sampleCoefs N K (envG S κ "BC") K (uCoef K) c1 ++
           sampleCoefs N K (envG S κ "J2" * envG S κ "C2") K (uCoef K) c2 ++
           sampleCoefs N K (envG S κ "b" * envG S κ "CD") K (uCoef K) c7 ++
           sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c4 ++
           sampleCoefs N K (κ * envG S κ "CD") K (uCoef K) c6 ++
           sampleCoefs N K (envG S κ "C2") K (uCoef K) c5 ++
           sampleCoefs N K 1 K (uCoef K) c3)] := by
  have hRB : envG S κ "Lct" = envG S κ "Cc" * N * K := by
    rw [env_Lct, env_RB, hN, hK, Nat.mul_assoc]
  have hct := initStore_lookup S κ (chunks 1 1 x).toArray "ct" (by decide)
  have hw := initStore_lookup S κ (chunks 1 1 x).toArray "wC" (by decide)
  have he := initStore_lookup S κ (chunks 1 1 x).toArray "eout" (by decide)
  rw [buffer?_ct] at hct
  rw [buffer?_wC] at hw
  rw [buffer?_eout] at he
  simp only [Option.map_some, Size.eval, hN] at hct hw he
  rw [Array.replicate_eq_toArray_replicate] at hct
  have hrun := run_simBody S κ (Program.handler (ops := 0)) handler_coins_zero hN hK hRB hct hw he
    (by simp) (by simp)
  simp only [Program.run, Program.runWith, Program.runOracle, algorithm?_sim, simAlg, shapes_sin,
    shapes_eoutSim, wordIn_single, List.map_cons, List.map_nil]
  rw [Implementation.run_of_algorithm? _ _ _ (algorithm?_sim S)]
  have hfit : (explutCircuit S).inputsFit κ ["sin"] [(chunks 1 1 x).toArray] = true := by
    simp only [Implementation.inputsFit, List.zip_cons_cons, List.zip_nil_left, List.all_cons,
      List.all_nil, buffer?_sin, Bool.and_true]
    simp only [List.size_toArray, length_chunks, List.toList_toArray, Size.eval, beq_self_eq_true,
      Bool.true_and]
    exact all_chunks 1 1 x
  have hbody : (explutCircuit S).body ⟨"Sim", ["sin"], ["eout"], simBody⟩ = simBody := rfl
  simp only [simAlg, guardM, List.length_singleton, decide_true, ite_true, hfit, hbody, pure_bind]
  rw [show (explutCircuit S).sizeEnv κ = envG S κ from rfl, hrun]
  simp only [Program.handler, OptionT.run_bind_lift, OptionT.run_pure, bind_assoc, pure_bind,
    ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, eval_coins', PMF.map_bind,
    PMF.pure_map]
  simp only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  refine congrArg _ (funext fun c1 => ?_)
  refine congrArg _ (funext fun c2 => ?_)
  refine congrArg _ (funext fun c3 => ?_)
  refine congrArg _ (funext fun c4 => ?_)
  refine congrArg _ (funext fun c5 => ?_)
  refine congrArg _ (funext fun c6 => ?_)
  refine congrArg _ (funext fun c7 => ?_)
  refine congrArg PMF.pure ?_
  show unchunk 1 (bitsToNats _) = _
  rw [unchunk_one_bitsToNats, encodeTuple_cons, encodeTuple_nil, List.append_nil]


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

/-- **The law of `Sim`.** -/
theorem sim_law (D : Dims) (hN : envG S κ "N" = D.N) (hK : envG S κ "K" = D.K)
    (hb : envG S κ "b" = D.b) (hmb : envG S κ "mb" = D.mb) (x : List Bool) :
    (⟨explutCircuit S, "Sim", κ⟩ : Program).run x =
      (ctUU D κ (Samplers.unifRingLaw D)).map fun c => encodeTuple [ctWord D c] := by
  rw [run_sim S κ hN hK x]
  simp only [sampleCoefs_unif, ← List.flatMap_append]
  refine (chain7 (coins_law D _ _ (by ring)) (coins_law D _ _ (by ring)) (coins_law D _ _ (by ring))
    (coins_law D _ _ (by ring)) (coins_law D _ _ (by ring)) (coins_law D _ _ (by ring))
    (coins_law D _ _ (by ring))
    (fun l₁ l₂ l₃ l₄ l₅ l₆ l₇ =>
      encodeTuple [unchunk D.K ((l₁ ++ l₂ ++ l₇ ++ l₄ ++ l₆ ++ l₅ ++ l₃).flatMap (coefsOf D))])).trans ?_
  symm
  have h1 := law_b D (Samplers.unifRingLaw D) (envG S κ "BC") (by rw [env_BC, hmb, hK])
  have h2 := law_h D (Samplers.unifRingLaw D) (envG S κ "J2" * envG S κ "C2") (by rw [env_J2, env_C2, hb, hK])
  have h3 := lawL_one (Samplers.unifRingLaw D)
  have h4 := law_rows D (Samplers.unifRingLaw D) (Enum.fin κ) (κ * envG S κ "C2") (by simp [Enum.fin, env_C2, hK])
  have h5 := law_row D (Samplers.unifRingLaw D) (envG S κ "C2") (by rw [env_C2, hK])
  have h6 := law_digs D (Samplers.unifRingLaw D) (Enum.fin κ) (κ * envG S κ "CD") (by simp [Enum.fin, env_CD, hK])
  have h7 := law_digs D (Samplers.unifRingLaw D) (Enum.fin (setting D).b) (envG S κ "b" * envG S κ "CD")
    (by simp [Enum.fin, env_CD, hK, hb])
  rw [← chain7 h1 h2 h3 h4 h5 h6 h7]
  simp only [ctUU, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rfl

/-- **`Sim` meets its specification.** -/
theorem simSpec : SimSpec := fun κ x =>
  sim_law Sw κ (Dk κ) (envD_N Sw κ) (envD_K Sw κ) (envD_b Sw κ) (envD_mb Sw κ) x

end AdvancedCryptography.ExpLUT.Arch
