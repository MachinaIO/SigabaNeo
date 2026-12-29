import PE.ExpLUT.RunSim

noncomputable section

noncomputable section

/-!
# The run of `setup`: its nodes

The body of `setup` (checked against the circuit by `rfl`) and one lemma per node: each node, run on
a store whose buffers it touches have known contents, draws its coins and writes its meaning.
-/

set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit Cslib Cslib.Probability Dim SigabaNeo.Lattices

/-- The body of `setup`. -/
def setupBody : Node := .seq [
  .call ⟨SampleU, SampleU.tm⟩ ["mb", "N", "K"] [] [{ buf := "mpk" }],
  .call ⟨SampleBit, SampleBit.tm⟩ ["Tn", "N", "K"] [] [{ buf := "tr" }],
  .call ⟨SampleU, SampleU.tm⟩ ["BC", "N", "K"] [] [{ buf := "mpk", idx := { base := .mul "BC" "N" } }],
  .call ⟨SampleU, SampleU.tm⟩ [.mul "J2" "M4", "N", "K"] []
    [{ buf := "mpk", idx := { base := .mul "oH" "N" } }],
  .call ⟨SampleU, SampleU.tm⟩ [.mul .kappa "C2", "N", "K"] []
    [{ buf := "mpk", idx := { base := .mul "oa" "N" } }],
  .call ⟨SampleU, SampleU.tm⟩ ["M4", "N", "K"] [] [{ buf := "mpk", idx := { base := .mul "oA0" "N" } }],
  .call ⟨SampleU, SampleU.tm⟩ [.mul .kappa "AD", "N", "K"] []
    [{ buf := "mpk", idx := { base := .mul "oAin" "N" } }],
  .call ⟨SampleU, SampleU.tm⟩ [.mul "b" "AD", "N", "K"] []
    [{ buf := "mpk", idx := { base := .mul "oAaut" "N" } }],
  .call ⟨SampleU, SampleU.tm⟩ [2, "N", "K"] [] [{ buf := "mpk", idx := { base := .mul "od" "N" } }],
  .call ⟨MonoMul, MonoMul.tm⟩ ["N", "K", 1, 0] [{ buf := "zbit" }] [{ buf := "one" }],
  .copy { buf := "e10", idx := { base := 0 } } { buf := "one", idx := { base := 0 } } "N",
  .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "one" }, { buf := "e10" }] [{ buf := "g0" }],
  .call ⟨VecMat, VecMat.tm⟩ ["mb", "K", "N", "K"] [{ buf := "mpk" }, { buf := "tr" }]
    [{ buf := "x1" }],
  .call ⟨RSub, RSub.tm⟩ ["K", "N", "K"] [{ buf := "g0" }, { buf := "x1" }]
    [{ buf := "mpk", idx := { base := .mul "mb" "N" } }],
  .call ⟨Unpack, Unpack.tm⟩ [.mul "P" "N", "K"] [{ buf := "mpk" }] [{ buf := "wM" }],
  .call ⟨Unpack, Unpack.tm⟩ [.mul "Tn" "N", "K"] [{ buf := "tr" }]
    [{ buf := "wM", idx := { base := "Lmpk" } }],
  .call ⟨Frame, Frame.tm⟩ ["Lmpk"] [{ buf := "wM" }] [{ buf := "sout" }],
  .call ⟨Frame, Frame.tm⟩ ["Lmsk"] [{ buf := "wM" }]
    [{ buf := "sout", idx := { base := .add (.mul 2 "Lmpk") 1 } }]]

/-- The algorithm `setup`. -/
def setupAlg : Algorithm := ⟨"setup", ["sin"], ["sout"], setupBody⟩

variable (S κ : ℕ)

theorem algorithm?_setup : (explutCircuit S).algorithm? "setup" = some setupAlg := rfl
theorem body_setup : (explutCircuit S).body setupAlg = setupBody := rfl
theorem buffer?_mpk : (explutCircuit S).buffer? "mpk" = some ⟨"mpk", .mul "P" "N", "K"⟩ := rfl
theorem buffer?_tr : (explutCircuit S).buffer? "tr" = some ⟨"tr", .mul "Tn" "N", "K"⟩ := rfl
theorem buffer?_one : (explutCircuit S).buffer? "one" = some ⟨"one", "N", "K"⟩ := rfl
theorem buffer?_e10 : (explutCircuit S).buffer? "e10" = some ⟨"e10", .mul 2 "N", "K"⟩ := rfl
theorem buffer?_g0 : (explutCircuit S).buffer? "g0" = some ⟨"g0", .mul "C2" "N", "K"⟩ := rfl
theorem buffer?_x1 : (explutCircuit S).buffer? "x1" = some ⟨"x1", .mul "C2" "N", "K"⟩ := rfl
theorem buffer?_zbit : (explutCircuit S).buffer? "zbit" = some ⟨"zbit", 1, 1⟩ := rfl
theorem buffer?_wM : (explutCircuit S).buffer? "wM" = some ⟨"wM", "Lmsk", 1⟩ := rfl
theorem buffer?_sout : (explutCircuit S).buffer? "sout" =
    some ⟨"sout", .add (.add (.mul 2 "Lmpk") (.mul 2 "Lmsk")) 2, 1⟩ := rfl

@[simp] theorem size_eval_zero (env : String → ℕ) : (0 : Size).eval κ env = 0 := rfl
@[simp] theorem size_eval_one (env : String → ℕ) : (1 : Size).eval κ env = 1 := rfl
@[simp] theorem size_eval_two (env : String → ℕ) : (2 : Size).eval κ env = 2 := rfl

/-- Evaluation of sizes, as propositional rewrites (no definitional unfolding at the use site). -/
theorem sev_var (env : String → ℕ) (x : String) : (Size.var x).eval κ env = env x := by
  simp only [Size.eval]
theorem sev_mul (env : String → ℕ) (a b : Size) :
    (Size.mul a b).eval κ env = a.eval κ env * b.eval κ env := by simp only [Size.eval]
theorem sev_add (env : String → ℕ) (a b : Size) :
    (Size.add a b).eval κ env = a.eval κ env + b.eval κ env := by simp only [Size.eval]
theorem sev_kappa (env : String → ℕ) : Size.kappa.eval κ env = κ := by simp only [Size.eval]

/-! ### Elements of ring elements -/

@[simp] theorem length_rcoefs (N K : ℕ) (a : RR N K) : (rcoefs N K a).length = N := by
  simp [rcoefs]

theorem rcoefs_lt (N K : ℕ) (a : RR N K) : ∀ y ∈ rcoefs N K a, y < 2 ^ K := by
  intro y hy
  simp only [rcoefs, List.mem_ofFn] at hy
  obtain ⟨i, rfl⟩ := hy
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

@[simp] theorem length_rlist (N K n : ℕ) (f : ℕ → RR N K) : (rlist N K n f).length = n * N := by
  simp [rlist, List.length_flatMap, Nat.mul_comm]

theorem rlist_lt (N K n : ℕ) (f : ℕ → RR N K) : ∀ y ∈ rlist N K n f, y < 2 ^ K := by
  intro y hy
  simp only [rlist, List.mem_flatMap] at hy
  obtain ⟨r, -, hr⟩ := hy
  exact rcoefs_lt N K _ y hr

theorem lookup_put_map (s : Store) (b : String) (a : Array ℕ) :
    (s.put b a).lookup b = (s.lookup b).map fun _ => a := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨c, v⟩ := p
    by_cases hc : c = b
    · subst hc; simp [Store.put]
    · have hb : (b == c) = false := by simp [Ne.symm hc]
      simp only [Store.put, List.map_cons, hc, ite_false, List.lookup, hb] at ih ⊢
      exact ih

/-- Writing a block at the start. -/
theorem wr_head {L Z Q ys : List ℕ} (hL : L = Z ++ Q) (hz : Z.length = ys.length) :
    wr L.toArray 0 ys = (ys ++ Q).toArray := by
  have := wr_mid' (L := L) (P := []) (Z := Z) (Q := Q) (ys := ys) (i := 0) (by rw [hL]; rfl) rfl hz
  rw [this, List.nil_append]

theorem bitsToNats_append (a b : List Bool) :
    bitsToNats (a ++ b) = bitsToNats a ++ bitsToNats b := List.map_append

theorem forall_lt_append {A C : List ℕ} {B : ℕ} (hA : ∀ x ∈ A, x < B) (hC : ∀ x ∈ C, x < B) :
    ∀ x ∈ A ++ C, x < B := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hA x h
  · exact hC x h

theorem forall_lt_replicate {n B : ℕ} (hB : 0 < B) : ∀ x ∈ List.replicate n 0, x < B := by
  intro x hx
  rw [(List.mem_replicate.mp hx).2]
  exact hB

theorem lt_of_mem_take_drop {L : List ℕ} {B i c : ℕ} (h : ∀ x ∈ L, x < B) :
    ∀ x ∈ (L.drop i).take c, x < B :=
  fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

/-! ### The nodes -/

section Nodes

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (H : Handler m) (hH0 : H.coins 0 = pure [])

/-- `SampleU` into a buffer of width `K`. -/
theorem run_sampleU_at (buf : String) (len : Size) (hbuf : (explutCircuit S).buffer? buf = some ⟨buf, len, "K"⟩)
    (n off : Size) {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} {a : Array ℕ} (ha : s.lookup buf = some a)
    (hb : off.eval κ (envG S κ) + n.eval κ (envG S κ) * N ≤ a.size) :
    Node.run (explutCircuit S) κ H (.call ⟨SampleU, SampleU.tm⟩ [n, "N", "K"] []
        [{ buf := buf, idx := { base := off } }]) (envG S κ) s =
      H.coins (n.eval κ (envG S κ) * N * K) >>= fun cs =>
        pure (s.put buf (wr a (off.eval κ (envG S κ))
          (sampleCoefs N K (n.eval κ (envG S κ)) K (uCoef K) cs))) := by
  have hpv : pvOf κ (envG S κ) [n, "N", "K"] = [n.eval κ (envG S κ), N, K] := by
    simp [pvOf, Size.eval, hN, hK]
  have := run_call_0_1 (explutCircuit S) κ H (op := ⟨SampleU, SampleU.tm⟩) (ps := [n, "N", "K"])
    (r := { buf := buf, idx := { base := off } }) (s := s) (env := envG S κ)
    (Y := fun cs => sampleCoefs N K (n.eval κ (envG S κ)) K (uCoef K) cs) (a := a)
    (b := ⟨buf, len, "K"⟩) rfl rfl rfl
    (fun cs => by rw [hpv]; rfl) ha hbuf
    (fun cs => by simp only [length_sampleCoefs, Index.eval, List.map_nil, List.sum_nil,
      Nat.add_zero]; exact hb)
    (fun cs y hy => by simpa [Size.eval, hK] using sampleCoefs_lt _ _ _ _ _ cs y hy)
  have hr : SampleU.randAt (pvOf κ (envG S κ) [n, "N", "K"]) = n.eval κ (envG S κ) * N * K := by
    rw [hpv]; rfl
  simp only [Index.eval, List.map_nil, List.sum_nil, Nat.add_zero] at this
  rw [this, hr]

/-- `SampleBit` of the trapdoor. -/
theorem run_sampleBit {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} {a : Array ℕ} (ha : s.lookup "tr" = some a)
    (hb : envG S κ "Tn" * N ≤ a.size) :
    Node.run (explutCircuit S) κ H (.call ⟨SampleBit, SampleBit.tm⟩ ["Tn", "N", "K"] []
        [{ buf := "tr" }]) (envG S κ) s =
      H.coins (envG S κ "Tn") >>= fun cs =>
        pure (s.put "tr" (wr a 0 (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit cs r)))) := by
  have hpv : pvOf κ (envG S κ) ["Tn", "N", "K"] = [envG S κ "Tn", N, K] := by
    simp [pvOf, Size.eval, hN, hK]
  have := run_call_0_1 (explutCircuit S) κ H (op := ⟨SampleBit, SampleBit.tm⟩)
    (ps := ["Tn", "N", "K"]) (r := { buf := "tr" }) (s := s) (env := envG S κ)
    (Y := fun cs => rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit cs r)) (a := a)
    (b := ⟨"tr", .mul "Tn" "N", "K"⟩) rfl rfl rfl
    (fun cs => by rw [hpv]; rfl) ha (buffer?_tr S)
    (fun cs => by simp only [length_rlist, Index.eval, List.map_nil, List.sum_nil,
      Nat.add_zero, Size.eval]; omega)
    (fun cs y hy => by simpa [Size.eval, hK] using rlist_lt _ _ _ _ y hy)
  have hr : SampleBit.randAt (pvOf κ (envG S κ) ["Tn", "N", "K"]) = envG S κ "Tn" := by
    rw [hpv]; rfl
  simp only [Index.eval, List.map_nil, List.sum_nil, Nat.add_zero, Size.eval] at this
  rw [this, hr]

include hH0 in
/-- `MonoMul` of the zero bit: the ring element `1`. -/
theorem run_monoMul {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} {a : Array ℕ} (hz : s.lookup "zbit" = some #[0]) (ha : s.lookup "one" = some a)
    (hb : N ≤ a.size) :
    Node.run (explutCircuit S) κ H (.call ⟨MonoMul, MonoMul.tm⟩ ["N", "K", 1, 0] [{ buf := "zbit" }]
        [{ buf := "one" }]) (envG S κ) s =
      pure (s.put "one" (wr a 0 (rcoefs N K 1))) := by
  have hpv : pvOf κ (envG S κ) ["N", "K", 1, 0] = [N, K, 1, 0] := by
    simp [pvOf, Size.eval, hN, hK]
  have hread : ((#[0] : Array ℕ).toList.drop (({ buf := "zbit" } : Ref).idx.eval κ (envG S κ))).take
      ((pt "x" 1 "E").count.eval 0 (MonoMul.env (pvOf κ (envG S κ) ["N", "K", 1, 0]))) = [0] := by
    rw [hpv]; rfl
  have := run_call_1_1 (explutCircuit S) κ H (op := ⟨MonoMul, MonoMul.tm⟩) (ps := ["N", "K", 1, 0])
    (r0 := { buf := "zbit" }) (r := { buf := "one" }) (s := s) (env := envG S κ)
    (p0 := pt "x" 1 "E") (Y := fun _ => rcoefs N K 1) (a0 := #[0]) (a := a)
    (b := ⟨"one", "N", "K"⟩) rfl rfl hz
    (by rw [hpv]; rfl)
    (by rw [hread]; intro x hx; simp at hx; subst hx; positivity) rfl
    (fun cs => by
      rw [hread, hpv]
      show [rcoefs N K (monoX N ^ (0 * elem [[0]] 0))] = [rcoefs N K 1]
      rw [Nat.zero_mul]
      rfl) ha (buffer?_one S)
    (fun cs => by simp only [Index.eval, List.map_nil, List.sum_nil, Nat.add_zero, length_rcoefs,
      Size.eval]; omega)
    (fun cs y hy => by simpa [Size.eval, hK] using rcoefs_lt _ _ _ y hy)
  have hr : MonoMul.randAt (pvOf κ (envG S κ) ["N", "K", 1, 0]) = 0 := by rw [hpv]; rfl
  rw [this, hr]
  simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hH0, pure_bind,
    LawfulFailure.pure_eq]

/-- The copy of `1` into `e10`. -/
theorem run_copyE10 {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} {a0 a : Array ℕ} (h0 : s.lookup "one" = some a0) (ha : s.lookup "e10" = some a)
    (hs0 : N ≤ a0.size) (hs : N ≤ a.size) (hw : ∀ x ∈ a0.toList, x < 2 ^ K) :
    (Node.run (explutCircuit S) κ H
        (.copy { buf := "e10", idx := { base := 0 } } { buf := "one", idx := { base := 0 } } "N")
        (envG S κ) s : m Store) =
      pure (s.put "e10" (wr a 0 (a0.toList.take N))) := by
  have := run_copy (explutCircuit S) κ H (d := { buf := "e10", idx := { base := 0 } })
    (src := { buf := "one", idx := { base := 0 } }) (c := "N") (s := s) (env := envG S κ)
    (a0 := a0) (a := a) (b := ⟨"e10", .mul 2 "N", "K"⟩) h0
    (by simp [Index.eval, Size.eval, hN, hs0]) ha (buffer?_e10 S)
    (by simp [Index.eval, Size.eval, hN, hs])
    (by
      simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, List.drop_zero, hK]
      exact fun x hx => hw x (List.mem_of_mem_take hx))
  simpa [Index.eval, Size.eval, hN] using this

include hH0 in
/-- `ScaleG⟨1⟩` of `1` and `e10`: the gadget row. -/
theorem run_scaleG {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} {u x a : Array ℕ} (hu : s.lookup "one" = some u) (hx : s.lookup "e10" = some x)
    (ha : s.lookup "g0" = some a) (hsu : u.size = N) (hsx : x.size = 2 * N)
    (hwu : ∀ y ∈ u.toList, y < 2 ^ K) (hwx : ∀ y ∈ x.toList, y < 2 ^ K)
    (hsa : envG S κ "C2" * N ≤ a.size) :
    Node.run (explutCircuit S) κ H (.call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"]
        [{ buf := "one" }, { buf := "e10" }] [{ buf := "g0" }]) (envG S κ) s =
      pure (s.put "g0" (wr a 0 (rlist N K (1 * (2 * K)) fun q =>
        relems N K u.toList (q / (2 * K)) * relems N K x.toList (q % (2 * K) / K) *
          gad N K (q % K)))) := by
  have hpv : pvOf κ (envG S κ) [1, "N", "K"] = [1, N, K] := by
    simp [pvOf, Size.eval, hN, hK]
  have hc0 : (pt "u" (.mul "m" "N") "K").count.eval 0
      (ScaleG.env (pvOf κ (envG S κ) [1, "N", "K"])) = 1 * N := by rw [hpv]; rfl
  have hc1 : (pt "x" (.mul 2 "N") "K").count.eval 0
      (ScaleG.env (pvOf κ (envG S κ) [1, "N", "K"])) = 2 * N := by rw [hpv]; rfl
  have hr0 : (u.toList.drop (({ buf := "one" } : Ref).idx.eval κ (envG S κ))).take
      ((pt "u" (.mul "m" "N") "K").count.eval 0 (ScaleG.env (pvOf κ (envG S κ) [1, "N", "K"]))) =
      u.toList := by
    rw [hc0]
    simp only [Index.eval, List.map_nil, List.sum_nil, Nat.add_zero, Size.eval, List.drop_zero]
    exact List.take_of_length_le (by simp [hsu])
  have hr1 : (x.toList.drop (({ buf := "e10" } : Ref).idx.eval κ (envG S κ))).take
      ((pt "x" (.mul 2 "N") "K").count.eval 0 (ScaleG.env (pvOf κ (envG S κ) [1, "N", "K"]))) =
      x.toList := by
    rw [hc1]
    simp only [Index.eval, List.map_nil, List.sum_nil, Nat.add_zero, Size.eval, List.drop_zero]
    exact List.take_of_length_le (by simp [hsx])
  have hC2 : envG S κ "C2" = 2 * K := by rw [env_C2, hK]
  have := run_call_2_1 (explutCircuit S) κ H (op := ⟨ScaleG, ScaleG.tm⟩) (ps := [1, "N", "K"])
    (r0 := { buf := "one" }) (r1 := { buf := "e10" }) (r := { buf := "g0" }) (s := s)
    (env := envG S κ) (p0 := pt "u" (.mul "m" "N") "K") (p1 := pt "x" (.mul 2 "N") "K")
    (Y := fun _ => rlist N K (1 * (2 * K)) fun q =>
        relems N K u.toList (q / (2 * K)) * relems N K x.toList (q % (2 * K) / K) *
          gad N K (q % K))
    (a0 := u) (a1 := x) (a := a) (b := ⟨"g0", .mul "C2" "N", "K"⟩) rfl rfl
    hu (by rw [hc0]; simp [Index.eval, hsu])
    (by rw [hr0, hpv]; exact hwu)
    hx (by rw [hc1]; simp [Index.eval, hsx])
    (by rw [hr1, hpv]; exact hwx) rfl
    (fun cs => by rw [hr0, hr1, hpv]; rfl) ha (buffer?_g0 S)
    (fun cs => by simp only [length_rlist, Index.eval, List.map_nil, List.sum_nil, Nat.add_zero,
      Size.eval] at hsa ⊢; rw [hC2] at hsa; linarith)
    (fun cs y hy => by simpa [Size.eval, hK] using rlist_lt _ _ _ _ y hy)
  have hr : ScaleG.randAt (pvOf κ (envG S κ) [1, "N", "K"]) = 0 := by rw [hpv]; rfl
  rw [this, hr]
  simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hH0, pure_bind,
    LawfulFailure.pure_eq]

include hH0 in
/-- `VecMat⟨m̄, K⟩` of `Ā` and `T`. -/
theorem run_vecMat {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} {u v a : Array ℕ} (hu : s.lookup "mpk" = some u) (hv : s.lookup "tr" = some v)
    (ha : s.lookup "x1" = some a) (hsu : envG S κ "mb" * N ≤ u.size)
    (hsv : envG S κ "mb" * K * N ≤ v.size)
    (hwu : ∀ y ∈ u.toList, y < 2 ^ K) (hwv : ∀ y ∈ v.toList, y < 2 ^ K)
    (hsa : K * N ≤ a.size) :
    Node.run (explutCircuit S) κ H (.call ⟨VecMat, VecMat.tm⟩ ["mb", "K", "N", "K"]
        [{ buf := "mpk" }, { buf := "tr" }] [{ buf := "x1" }]) (envG S κ) s =
      pure (s.put "x1" (wr a 0 (rlist N K K fun c => ∑ i ∈ Finset.range (envG S κ "mb"),
        relems N K (u.toList.take (envG S κ "mb" * N)) i *
          relems N K (v.toList.take (envG S κ "mb" * K * N)) (i * K + c)))) := by
  have hpv : pvOf κ (envG S κ) ["mb", "K", "N", "K"] = [envG S κ "mb", K, N, K] := by
    simp [pvOf, Size.eval, hN, hK]
  have hc0 : (pt "x" (.mul "m" "N") "K").count.eval 0
      (VecMat.env (pvOf κ (envG S κ) ["mb", "K", "N", "K"])) = envG S κ "mb" * N := by
    rw [hpv]; rfl
  have hc1 : (pt "M" (.mul (.mul "m" "n") "N") "K").count.eval 0
      (VecMat.env (pvOf κ (envG S κ) ["mb", "K", "N", "K"])) = envG S κ "mb" * K * N := by
    rw [hpv]; rfl
  have hr0 : (u.toList.drop (({ buf := "mpk" } : Ref).idx.eval κ (envG S κ))).take
      ((pt "x" (.mul "m" "N") "K").count.eval 0
        (VecMat.env (pvOf κ (envG S κ) ["mb", "K", "N", "K"]))) =
      u.toList.take (envG S κ "mb" * N) := by
    rw [hc0]; simp [Index.eval]
  have hr1 : (v.toList.drop (({ buf := "tr" } : Ref).idx.eval κ (envG S κ))).take
      ((pt "M" (.mul (.mul "m" "n") "N") "K").count.eval 0
        (VecMat.env (pvOf κ (envG S κ) ["mb", "K", "N", "K"]))) =
      v.toList.take (envG S κ "mb" * K * N) := by
    rw [hc1]; simp [Index.eval]
  have := run_call_2_1 (explutCircuit S) κ H (op := ⟨VecMat, VecMat.tm⟩) (ps := ["mb", "K", "N", "K"])
    (r0 := { buf := "mpk" }) (r1 := { buf := "tr" }) (r := { buf := "x1" }) (s := s)
    (env := envG S κ) (p0 := pt "x" (.mul "m" "N") "K") (p1 := pt "M" (.mul (.mul "m" "n") "N") "K")
    (Y := fun _ => rlist N K K fun c => ∑ i ∈ Finset.range (envG S κ "mb"),
        relems N K (u.toList.take (envG S κ "mb" * N)) i *
          relems N K (v.toList.take (envG S κ "mb" * K * N)) (i * K + c))
    (a0 := u) (a1 := v) (a := a) (b := ⟨"x1", .mul "C2" "N", "K"⟩) rfl rfl
    hu (by rw [hc0]; simpa [Index.eval] using hsu)
    (by rw [hr0, hpv]; exact fun y hy => hwu y (List.mem_of_mem_take hy))
    hv (by rw [hc1]; simpa [Index.eval] using hsv)
    (by rw [hr1, hpv]; exact fun y hy => hwv y (List.mem_of_mem_take hy)) rfl
    (fun cs => by rw [hr0, hr1, hpv]; rfl) ha (buffer?_x1 S)
    (fun cs => by simpa [Index.eval] using hsa)
    (fun cs y hy => by simpa [Size.eval, hK] using rlist_lt _ _ _ _ y hy)
  have hr : VecMat.randAt (pvOf κ (envG S κ) ["mb", "K", "N", "K"]) = 0 := by rw [hpv]; rfl
  rw [this, hr]
  simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hH0, pure_bind,
    LawfulFailure.pure_eq]

include hH0 in
/-- `RSub⟨K⟩` of the gadget row and `Ā T`, into `B⁽¹⁾`. -/
theorem run_rsub {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} {g x a : Array ℕ} (hg : s.lookup "g0" = some g) (hx : s.lookup "x1" = some x)
    (ha : s.lookup "mpk" = some a) (hsg : K * N ≤ g.size) (hsx : K * N ≤ x.size)
    (hwg : ∀ y ∈ g.toList, y < 2 ^ K) (hwx : ∀ y ∈ x.toList, y < 2 ^ K)
    (hsa : envG S κ "mb" * N + K * N ≤ a.size) :
    Node.run (explutCircuit S) κ H (.call ⟨RSub, RSub.tm⟩ ["K", "N", "K"]
        [{ buf := "g0" }, { buf := "x1" }] [{ buf := "mpk", idx := { base := .mul "mb" "N" } }])
        (envG S κ) s =
      pure (s.put "mpk" (wr a (envG S κ "mb" * N) (rlist N K K fun r =>
        relems N K (g.toList.take (K * N)) r - relems N K (x.toList.take (K * N)) r))) := by
  have hpv : pvOf κ (envG S κ) ["K", "N", "K"] = [K, N, K] := by
    simp [pvOf, Size.eval, hN, hK]
  have hc0 : (pt "x" (.mul "n" "N") "K").count.eval 0
      (RSub.env (pvOf κ (envG S κ) ["K", "N", "K"])) = K * N := by rw [hpv]; rfl
  have hc1 : (pt "y" (.mul "n" "N") "K").count.eval 0
      (RSub.env (pvOf κ (envG S κ) ["K", "N", "K"])) = K * N := by rw [hpv]; rfl
  have hr0 : (g.toList.drop (({ buf := "g0" } : Ref).idx.eval κ (envG S κ))).take
      ((pt "x" (.mul "n" "N") "K").count.eval 0 (RSub.env (pvOf κ (envG S κ) ["K", "N", "K"]))) =
      g.toList.take (K * N) := by
    rw [hc0]; simp [Index.eval]
  have hr1 : (x.toList.drop (({ buf := "x1" } : Ref).idx.eval κ (envG S κ))).take
      ((pt "y" (.mul "n" "N") "K").count.eval 0 (RSub.env (pvOf κ (envG S κ) ["K", "N", "K"]))) =
      x.toList.take (K * N) := by
    rw [hc1]; simp [Index.eval]
  have := run_call_2_1 (explutCircuit S) κ H (op := ⟨RSub, RSub.tm⟩) (ps := ["K", "N", "K"])
    (r0 := { buf := "g0" }) (r1 := { buf := "x1" })
    (r := { buf := "mpk", idx := { base := .mul "mb" "N" } }) (s := s)
    (env := envG S κ) (p0 := pt "x" (.mul "n" "N") "K") (p1 := pt "y" (.mul "n" "N") "K")
    (Y := fun _ => rlist N K K fun r =>
        relems N K (g.toList.take (K * N)) r - relems N K (x.toList.take (K * N)) r)
    (a0 := g) (a1 := x) (a := a) (b := ⟨"mpk", .mul "P" "N", "K"⟩) rfl rfl
    hg (by rw [hc0]; simpa [Index.eval] using hsg)
    (by rw [hr0, hpv]; exact fun y hy => hwg y (List.mem_of_mem_take hy))
    hx (by rw [hc1]; simpa [Index.eval] using hsx)
    (by rw [hr1, hpv]; exact fun y hy => hwx y (List.mem_of_mem_take hy)) rfl
    (fun cs => by rw [hr0, hr1, hpv]; rfl) ha (buffer?_mpk S)
    (fun cs => by simpa [Index.eval, Size.eval, hN] using hsa)
    (fun cs y hy => by simpa [Size.eval, hK] using rlist_lt _ _ _ _ y hy)
  have hr : RSub.randAt (pvOf κ (envG S κ) ["K", "N", "K"]) = 0 := by rw [hpv]; rfl
  rw [this, hr]
  simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hH0, pure_bind,
    LawfulFailure.pure_eq, hN]

include hH0 in
/-- `Unpack⟨n, K⟩` of a buffer of width `K` into a buffer of width `1`. -/
theorem run_unpack_at (src dst : String) (ls ld : Size)
    (hs : (explutCircuit S).buffer? src = some ⟨src, ls, "K"⟩)
    (hd : (explutCircuit S).buffer? dst = some ⟨dst, ld, 1⟩) (n off : Size) {K : ℕ}
    (hK : envG S κ "K" = K) {s : Store} {u a : Array ℕ} (hu : s.lookup src = some u)
    (ha : s.lookup dst = some a) (hsu : n.eval κ (envG S κ) ≤ u.size)
    (hwu : ∀ y ∈ u.toList, y < 2 ^ K)
    (hsa : off.eval κ (envG S κ) + n.eval κ (envG S κ) * K ≤ a.size) :
    Node.run (explutCircuit S) κ H (.call ⟨Unpack, Unpack.tm⟩ [n, "K"] [{ buf := src }]
        [{ buf := dst, idx := { base := off } }]) (envG S κ) s =
      pure (s.put dst (wr a (off.eval κ (envG S κ)) (fit (n.eval κ (envG S κ) * K)
        (bitsToNats (unchunk K (u.toList.take (n.eval κ (envG S κ)))))))) := by
  have hpv : pvOf κ (envG S κ) [n, "K"] = [n.eval κ (envG S κ), K] := by
    simp [pvOf, Size.eval, hK]
  have hc : (pt "y" "n" "w").count.eval 0 (Unpack.env (pvOf κ (envG S κ) [n, "K"])) =
      n.eval κ (envG S κ) := by rw [hpv]; rfl
  have hwd : (pt "y" "n" "w").width.eval 0 (Unpack.env (pvOf κ (envG S κ) [n, "K"])) = K := by
    rw [hpv]; rfl
  have hread : (u.toList.drop (({ buf := src } : Ref).idx.eval κ (envG S κ))).take
      ((pt "y" "n" "w").count.eval 0 (Unpack.env (pvOf κ (envG S κ) [n, "K"]))) =
      u.toList.take (n.eval κ (envG S κ)) := by
    rw [hc]; simp [Index.eval]
  have := run_call_1_1 (explutCircuit S) κ H (op := ⟨Unpack, Unpack.tm⟩) (ps := [n, "K"])
    (r0 := { buf := src }) (r := { buf := dst, idx := { base := off } }) (s := s) (env := envG S κ)
    (p0 := pt "y" "n" "w")
    (Y := fun _ => fit (n.eval κ (envG S κ) * K)
      (bitsToNats (unchunk K (u.toList.take (n.eval κ (envG S κ))))))
    (a0 := u) (a := a) (b := ⟨dst, ld, 1⟩) rfl rfl hu
    (by rw [hc]; simpa [Index.eval] using hsu)
    (by rw [hread, hwd]; exact fun y hy => hwu y (List.mem_of_mem_take hy)) rfl
    (fun cs => by rw [hread, hpv]; rfl) ha hd
    (fun cs => by simpa [Index.eval] using hsa)
    (fun cs y hy => by
      simp only [Size.eval]
      exact all_fit (by norm_num) (fun x hx => by simpa using lt_of_mem_bitsToNats hx) y hy)
  have hr : Unpack.randAt (pvOf κ (envG S κ) [n, "K"]) = 0 := by rw [hpv]; rfl
  rw [this, hr]
  simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hH0, pure_bind,
    LawfulFailure.pure_eq]

include hH0 in
/-- `Frame⟨n⟩` of a buffer of width `1` into a buffer of width `1`. -/
theorem run_frame_at (src dst : String) (ls ld : Size)
    (hs : (explutCircuit S).buffer? src = some ⟨src, ls, 1⟩)
    (hd : (explutCircuit S).buffer? dst = some ⟨dst, ld, 1⟩) (n off : Size)
    {s : Store} {u a : Array ℕ} (hu : s.lookup src = some u)
    (ha : s.lookup dst = some a) (hsu : n.eval κ (envG S κ) ≤ u.size)
    (hwu : ∀ y ∈ u.toList, y < 2)
    (hsa : off.eval κ (envG S κ) + (2 * n.eval κ (envG S κ) + 1) ≤ a.size) :
    Node.run (explutCircuit S) κ H (.call ⟨Frame, Frame.tm⟩ [n] [{ buf := src }]
        [{ buf := dst, idx := { base := off } }]) (envG S κ) s =
      pure (s.put dst (wr a (off.eval κ (envG S κ)) (bitsToNats (frameBits (natsToBits
        (fit (n.eval κ (envG S κ)) (u.toList.take (n.eval κ (envG S κ))))))))) := by
  have hpv : pvOf κ (envG S κ) [n] = [n.eval κ (envG S κ)] := by simp [pvOf]
  have hc : (pt "x" "n" 1).count.eval 0 (Frame.env (pvOf κ (envG S κ) [n])) =
      n.eval κ (envG S κ) := by rw [hpv]; rfl
  have hwd : (pt "x" "n" 1).width.eval 0 (Frame.env (pvOf κ (envG S κ) [n])) = 1 := by
    rw [hpv]; rfl
  have hread : (u.toList.drop (({ buf := src } : Ref).idx.eval κ (envG S κ))).take
      ((pt "x" "n" 1).count.eval 0 (Frame.env (pvOf κ (envG S κ) [n]))) =
      u.toList.take (n.eval κ (envG S κ)) := by
    rw [hc]; simp [Index.eval]
  have := run_call_1_1 (explutCircuit S) κ H (op := ⟨Frame, Frame.tm⟩) (ps := [n])
    (r0 := { buf := src }) (r := { buf := dst, idx := { base := off } }) (s := s) (env := envG S κ)
    (p0 := pt "x" "n" 1)
    (Y := fun _ => bitsToNats (frameBits (natsToBits
        (fit (n.eval κ (envG S κ)) (u.toList.take (n.eval κ (envG S κ)))))))
    (a0 := u) (a := a) (b := ⟨dst, ld, 1⟩) rfl rfl hu
    (by rw [hc]; simpa [Index.eval] using hsu)
    (by rw [hread, hwd]; exact fun y hy => by simpa using hwu y (List.mem_of_mem_take hy)) rfl
    (fun cs => by rw [hread, hpv]; rfl) ha hd
    (fun cs => by simpa [Index.eval] using hsa)
    (fun cs y hy => by simpa [Size.eval] using lt_of_mem_bitsToNats hy)
  have hr : Frame.randAt (pvOf κ (envG S κ) [n]) = 0 := by rw [hpv]; rfl
  rw [this, hr]
  simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hH0, pure_bind,
    LawfulFailure.pure_eq]

end Nodes

/-! ### The body -/

/-- The gadget row `g0`: `ScaleG⟨1⟩` of `1` and `e10 = (1, 0)`. -/
noncomputable def gRow (N K : ℕ) : List ℕ :=
  rlist N K (1 * (2 * K)) fun q =>
    relems N K (rcoefs N K 1) (q / (2 * K)) * relems N K (rcoefs N K 1 ++ List.replicate N 0)
      (q % (2 * K) / K) * gad N K (q % K)

/-- `x1 = Ā T`. -/
noncomputable def x1Of (N K mb : ℕ) (A T : List ℕ) : List ℕ :=
  rlist N K K fun c => ∑ i ∈ Finset.range mb, relems N K A i * relems N K T (i * K + c)

/-- The last `K` entries of `B⁽¹⁾`: `g − Ā T`. -/
noncomputable def bRest (N K mb : ℕ) (A T : List ℕ) : List ℕ :=
  rlist N K K fun r => relems N K ((gRow N K).take (K * N)) r - relems N K (x1Of N K mb A T) r

theorem gRow_lt (N K : ℕ) : ∀ y ∈ gRow N K, y < 2 ^ K := rlist_lt _ _ _ _
theorem x1Of_lt (N K mb : ℕ) (A T : List ℕ) : ∀ y ∈ x1Of N K mb A T, y < 2 ^ K := rlist_lt _ _ _ _
theorem bRest_lt (N K mb : ℕ) (A T : List ℕ) : ∀ y ∈ bRest N K mb A T, y < 2 ^ K := rlist_lt _ _ _ _

section Body

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (H : Handler m) (hH0 : H.coins 0 = pure [])

include hH0 in
theorem run_scaleG' {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} {u x a : Array ℕ} (hu : s.lookup "one" = some u) (hx : s.lookup "e10" = some x)
    (ha : s.lookup "g0" = some a) (hu' : u.toList = rcoefs N K 1)
    (hx' : x.toList = rcoefs N K 1 ++ List.replicate N 0)
    (hsa : envG S κ "C2" * N ≤ a.size) :
    Node.run (explutCircuit S) κ H (.call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"]
        [{ buf := "one" }, { buf := "e10" }] [{ buf := "g0" }]) (envG S κ) s =
      pure (s.put "g0" (wr a 0 (gRow N K))) := by
  have hsu : u.size = N := by rw [← Array.length_toList, hu']; simp
  have hsx : x.size = 2 * N := by rw [← Array.length_toList, hx']; simp; omega
  rw [run_scaleG S κ H hH0 hN hK hu hx ha hsu hsx
    (by rw [hu']; exact rcoefs_lt _ _ _)
    (by rw [hx']; exact forall_lt_append (rcoefs_lt _ _ _) (forall_lt_replicate (Nat.two_pow_pos _)))
    hsa, hu', hx']
  rfl

include hH0 in
theorem run_vecMat' {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} {u v a : Array ℕ} {A T : List ℕ} (hu : s.lookup "mpk" = some u)
    (hv : s.lookup "tr" = some v) (ha : s.lookup "x1" = some a)
    (hA : u.toList.take (envG S κ "mb" * N) = A) (hT : v.toList.take (envG S κ "mb" * K * N) = T)
    (hsu : envG S κ "mb" * N ≤ u.size) (hsv : envG S κ "mb" * K * N ≤ v.size)
    (hwu : ∀ y ∈ u.toList, y < 2 ^ K) (hwv : ∀ y ∈ v.toList, y < 2 ^ K)
    (hsa : K * N ≤ a.size) :
    Node.run (explutCircuit S) κ H (.call ⟨VecMat, VecMat.tm⟩ ["mb", "K", "N", "K"]
        [{ buf := "mpk" }, { buf := "tr" }] [{ buf := "x1" }]) (envG S κ) s =
      pure (s.put "x1" (wr a 0 (x1Of N K (envG S κ "mb") A T))) := by
  rw [run_vecMat S κ H hH0 hN hK hu hv ha hsu hsv hwu hwv hsa, hA, hT]
  rfl

include hH0 in
theorem run_rsub' {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} {g x a : Array ℕ} {A T : List ℕ} (hg : s.lookup "g0" = some g)
    (hx : s.lookup "x1" = some x) (ha : s.lookup "mpk" = some a)
    (hG : g.toList.take (K * N) = (gRow N K).take (K * N))
    (hX : x.toList.take (K * N) = x1Of N K (envG S κ "mb") A T)
    (hsg : K * N ≤ g.size) (hsx : K * N ≤ x.size)
    (hwg : ∀ y ∈ g.toList, y < 2 ^ K) (hwx : ∀ y ∈ x.toList, y < 2 ^ K)
    (hsa : envG S κ "mb" * N + K * N ≤ a.size) :
    Node.run (explutCircuit S) κ H (.call ⟨RSub, RSub.tm⟩ ["K", "N", "K"]
        [{ buf := "g0" }, { buf := "x1" }] [{ buf := "mpk", idx := { base := .mul "mb" "N" } }])
        (envG S κ) s =
      pure (s.put "mpk" (wr a (envG S κ "mb" * N) (bRest N K (envG S κ "mb") A T))) := by
  rw [run_rsub S κ H hH0 hN hK hg hx ha hsg hsx hwg hwx hsa, hG, hX]
  rfl

include hH0 in
/-- **The run of `setup`**, on a store with zero buffers. -/
theorem run_setupBody {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K) {s : Store}
    (hmpk : s.lookup "mpk" = some (List.replicate (envG S κ "P" * N) 0).toArray)
    (htr : s.lookup "tr" = some (List.replicate (envG S κ "Tn" * N) 0).toArray)
    (hone : s.lookup "one" = some (List.replicate N 0).toArray)
    (he10 : s.lookup "e10" = some (List.replicate (2 * N) 0).toArray)
    (hg0 : s.lookup "g0" = some (List.replicate (envG S κ "C2" * N) 0).toArray)
    (hx1 : s.lookup "x1" = some (List.replicate (envG S κ "C2" * N) 0).toArray)
    (hzbit : s.lookup "zbit" = some #[0])
    (hwM : s.lookup "wM" = some (List.replicate (envG S κ "Lmsk") 0).toArray)
    (hsout : s.lookup "sout" =
      some (List.replicate (2 * envG S κ "Lmpk" + 2 * envG S κ "Lmsk" + 2) 0).toArray) :
    (Node.run (explutCircuit S) κ H setupBody (envG S κ) s >>= fun s' =>
        ["sout"].mapM (Store.get s')) =
      H.coins (envG S κ "mb" * N * K) >>= fun c1 =>
      H.coins (envG S κ "Tn") >>= fun c2 =>
      H.coins (envG S κ "BC" * N * K) >>= fun c3 =>
      H.coins (envG S κ "J2" * envG S κ "M4" * N * K) >>= fun c4 =>
      H.coins (κ * envG S κ "C2" * N * K) >>= fun c5 =>
      H.coins (envG S κ "M4" * N * K) >>= fun c6 =>
      H.coins (κ * envG S κ "AD" * N * K) >>= fun c7 =>
      H.coins (envG S κ "b" * envG S κ "AD" * N * K) >>= fun c8 =>
      H.coins (2 * N * K) >>= fun c9 =>
        pure [(bitsToNats (frameBits (unchunk K
          (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1 ++
           bRest N K (envG S κ "mb") (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1)
             (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r)) ++
           sampleCoefs N K (envG S κ "BC") K (uCoef K) c3 ++
           sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4 ++
           sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5 ++
           sampleCoefs N K (envG S κ "M4") K (uCoef K) c6 ++
           sampleCoefs N K (κ * envG S κ "AD") K (uCoef K) c7 ++
           sampleCoefs N K (envG S κ "b" * envG S κ "AD") K (uCoef K) c8 ++
           sampleCoefs N K 2 K (uCoef K) c9)) ++
          frameBits (unchunk K
          (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1 ++
           bRest N K (envG S κ "mb") (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1)
             (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r)) ++
           sampleCoefs N K (envG S κ "BC") K (uCoef K) c3 ++
           sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4 ++
           sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5 ++
           sampleCoefs N K (envG S κ "M4") K (uCoef K) c6 ++
           sampleCoefs N K (κ * envG S κ "AD") K (uCoef K) c7 ++
           sampleCoefs N K (envG S κ "b" * envG S κ "AD") K (uCoef K) c8 ++
           sampleCoefs N K 2 K (uCoef K) c9) ++
          unchunk K (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r))))).toArray] := by
  have hzero : List.replicate (envG S κ "P" * N) 0 =
      List.replicate ((envG S κ "mb") * N) 0 ++ List.replicate (K * N) 0 ++
      List.replicate ((envG S κ "BC") * N) 0 ++
      List.replicate ((envG S κ "J2" * envG S κ "M4") * N) 0 ++
      List.replicate ((κ * envG S κ "C2") * N) 0 ++ List.replicate ((envG S κ "M4") * N) 0 ++
      List.replicate ((κ * envG S κ "AD") * N) 0 ++
      List.replicate ((envG S κ "b" * envG S κ "AD") * N) 0 ++ List.replicate ((2) * N) 0 := by
    have hP : envG S κ "P" * N = envG S κ "mb" * N + K * N + envG S κ "BC" * N +
        envG S κ "J2" * envG S κ "M4" * N + κ * envG S κ "C2" * N + envG S κ "M4" * N +
        κ * envG S κ "AD" * N + envG S κ "b" * envG S κ "AD" * N + 2 * N := by
      rw [env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa, env_oH, env_BC, hK]
      ring
    rw [hP]
    simp only [List.replicate_add]
  simp only [setupBody, Node.run_seq, Node.runAll_cons, Node.runAll_nil, bind_assoc]
  rw [run_sampleU_at S κ H "mpk" _ (buffer?_mpk S) "mb" 0 hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl)
    (by simp only [List.size_toArray, List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, env_P, hN, hK, add_mul, mul_add, Nat.mul_assoc]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two]
  congr 1; funext c1
  rw [wr_mid' (i := 0) (P := []) (Z := List.replicate ((envG S κ "mb") * N) 0) (Q := (List.replicate (K * N) 0) ++ (List.replicate ((envG S κ "BC") * N) 0) ++ (List.replicate ((envG S κ "J2" * envG S κ "M4") * N) 0) ++ (List.replicate ((κ * envG S κ "C2") * N) 0) ++ (List.replicate ((envG S κ "M4") * N) 0) ++ (List.replicate ((κ * envG S κ "AD") * N) 0) ++ (List.replicate ((envG S κ "b" * envG S κ "AD") * N) 0) ++ (List.replicate ((2) * N) 0))
    (by rw [hzero]; simp only [List.append_assoc, List.nil_append]) (rfl) (by simp [length_sampleCoefs])]
  rw [run_sampleBit S κ H hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) (by simp)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind]
  congr 1; funext c2
  rw [wr_all _ _ (by simp)]
  rw [run_sampleU_at S κ H "mpk" _ (buffer?_mpk S) "BC" (.mul "BC" "N") hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl)
    (by simp only [List.size_toArray, List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, env_P, hN, hK, add_mul, mul_add, Nat.mul_assoc]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two]
  congr 1; funext c3
  rw [wr_mid' (i := envG S κ "BC" * envG S κ "N") (P := (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) ++ (List.replicate (K * N) 0)) (Z := List.replicate ((envG S κ "BC") * N) 0) (Q := (List.replicate ((envG S κ "J2" * envG S κ "M4") * N) 0) ++ (List.replicate ((κ * envG S κ "C2") * N) 0) ++ (List.replicate ((envG S κ "M4") * N) 0) ++ (List.replicate ((κ * envG S κ "AD") * N) 0) ++ (List.replicate ((envG S κ "b" * envG S κ "AD") * N) 0) ++ (List.replicate ((2) * N) 0))
    (by simp only [List.append_assoc, List.nil_append, List.append_nil]) (by simp only [List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, hN, hK]; ring) (by simp [length_sampleCoefs])]
  rw [run_sampleU_at S κ H "mpk" _ (buffer?_mpk S) (.mul "J2" "M4") (.mul "oH" "N") hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl)
    (by simp only [List.size_toArray, List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, env_P, hN, hK, add_mul, mul_add, Nat.mul_assoc]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two]
  congr 1; funext c4
  rw [wr_mid' (i := envG S κ "oH" * envG S κ "N") (P := (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) ++ (List.replicate (K * N) 0) ++ (sampleCoefs N K (envG S κ "BC") K (uCoef K) c3)) (Z := List.replicate ((envG S κ "J2" * envG S κ "M4") * N) 0) (Q := (List.replicate ((κ * envG S κ "C2") * N) 0) ++ (List.replicate ((envG S κ "M4") * N) 0) ++ (List.replicate ((κ * envG S κ "AD") * N) 0) ++ (List.replicate ((envG S κ "b" * envG S κ "AD") * N) 0) ++ (List.replicate ((2) * N) 0))
    (by simp only [List.append_assoc, List.nil_append, List.append_nil]) (by simp only [List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, hN, hK]; ring) (by simp [length_sampleCoefs])]
  rw [run_sampleU_at S κ H "mpk" _ (buffer?_mpk S) (.mul .kappa "C2") (.mul "oa" "N") hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl)
    (by simp only [List.size_toArray, List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, env_P, hN, hK, add_mul, mul_add, Nat.mul_assoc]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two]
  congr 1; funext c5
  rw [wr_mid' (i := envG S κ "oa" * envG S κ "N") (P := (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) ++ (List.replicate (K * N) 0) ++ (sampleCoefs N K (envG S κ "BC") K (uCoef K) c3) ++ (sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4)) (Z := List.replicate ((κ * envG S κ "C2") * N) 0) (Q := (List.replicate ((envG S κ "M4") * N) 0) ++ (List.replicate ((κ * envG S κ "AD") * N) 0) ++ (List.replicate ((envG S κ "b" * envG S κ "AD") * N) 0) ++ (List.replicate ((2) * N) 0))
    (by simp only [List.append_assoc, List.nil_append, List.append_nil]) (by simp only [List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, hN, hK]; ring) (by simp [length_sampleCoefs])]
  rw [run_sampleU_at S κ H "mpk" _ (buffer?_mpk S) "M4" (.mul "oA0" "N") hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl)
    (by simp only [List.size_toArray, List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, env_P, hN, hK, add_mul, mul_add, Nat.mul_assoc]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two]
  congr 1; funext c6
  rw [wr_mid' (i := envG S κ "oA0" * envG S κ "N") (P := (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) ++ (List.replicate (K * N) 0) ++ (sampleCoefs N K (envG S κ "BC") K (uCoef K) c3) ++ (sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4) ++ (sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5)) (Z := List.replicate ((envG S κ "M4") * N) 0) (Q := (List.replicate ((κ * envG S κ "AD") * N) 0) ++ (List.replicate ((envG S κ "b" * envG S κ "AD") * N) 0) ++ (List.replicate ((2) * N) 0))
    (by simp only [List.append_assoc, List.nil_append, List.append_nil]) (by simp only [List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, hN, hK]; ring) (by simp [length_sampleCoefs])]
  rw [run_sampleU_at S κ H "mpk" _ (buffer?_mpk S) (.mul .kappa "AD") (.mul "oAin" "N") hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl)
    (by simp only [List.size_toArray, List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, env_P, hN, hK, add_mul, mul_add, Nat.mul_assoc]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two]
  congr 1; funext c7
  rw [wr_mid' (i := envG S κ "oAin" * envG S κ "N") (P := (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) ++ (List.replicate (K * N) 0) ++ (sampleCoefs N K (envG S κ "BC") K (uCoef K) c3) ++ (sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4) ++ (sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5) ++ (sampleCoefs N K (envG S κ "M4") K (uCoef K) c6)) (Z := List.replicate ((κ * envG S κ "AD") * N) 0) (Q := (List.replicate ((envG S κ "b" * envG S κ "AD") * N) 0) ++ (List.replicate ((2) * N) 0))
    (by simp only [List.append_assoc, List.nil_append, List.append_nil]) (by simp only [List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, hN, hK]; ring) (by simp [length_sampleCoefs])]
  rw [run_sampleU_at S κ H "mpk" _ (buffer?_mpk S) (.mul "b" "AD") (.mul "oAaut" "N") hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl)
    (by simp only [List.size_toArray, List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, env_P, hN, hK, add_mul, mul_add, Nat.mul_assoc]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two]
  congr 1; funext c8
  rw [wr_mid' (i := envG S κ "oAaut" * envG S κ "N") (P := (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) ++ (List.replicate (K * N) 0) ++ (sampleCoefs N K (envG S κ "BC") K (uCoef K) c3) ++ (sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4) ++ (sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5) ++ (sampleCoefs N K (envG S κ "M4") K (uCoef K) c6) ++ (sampleCoefs N K (κ * envG S κ "AD") K (uCoef K) c7)) (Z := List.replicate ((envG S κ "b" * envG S κ "AD") * N) 0) (Q := (List.replicate ((2) * N) 0))
    (by simp only [List.append_assoc, List.nil_append, List.append_nil]) (by simp only [List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, hN, hK]; ring) (by simp [length_sampleCoefs])]
  rw [run_sampleU_at S κ H "mpk" _ (buffer?_mpk S) 2 (.mul "od" "N") hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl)
    (by simp only [List.size_toArray, List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, env_P, hN, hK, add_mul, mul_add, Nat.mul_assoc]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two]
  congr 1; funext c9
  rw [wr_mid' (i := envG S κ "od" * envG S κ "N") (P := (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) ++ (List.replicate (K * N) 0) ++ (sampleCoefs N K (envG S κ "BC") K (uCoef K) c3) ++ (sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4) ++ (sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5) ++ (sampleCoefs N K (envG S κ "M4") K (uCoef K) c6) ++ (sampleCoefs N K (κ * envG S κ "AD") K (uCoef K) c7) ++ (sampleCoefs N K (envG S κ "b" * envG S κ "AD") K (uCoef K) c8)) (Z := List.replicate ((2) * N) 0) (Q := [])
    (by simp only [List.append_assoc, List.nil_append, List.append_nil]) (by simp only [List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, hN, hK]; ring) (by simp [length_sampleCoefs])]

  simp only [List.append_assoc, List.append_nil]
  have hC2 : envG S κ "C2" = 2 * K := by rw [env_C2, hK]
  have hTn : envG S κ "Tn" = envG S κ "mb" * K := by rw [env_Tn, hK]
  -- the gadget row
  rw [run_monoMul S κ H hH0 hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)]))]
  simp only [LawfulFailure.pure_eq, pure_bind]
  rw [wr_all _ _ (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)]))]
  rw [run_copyE10 S κ H hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)])) (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)]))
    (fun x hx => rcoefs_lt N K 1 x (by simpa using hx))]
  simp only [LawfulFailure.pure_eq, pure_bind, List.toList_toArray,
    List.take_of_length_le (show (rcoefs N K 1).length ≤ N by simp)]
  rw [wr_mid' (i := 0) (P := []) (Z := List.replicate N 0) (Q := List.replicate N 0)
    (by rw [two_mul, List.replicate_add, List.nil_append]) rfl (by simp)]
  rw [run_scaleG' S κ H hH0 hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) (by simp) (by simp) (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)]))]
  simp only [LawfulFailure.pure_eq, pure_bind]
  rw [wr_all _ _ (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)]))]
  -- `Ā T`
  rw [run_vecMat' S κ H hH0 hN hK (A := sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) (T := (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r))) (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl)
    (by simp only [List.toList_toArray]; exact List.take_left' (by simp [length_sampleCoefs]))
    (by simp only [List.toList_toArray]; exact List.take_of_length_le (by simp [hTn]))
    (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)])) (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)]))
    (by
      try simp only [List.toList_toArray]
      repeat' first
        | with_reducible exact sampleCoefs_lt _ _ _ _ _ _ | with_reducible exact rlist_lt _ _ _ _
        | with_reducible exact rcoefs_lt _ _ _ | with_reducible exact gRow_lt _ _
        | with_reducible exact x1Of_lt _ _ _ _ _ | with_reducible exact bRest_lt _ _ _ _ _
        | with_reducible exact forall_lt_replicate (Nat.two_pow_pos _)
        | exact fun x hx => (List.not_mem_nil hx).elim
        | with_reducible apply forall_lt_append)
    (by
      try simp only [List.toList_toArray]
      repeat' first
        | with_reducible exact sampleCoefs_lt _ _ _ _ _ _ | with_reducible exact rlist_lt _ _ _ _
        | with_reducible exact rcoefs_lt _ _ _ | with_reducible exact gRow_lt _ _
        | with_reducible exact x1Of_lt _ _ _ _ _ | with_reducible exact bRest_lt _ _ _ _ _
        | with_reducible exact forall_lt_replicate (Nat.two_pow_pos _)
        | exact fun x hx => (List.not_mem_nil hx).elim
        | with_reducible apply forall_lt_append)
    (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)]))]
  simp only [LawfulFailure.pure_eq, pure_bind]
  rw [wr_mid' (i := 0) (P := []) (Z := List.replicate (K * N) 0) (Q := List.replicate (K * N) 0)
    (by rw [hC2, Nat.mul_assoc, two_mul, List.replicate_add, List.nil_append]) rfl (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)]))]
  -- `g − Ā T`
  rw [run_rsub' S κ H hH0 hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) (by simp only [List.toList_toArray])
    (by simp only [List.toList_toArray, List.nil_append]; exact List.take_left' (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)])))
    (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)])) (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)]))
    (by
      try simp only [List.toList_toArray]
      repeat' first
        | with_reducible exact sampleCoefs_lt _ _ _ _ _ _ | with_reducible exact rlist_lt _ _ _ _
        | with_reducible exact rcoefs_lt _ _ _ | with_reducible exact gRow_lt _ _
        | with_reducible exact x1Of_lt _ _ _ _ _ | with_reducible exact bRest_lt _ _ _ _ _
        | with_reducible exact forall_lt_replicate (Nat.two_pow_pos _)
        | exact fun x hx => (List.not_mem_nil hx).elim
        | with_reducible apply forall_lt_append)
    (by
      try simp only [List.toList_toArray]
      repeat' first
        | with_reducible exact sampleCoefs_lt _ _ _ _ _ _ | with_reducible exact rlist_lt _ _ _ _
        | with_reducible exact rcoefs_lt _ _ _ | with_reducible exact gRow_lt _ _
        | with_reducible exact x1Of_lt _ _ _ _ _ | with_reducible exact bRest_lt _ _ _ _ _
        | with_reducible exact forall_lt_replicate (Nat.two_pow_pos _)
        | exact fun x hx => (List.not_mem_nil hx).elim
        | with_reducible apply forall_lt_append)
    (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)]))]
  simp only [LawfulFailure.pure_eq, pure_bind]
  rw [wr_mid' (i := envG S κ "mb" * N) (P := sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) (Z := List.replicate (K * N) 0) (Q := (sampleCoefs N K (envG S κ "BC") K (uCoef K) c3) ++ (sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4) ++ (sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5) ++ (sampleCoefs N K (envG S κ "M4") K (uCoef K) c6) ++ (sampleCoefs N K (κ * envG S κ "AD") K (uCoef K) c7) ++ (sampleCoefs N K (envG S κ "b" * envG S κ "AD") K (uCoef K) c8) ++ (sampleCoefs N K (2) K (uCoef K) c9))
    (by simp only [List.append_assoc]) (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)])) (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)]))]
  -- the words
  have hMP : (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1 ++ bRest N K (envG S κ "mb") (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r)) ++ ((sampleCoefs N K (envG S κ "BC") K (uCoef K) c3) ++ (sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4) ++ (sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5) ++ (sampleCoefs N K (envG S κ "M4") K (uCoef K) c6) ++ (sampleCoefs N K (κ * envG S κ "AD") K (uCoef K) c7) ++ (sampleCoefs N K (envG S κ "b" * envG S κ "AD") K (uCoef K) c8) ++ (sampleCoefs N K (2) K (uCoef K) c9))).length = envG S κ "P" * N := (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)]))
  have hTR : ((rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r))).length = envG S κ "Tn" * N := (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)]))
  have hU1 : (unchunk K (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1 ++ bRest N K (envG S κ "mb") (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r)) ++ ((sampleCoefs N K (envG S κ "BC") K (uCoef K) c3) ++ (sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4) ++ (sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5) ++ (sampleCoefs N K (envG S κ "M4") K (uCoef K) c6) ++ (sampleCoefs N K (κ * envG S κ "AD") K (uCoef K) c7) ++ (sampleCoefs N K (envG S κ "b" * envG S κ "AD") K (uCoef K) c8) ++ (sampleCoefs N K (2) K (uCoef K) c9)))).length = envG S κ "Lmpk" := by
    rw [length_unchunk, hMP, env_Lmpk, env_RB, hN, hK, Nat.mul_assoc]
  have hU2 : (unchunk K (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r))).length = envG S κ "LT" := by
    rw [length_unchunk, hTR, env_LT, env_RB, hN, hK, Nat.mul_assoc]
  have hB1 : (bitsToNats (unchunk K (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1 ++ bRest N K (envG S κ "mb") (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r)) ++ ((sampleCoefs N K (envG S κ "BC") K (uCoef K) c3) ++ (sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4) ++ (sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5) ++ (sampleCoefs N K (envG S κ "M4") K (uCoef K) c6) ++ (sampleCoefs N K (κ * envG S κ "AD") K (uCoef K) c7) ++ (sampleCoefs N K (envG S κ "b" * envG S κ "AD") K (uCoef K) c8) ++ (sampleCoefs N K (2) K (uCoef K) c9))))).length = envG S κ "Lmpk" := by rw [length_bitsToNats, hU1]
  have hB2 : (bitsToNats (unchunk K (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r)))).length = envG S κ "LT" := by rw [length_bitsToNats, hU2]
  have hF1 : (bitsToNats (frameBits (unchunk K (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1 ++ bRest N K (envG S κ "mb") (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r)) ++ ((sampleCoefs N K (envG S κ "BC") K (uCoef K) c3) ++ (sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4) ++ (sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5) ++ (sampleCoefs N K (envG S κ "M4") K (uCoef K) c6) ++ (sampleCoefs N K (κ * envG S κ "AD") K (uCoef K) c7) ++ (sampleCoefs N K (envG S κ "b" * envG S κ "AD") K (uCoef K) c8) ++ (sampleCoefs N K (2) K (uCoef K) c9)))))).length = 2 * envG S κ "Lmpk" + 1 := by rw [length_bitsToNats, length_frameBits, hU1]
  have hF2 : (bitsToNats (frameBits (unchunk K (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1 ++ bRest N K (envG S κ "mb") (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r)) ++ ((sampleCoefs N K (envG S κ "BC") K (uCoef K) c3) ++ (sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4) ++ (sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5) ++ (sampleCoefs N K (envG S κ "M4") K (uCoef K) c6) ++ (sampleCoefs N K (κ * envG S κ "AD") K (uCoef K) c7) ++ (sampleCoefs N K (envG S κ "b" * envG S κ "AD") K (uCoef K) c8) ++ (sampleCoefs N K (2) K (uCoef K) c9))) ++ unchunk K (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r))))).length =
      2 * envG S κ "Lmsk" + 1 := by
    rw [length_bitsToNats, length_frameBits, List.length_append, hU1, hU2, env_Lmsk]
  rw [run_unpack_at S κ H hH0 "mpk" "wM" _ _ (buffer?_mpk S) (buffer?_wM S) (.mul "P" "N") 0 hK
    (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)]))
    (by
      try simp only [List.toList_toArray]
      repeat' first
        | with_reducible exact sampleCoefs_lt _ _ _ _ _ _ | with_reducible exact rlist_lt _ _ _ _
        | with_reducible exact rcoefs_lt _ _ _ | with_reducible exact gRow_lt _ _
        | with_reducible exact x1Of_lt _ _ _ _ _ | with_reducible exact bRest_lt _ _ _ _ _
        | with_reducible exact forall_lt_replicate (Nat.two_pow_pos _)
        | exact fun x hx => (List.not_mem_nil hx).elim
        | with_reducible apply forall_lt_append)
    (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)]))]
  simp only [LawfulFailure.pure_eq, pure_bind, List.toList_toArray, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, hN]
  rw [List.take_of_length_le hMP.le, fit_of_length (by
      simp only [hTn, hC2, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_one, size_eval_two, List.size_toArray, List.length_append, length_sampleCoefs,
        List.length_replicate, length_rlist, length_rcoefs, List.length_nil, gRow, x1Of, bRest,
        length_bitsToNats, length_unchunk, length_frameBits, env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa,
        env_oH, env_BC, env_Lmpk, env_Lmsk, env_LT, env_RB, hN, hK]
      try first | omega | (ring_nf; done) | (ring_nf; omega) | (ring_nf; exact Nat.le_mul_of_pos_right _ (by norm_num)) | (ring_nf; nlinarith [Nat.zero_le (K * N)]))]
  rw [wr_head (Z := List.replicate (envG S κ "Lmpk") 0)
    (Q := List.replicate (envG S κ "LT") 0) (by rw [env_Lmsk, List.replicate_add])
    (by rw [List.length_replicate, hB1])]
  rw [run_unpack_at S κ H hH0 "tr" "wM" _ _ (buffer?_tr S) (buffer?_wM S) (.mul "Tn" "N") "Lmpk" hK
    (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) (by simp only [sev_var, sev_mul, sev_add, sev_kappa, hN, List.size_toArray, hTR, le_refl])
    (by
      try simp only [List.toList_toArray]
      repeat' first
        | with_reducible exact sampleCoefs_lt _ _ _ _ _ _ | with_reducible exact rlist_lt _ _ _ _
        | with_reducible exact rcoefs_lt _ _ _ | with_reducible exact gRow_lt _ _
        | with_reducible exact x1Of_lt _ _ _ _ _ | with_reducible exact bRest_lt _ _ _ _ _
        | with_reducible exact forall_lt_replicate (Nat.two_pow_pos _)
        | exact fun x hx => (List.not_mem_nil hx).elim
        | with_reducible apply forall_lt_append)
    (by simp only [sev_var, sev_mul, sev_add, sev_kappa, hN, List.size_toArray, List.length_append, hB1, List.length_replicate, env_LT, env_RB, hK, Nat.mul_assoc, le_refl])]
  simp only [LawfulFailure.pure_eq, pure_bind, List.toList_toArray, sev_var, sev_mul, sev_add, sev_kappa, hN]
  rw [List.take_of_length_le hTR.le, fit_of_length (by rw [length_bitsToNats, length_unchunk, hTR])]
  rw [wr_mid' (i := envG S κ "Lmpk") (P := bitsToNats (unchunk K (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1 ++ bRest N K (envG S κ "mb") (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r)) ++ ((sampleCoefs N K (envG S κ "BC") K (uCoef K) c3) ++ (sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4) ++ (sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5) ++ (sampleCoefs N K (envG S κ "M4") K (uCoef K) c6) ++ (sampleCoefs N K (κ * envG S κ "AD") K (uCoef K) c7) ++ (sampleCoefs N K (envG S κ "b" * envG S κ "AD") K (uCoef K) c8) ++ (sampleCoefs N K (2) K (uCoef K) c9))))) (Z := List.replicate (envG S κ "LT") 0) (Q := [])
    (by simp) hB1.symm (by rw [List.length_replicate, hB2])]
  rw [run_frame_at S κ H hH0 "wM" "sout" _ _ (buffer?_wM S) (buffer?_sout S) "Lmpk" 0
    (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl)
    (by simp only [sev_var, sev_mul, sev_add, sev_kappa, List.size_toArray, List.length_append, hB1, hB2, List.length_nil]; omega)
    (by
      try simp only [List.toList_toArray]
      repeat' first
        | exact fun y hy => lt_of_mem_bitsToNats hy
        | exact fun x hx => (List.not_mem_nil hx).elim
        | with_reducible apply forall_lt_append)
    (by simp only [sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, List.size_toArray, List.length_replicate]; omega)]
  simp only [LawfulFailure.pure_eq, pure_bind, List.toList_toArray, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero,
    List.append_nil]
  rw [List.take_left' hB1, fit_of_length hB1, natsToBits_bitsToNats]
  rw [wr_head (Z := List.replicate (2 * envG S κ "Lmpk" + 1) 0)
    (Q := List.replicate (2 * envG S κ "Lmsk" + 1) 0)
    (by rw [← List.replicate_add, show 2 * envG S κ "Lmpk" + 1 + (2 * envG S κ "Lmsk" + 1) = 2 * envG S κ "Lmpk" + 2 * envG S κ "Lmsk" + 2 by omega])
    (by rw [List.length_replicate, hF1])]
  rw [run_frame_at S κ H hH0 "wM" "sout" _ _ (buffer?_wM S) (buffer?_sout S) "Lmsk"
    (.add (.mul 2 "Lmpk") 1)
    (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl)
    (by simp only [sev_var, sev_mul, sev_add, sev_kappa, List.size_toArray, List.length_append, hB1, hB2, env_Lmsk, le_refl])
    (by
      try simp only [List.toList_toArray]
      repeat' first
        | exact fun y hy => lt_of_mem_bitsToNats hy
        | exact fun x hx => (List.not_mem_nil hx).elim
        | with_reducible apply forall_lt_append)
    (by simp only [sev_var, sev_mul, sev_add, sev_kappa, size_eval_one, size_eval_two, List.size_toArray, List.length_append,
      hF1, List.length_replicate, le_refl])]
  simp only [LawfulFailure.pure_eq, pure_bind, List.toList_toArray, sev_var, sev_mul, sev_add, sev_kappa, size_eval_one,
    size_eval_two]
  have hB12 : (bitsToNats (unchunk K (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1 ++ bRest N K (envG S κ "mb") (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r)) ++ ((sampleCoefs N K (envG S κ "BC") K (uCoef K) c3) ++ (sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4) ++ (sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5) ++ (sampleCoefs N K (envG S κ "M4") K (uCoef K) c6) ++ (sampleCoefs N K (κ * envG S κ "AD") K (uCoef K) c7) ++ (sampleCoefs N K (envG S κ "b" * envG S κ "AD") K (uCoef K) c8) ++ (sampleCoefs N K (2) K (uCoef K) c9)))) ++ bitsToNats (unchunk K (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r)))).length = envG S κ "Lmsk" := by rw [List.length_append, hB1, hB2, env_Lmsk]
  rw [List.take_of_length_le hB12.le, fit_of_length hB12, ← bitsToNats_append, natsToBits_bitsToNats]
  rw [wr_mid' (i := 2 * envG S κ "Lmpk" + 1) (P := bitsToNats (frameBits (unchunk K (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1 ++ bRest N K (envG S κ "mb") (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r)) ++ ((sampleCoefs N K (envG S κ "BC") K (uCoef K) c3) ++ (sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4) ++ (sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5) ++ (sampleCoefs N K (envG S κ "M4") K (uCoef K) c6) ++ (sampleCoefs N K (κ * envG S κ "AD") K (uCoef K) c7) ++ (sampleCoefs N K (envG S κ "b" * envG S κ "AD") K (uCoef K) c8) ++ (sampleCoefs N K (2) K (uCoef K) c9)))))) (Z := List.replicate (2 * envG S κ "Lmsk" + 1) 0)
    (Q := []) (by simp) hF1.symm (by rw [List.length_replicate, hF2])]
  simp (config := { decide := true, maxDischargeDepth := 8 }) only [List.mapM_cons, List.mapM_nil,
    Store.get, lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1,
    hzbit, hwM, hsout, LawfulFailure.pure_eq, pure_bind, List.append_nil, bitsToNats_append,
    List.append_assoc]


end Body

theorem shapes_sout : Program.shapes (explutCircuit S) κ ["sout"] =
    [(2 * envG S κ "Lmpk" + 2 * envG S κ "Lmsk" + 2, 1)] := by
  rw [Program.shapes_eq, List.map_cons, List.map_nil, buffer?_sout]; rfl

theorem unchunk_append (w : ℕ) (a b : List ℕ) : unchunk w (a ++ b) = unchunk w a ++ unchunk w b :=
  List.flatMap_append

/-- **The law of `setup`**, from its coins. -/
theorem run_setup {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K) (x : List Bool) :
    (⟨explutCircuit S, "setup", κ⟩ : Program).run x =
      (Samplers.coins (envG S κ "mb" * N * K)).bind fun c1 =>
      (Samplers.coins (envG S κ "Tn")).bind fun c2 =>
      (Samplers.coins (envG S κ "BC" * N * K)).bind fun c3 =>
      (Samplers.coins (envG S κ "J2" * envG S κ "M4" * N * K)).bind fun c4 =>
      (Samplers.coins (κ * envG S κ "C2" * N * K)).bind fun c5 =>
      (Samplers.coins (envG S κ "M4" * N * K)).bind fun c6 =>
      (Samplers.coins (κ * envG S κ "AD" * N * K)).bind fun c7 =>
      (Samplers.coins (envG S κ "b" * envG S κ "AD" * N * K)).bind fun c8 =>
      (Samplers.coins (2 * N * K)).map fun c9 =>
        encodeTuple [unchunk K
          (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1 ++
           bRest N K (envG S κ "mb") (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r)) ++
           sampleCoefs N K (envG S κ "BC") K (uCoef K) c3 ++
           sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4 ++
           sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5 ++
           sampleCoefs N K (envG S κ "M4") K (uCoef K) c6 ++
           sampleCoefs N K (κ * envG S κ "AD") K (uCoef K) c7 ++
           sampleCoefs N K (envG S κ "b" * envG S κ "AD") K (uCoef K) c8 ++
           sampleCoefs N K (2) K (uCoef K) c9),
          unchunk K ((sampleCoefs N K (envG S κ "mb") K (uCoef K) c1 ++
           bRest N K (envG S κ "mb") (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r)) ++
           sampleCoefs N K (envG S κ "BC") K (uCoef K) c3 ++
           sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4 ++
           sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5 ++
           sampleCoefs N K (envG S κ "M4") K (uCoef K) c6 ++
           sampleCoefs N K (κ * envG S κ "AD") K (uCoef K) c7 ++
           sampleCoefs N K (envG S κ "b" * envG S κ "AD") K (uCoef K) c8 ++
           sampleCoefs N K (2) K (uCoef K) c9) ++ (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r)))] := by
  have l1 := initStore_lookup S κ (chunks 1 1 x).toArray "mpk" (by decide)
  have l2 := initStore_lookup S κ (chunks 1 1 x).toArray "tr" (by decide)
  have l3 := initStore_lookup S κ (chunks 1 1 x).toArray "one" (by decide)
  have l4 := initStore_lookup S κ (chunks 1 1 x).toArray "e10" (by decide)
  have l5 := initStore_lookup S κ (chunks 1 1 x).toArray "g0" (by decide)
  have l6 := initStore_lookup S κ (chunks 1 1 x).toArray "x1" (by decide)
  have l7 := initStore_lookup S κ (chunks 1 1 x).toArray "zbit" (by decide)
  have l8 := initStore_lookup S κ (chunks 1 1 x).toArray "wM" (by decide)
  have l9 := initStore_lookup S κ (chunks 1 1 x).toArray "sout" (by decide)
  rw [buffer?_mpk] at l1
  rw [buffer?_tr] at l2
  rw [buffer?_one] at l3
  rw [buffer?_e10] at l4
  rw [buffer?_g0] at l5
  rw [buffer?_x1] at l6
  rw [buffer?_zbit] at l7
  rw [buffer?_wM] at l8
  rw [buffer?_sout] at l9
  simp only [Option.map_some, sev_var, sev_mul, sev_add, size_eval_one, size_eval_two, hN,
    Array.replicate_eq_toArray_replicate] at l1 l2 l3 l4 l5 l6 l7 l8 l9
  have hrun := run_setupBody S κ (Program.handler (ops := 0)) handler_coins_zero hN hK l1 l2 l3 l4 l5
    l6 l7 l8 l9
  simp only [Program.run, Program.runWith, Program.runOracle, algorithm?_setup, setupAlg, shapes_sin,
    shapes_sout, wordIn_single, List.map_cons, List.map_nil]
  rw [Implementation.run_of_algorithm? _ _ _ (algorithm?_setup S)]
  have hfit : (explutCircuit S).inputsFit κ ["sin"] [(chunks 1 1 x).toArray] = true := by
    simp only [Implementation.inputsFit, List.zip_cons_cons, List.zip_nil_left, List.all_cons,
      List.all_nil, buffer?_sin, Bool.and_true]
    simp only [List.size_toArray, length_chunks, List.toList_toArray, Size.eval, beq_self_eq_true,
      Bool.true_and]
    exact all_chunks 1 1 x
  have hbody : (explutCircuit S).body ⟨"setup", ["sin"], ["sout"], setupBody⟩ = setupBody := rfl
  simp only [setupAlg, guardM, List.length_singleton, decide_true, ite_true, hfit, hbody, pure_bind]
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
  refine congrArg _ (funext fun c8 => ?_)
  refine congrArg _ (funext fun c9 => ?_)
  refine congrArg PMF.pure ?_
  show unchunk 1 (bitsToNats _) = _
  rw [unchunk_one_bitsToNats, encodeTuple_cons, encodeTuple_cons, encodeTuple_nil, List.append_nil,
    unchunk_append K _ (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit c2 r))]

end AdvancedCryptography.ExpLUT.Arch
