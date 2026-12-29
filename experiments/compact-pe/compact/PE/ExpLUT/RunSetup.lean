import PE.ExpLUT.RunEncSamp
import PE.ExpLUT.RunSimBase
import PE.ExpLUT.RunKeyGenBuf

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

namespace TrapSetup

/-! The trapdoor product `Ā T` as a bucketed schoolbook product: `T` has bit coefficients,
so each coefficient product is a `ShortMul` of a bit. For each output ring `j`, the buckets
`x1[K N, K N + 2N)` collect the ordinary convolution over all `k`, the slot `x1[K N + 2N]` holds
one product, the high half is folded into ring `j`, and the scratch is cleared. -/

def slotI : Index := ⟨.add (.mul "K" "N") (.mul 2 "N"), []⟩
def bucketI : Index := ⟨.mul "K" "N", [("ci", 1), ("cj", 1)]⟩
def trI : Index := ⟨0, [("k", .mul "K" "N"), ("j", "N"), ("ci", 1)]⟩
def mpkI : Index := ⟨0, [("k", "N"), ("cj", 1)]⟩
def loI : Index := ⟨.mul "K" "N", [("zi", 1)]⟩
def hiI : Index := ⟨.add (.mul "K" "N") "N", [("zi", 1)]⟩
def outI : Index := ⟨0, [("j", "N"), ("zi", 1)]⟩

def cell : Node := .seq [
  .call ⟨ShortMul, ShortMul.tm⟩ ["K"] [⟨"tr", trI⟩, ⟨"mpk", mpkI⟩] [⟨"x1", slotI⟩],
  .call ⟨WordAdd, WordAdd.tm⟩ ["K"] [⟨"x1", bucketI⟩, ⟨"x1", slotI⟩] [⟨"x1", bucketI⟩]]
def grid : Node := .loop "k" "mb" (.loop "ci" "N" (.loop "cj" "N" cell))
def fold : Node := .loop "zi" "N"
  (.call ⟨WordSub, WordSub.tm⟩ ["K"] [⟨"x1", loI⟩, ⟨"x1", hiI⟩] [⟨"x1", outI⟩])
def clear : Node := .loop "zi" (.add (.mul 2 "N") 1)
  (.call ⟨WordSub, WordSub.tm⟩ ["K"] [⟨"x1", loI⟩, ⟨"x1", loI⟩] [⟨"x1", loI⟩])
/-- `x1[j] = Σ_k Ā_k T_{kK+j}` for every `j < K`, one coefficient product at a time. -/
def product : Node := .loop "j" "K" (.seq [grid, fold, clear])

end TrapSetup

namespace SetupTiles

/-- The base and loop index are both in coefficient cells. -/
def uniform (n off : Size) : Node :=
  .loop "tile" (.mul n "N") (.call ⟨SampleU, SampleU.tm⟩ [1, 1, "K"] []
    [⟨"mpk", ⟨off, [("tile", 1)]⟩⟩])

/-- Each constant ring needs just one write in the zero-initialized trapdoor. -/
def trap : Node :=
  .loop "tile" "Tn" (.call ⟨SampleBit, SampleBit.tm⟩ [1, 1, "K"] []
    [⟨"tr", ⟨0, [("tile", "N")]⟩⟩])

end SetupTiles

namespace SetupGadget

def seed : Node := .call ⟨Const, Const.tm⟩ ["K", 1] [] [{ buf := "g0" }]

def src : Index := ⟨0, [("j", "N")]⟩
def dst : Index := ⟨"N", [("j", "N")]⟩
def spill : Index := ⟨.mul "K" "N", []⟩

def double : Node := .call ⟨WordAdd, WordAdd.tm⟩ ["K"]
  [⟨"g0", src⟩, ⟨"g0", src⟩] [⟨"g0", dst⟩]

def doubles : Node := .loop "j" "K" double
def clear : Node := .call ⟨Const, Const.tm⟩ ["K", 0] [] [⟨"g0", spill⟩]

end SetupGadget

/-- The body of `setup`. -/
def setupBody : Node := .seq [
  SetupTiles.uniform "mb" 0,
  SetupTiles.trap,
  SetupTiles.uniform "BC" (.mul "BC" "N"),
  SetupTiles.uniform (.mul "J2" "M4") (.mul "oH" "N"),
  SetupTiles.uniform (.mul .kappa "C2") (.mul "oa" "N"),
  SetupTiles.uniform "M4" (.mul "oA0" "N"),
  SetupTiles.uniform (.mul .kappa "AD") (.mul "oAin" "N"),
  SetupTiles.uniform (.mul "b" "AD") (.mul "oAaut" "N"),
  SetupTiles.uniform 2 (.mul "od" "N"),
  SetupGadget.seed, SetupGadget.doubles, SetupGadget.clear,
  TrapSetup.product,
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
set_option maxHeartbeats 2500000 in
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

set_option maxRecDepth 20000 in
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

namespace TrapSetup
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false


variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (H : Handler m) (h0 : H.coins 0 = pure [])
variable {N K : ℕ} {E : String → ℕ}

theorem exactLoop {i : String} {n : Size} {b : Node} {s : Store} {M : ℕ}
    (hn : n.eval κ E = M) (hM : 0 < M)
    (A : ℕ → Array ℕ) (ha : s.lookup "x1" = some (A 0))
    (step : ∀ t < M, ∀ s' : Store, (∀ x, x ≠ "x1" → s'.lookup x = s.lookup x) →
      s'.lookup "x1" = some (A t) →
      b.run (explutCircuit S) κ H (bindVar E i t) s' = pure (s'.put "x1" (A (t+1)))) :
    Node.run (explutCircuit S) κ H (.loop i n b) E s = pure (s.put "x1" (A M)) := by
  rw [Node.run_loop, hn]
  let go := fun (u : Store) (t : ℕ) => b.run (explutCircuit S) κ H (bindVar E i t) u
  suffices hh : ∀ t ≤ M, 0 < t →
      (List.range t).foldlM go s = pure (s.put "x1" (A t)) from hh M le_rfl hM
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro ht _
    rw [List.range_succ, List.foldlM_append]
    by_cases hz : t = 0
    · subst t
      simp only [List.range_zero, List.foldlM_nil, List.foldlM_cons, pure_bind, bind_pure]
      exact step 0 hM s (fun _ _ => rfl) ha
    rw [ih (by omega) (by omega)]
    simp only [LawfulFailure.pure_eq, pure_bind, List.foldlM_cons, List.foldlM_nil, bind_pure]
    unfold go
    rw [step t ht _ (fun x hx => lookup_put_ne' _ _ _ _ hx)
      (lookup_put_self' _ _ _ (by rw [ha]; rfl)), put_put']
    simp only [LawfulFailure.pure_eq]

/-! ### Word arrays -/

variable {D : Dims}

/-- The `L` words `g 0, …, g (L-1)`. -/
def X (D : Dims) (L : ℕ) (g : ℕ → ZMod D.q) : Array ℕ :=
  ((List.range L).map fun i => (g i).val).toArray

@[simp] theorem X_size (L : ℕ) (g : ℕ → ZMod D.q) : (X D L g).size = L := by simp [X]

theorem X_getD {L p : ℕ} (g : ℕ → ZMod D.q) (hp : p < L) : (X D L g).toList.getD p 0 = (g p).val := by
  simp [X, List.getD_eq_getElem?_getD, hp]

theorem X_lt (L : ℕ) (g : ℕ → ZMod D.q) : ∀ y ∈ (X D L g).toList, y < 2 ^ D.K := by
  intro y hy
  simp only [X, List.toList_toArray, List.mem_map] at hy
  obtain ⟨i, -, rfl⟩ := hy
  exact (ZMod.val_lt _).trans_le D.q_le

theorem wr_X {L p : ℕ} (g : ℕ → ZMod D.q) (hp : p < L) (z : ZMod D.q) :
    wr (X D L g) p [z.val] = X D L (Function.update g p z) := by
  unfold wr X
  congr 1
  apply List.ext_getElem
  · simp; omega
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h2
  rcases lt_trichotomy i p with h | h | h
  · rw [List.getElem_append_left (by simp; try omega), List.getElem_append_left (by simp; try omega)]
    simp [Function.update_of_ne h.ne]
  · subst h
    rw [List.getElem_append_left (by simp; try omega), List.getElem_append_right (by simp; try omega)]
    simp
  · rw [List.getElem_append_right (by simp; try omega)]
    simp [Function.update_of_ne h.ne']
    congr 2
    omega

theorem X_zero (L : ℕ) : X D L 0 = (List.replicate L 0).toArray := by
  unfold X
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem read1 (a : Array ℕ) {i : ℕ} (hi : i < a.size) :
    (a.toList.drop i).take 1 = [a.toList.getD i 0] := by
  have hi' : i < a.toList.length := by simpa using hi
  rw [List.drop_eq_getElem_cons hi']
  simp only [List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi', Option.getD_some]

/-! ### The short product of a bit -/

theorem hd_small {K x : ℕ} (hK : 2 ≤ K) (hx : x ≤ 1) : SigabaNeo.Tape.hd (Component.bitsBE K x) = false := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have hlt : x < 2 ^ k := lt_of_le_of_lt hx (Nat.one_lt_two_pow (by omega))
  simp [Component.bitsBE, List.range_succ, SigabaNeo.Tape.hd, Nat.testBit_lt_two_pow hlt]

theorem value_bit {K x y : ℕ} (hK : 2 ≤ K) (hx : x ≤ 1) :
    Short.value .times K x y = ((x : ZMod (modQ K)) * (y : ZMod (modQ K))).val := by
  simp only [Short.value, hd_small hK hx, show K ≠ 0 by omega, ite_false, Short.combine,
    Short.flipX, Short.flipY, Short.adjust, Bool.false_eq_true]
  rw [← Nat.cast_mul, ZMod.val_natCast, min_eq_right (by omega)]

/-! ### One word operation into `x1` -/


include h0 in
theorem wcall (o : Short.Op) {r0 r1 : Ref} {d : Index} {E : String → ℕ} {s : Store}
    {a0 a1 : Array ℕ} {L p : ℕ} {g : ℕ → ZMod D.q} {z : ZMod D.q}
    (hK : E "K" = D.K)
    (ha0 : s.lookup r0.buf = some a0) (hi0 : r0.idx.eval κ E < a0.size)
    (hw0 : ∀ y ∈ a0.toList, y < 2 ^ D.K)
    (ha1 : s.lookup r1.buf = some a1) (hi1 : r1.idx.eval κ E < a1.size)
    (hw1 : ∀ y ∈ a1.toList, y < 2 ^ D.K)
    (hx : s.lookup "x1" = some (X D L g)) (hd : d.eval κ E = p) (hp : p < L)
    (hY : Short.value o D.K (a0.toList.getD (r0.idx.eval κ E) 0)
      (a1.toList.getD (r1.idx.eval κ E) 0) = z.val) :
    Node.run (explutCircuit S) κ H (.call ⟨Short.component o, Short.impl o⟩ ["K"] [r0, r1] [⟨"x1", d⟩]) E s =
      pure (s.put "x1" (X D L (Function.update g p z))) := by
  have hpv : pvOf κ E ["K"] = [D.K] := by simp [pvOf, Size.eval, hK]
  have h := run_call_2_1 (explutCircuit S) κ H (op := ⟨Short.component o, Short.impl o⟩) (ps := ["K"])
    (r0 := r0) (r1 := r1) (r := ⟨"x1", d⟩) (s := s) (env := E)
    (p0 := pt "x" 1 "K") (p1 := pt "y" 1 "K") (Y := fun _ => [z.val])
    (a0 := a0) (a1 := a1) (a := X D L g) (b := ⟨"x1", .mul "C2" "N", "K"⟩) rfl rfl
    ha0 (by rw [hpv]; exact hi0)
    (by rw [hpv]; exact fun y hy => hw0 y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
    ha1 (by rw [hpv]; exact hi1)
    (by rw [hpv]; exact fun y hy => hw1 y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
    rfl
    (fun cs => by
      rw [hpv]
      change [[Short.value o D.K (((a0.toList.drop (r0.idx.eval κ E)).take 1).getD 0 0)
        (((a1.toList.drop (r1.idx.eval κ E)).take 1).getD 0 0)]] = _
      rw [read1 a0 hi0, read1 a1 hi1]
      show [[Short.value o D.K (a0.toList.getD _ 0) (a1.toList.getD _ 0)]] = [[z.val]]
      rw [hY])
    hx (buffer?_x1 S) (fun cs => by simp [hd]; omega)
    (fun cs y hy => by
      simp only [List.mem_singleton] at hy
      subst hy
      simpa [Size.eval, hK] using (ZMod.val_lt z).trans_le D.q_le)
  rw [h]
  change H.coins 0 >>= _ = _
  rw [h0]
  simp only [LawfulFailure.pure_eq, pure_bind, hd, wr_X g hp]

/-! ### Loops of word operations -/

def iter {α : Type} (φ : ℕ → α → α) (a : α) : ℕ → α
  | 0 => a
  | n + 1 => φ n (iter φ a n)

theorem loopX {i : String} {n : Size} {b : Node} {E : String → ℕ} {s : Store} {M L : ℕ}
    (hn : n.eval κ E = M) (hM : 0 < M)
    (φ : ℕ → (ℕ → ZMod D.q) → (ℕ → ZMod D.q)) (g : ℕ → ZMod D.q)
    (hx : s.lookup "x1" = some (X D L g))
    (step : ∀ t < M, ∀ s' : Store, (∀ x, x ≠ "x1" → s'.lookup x = s.lookup x) →
      ∀ g', s'.lookup "x1" = some (X D L g') →
      b.run (explutCircuit S) κ H (bindVar E i t) s' = pure (s'.put "x1" (X D L (φ t g')))) :
    Node.run (explutCircuit S) κ H (.loop i n b) E s = pure (s.put "x1" (X D L (iter φ g M))) :=
  TrapSetup.exactLoop S κ H hn hM (fun t => X D L (iter φ g t)) hx
    (fun t ht s' fr h => step t ht s' fr _ h)


/-! ### The word functions computed by the nodes -/

/-- A word of an input array, as an element of `ℤ_q`. -/
def wd (D : Dims) (a : Array ℕ) (p : ℕ) : ZMod D.q := ((a.toList.getD p 0 : ℕ) : ZMod D.q)

def cellφ (D : Dims) (u v : Array ℕ) (j k ci cj : ℕ) (g : ℕ → ZMod D.q) : ℕ → ZMod D.q :=
  let g1 := Function.update g (D.K * D.N + 2 * D.N)
    (wd D v ((k * D.K + j) * D.N + ci) * wd D u (k * D.N + cj))
  Function.update g1 (D.K * D.N + (ci + cj)) (g1 (D.K * D.N + (ci + cj)) + g1 (D.K * D.N + 2 * D.N))

def gridφ (D : Dims) (u v : Array ℕ) (j M : ℕ) (g : ℕ → ZMod D.q) : ℕ → ZMod D.q :=
  iter (fun k g => iter (fun ci g => iter (fun cj g => cellφ D u v j k ci cj g) g D.N) g D.N) g M

def foldφ (D : Dims) (j : ℕ) (g : ℕ → ZMod D.q) : ℕ → ZMod D.q :=
  iter (fun zi g => Function.update g (j * D.N + zi)
    (g (D.K * D.N + zi) - g (D.K * D.N + D.N + zi))) g D.N

def clearφ (D : Dims) (g : ℕ → ZMod D.q) : ℕ → ZMod D.q :=
  iter (fun zi g => Function.update g (D.K * D.N + zi)
    (g (D.K * D.N + zi) - g (D.K * D.N + zi))) g (2 * D.N + 1)

def roundφ (D : Dims) (u v : Array ℕ) (M j : ℕ) (g : ℕ → ZMod D.q) : ℕ → ZMod D.q :=
  clearφ D (foldφ D j (gridφ D u v j M g))

theorem bv_ne {E : String → ℕ} {x y : String} (h : x ≠ y) (k : ℕ) : bindVar E y k x = E x := by
  simp [bindVar, h]

theorem bv_eq {E : String → ℕ} (x : String) (k : ℕ) : bindVar E x k x = k := by simp [bindVar]

theorem getD_le {a : Array ℕ} {B i : ℕ} (h : ∀ y ∈ a.toList, y ≤ B) : a.toList.getD i 0 ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < a.toList.length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]; exact h _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (by omega)]; exact Nat.zero_le _

/-! ### The runs of the nodes -/

section Runs

variable {s : Store} {u v : Array ℕ} {L : ℕ}

include h0 in
theorem cell_run {j k ci cj : ℕ} {g : ℕ → ZMod D.q}
    (hN : E "N" = D.N) (hK : E "K" = D.K) (ej : E "j" = j) (ek : E "k" = k)
    (eci : E "ci" = ci) (ecj : E "cj" = cj)
    (hu : s.lookup "mpk" = some u) (hv : s.lookup "tr" = some v)
    (hiu : k * D.N + cj < u.size) (hiv : (k * D.K + j) * D.N + ci < v.size)
    (hwu : ∀ y ∈ u.toList, y < 2 ^ D.K) (hwv : ∀ y ∈ v.toList, y < 2 ^ D.K)
    (hbit : ∀ y ∈ v.toList, y ≤ 1)
    (hx : s.lookup "x1" = some (X D L g)) (hL : D.K * D.N + 2 * D.N < L)
    (hc : ci + cj < 2 * D.N) :
    Node.run (explutCircuit S) κ H cell E s = pure (s.put "x1" (X D L (cellφ D u v j k ci cj g))) := by
  have itr : trI.eval κ E = (k * D.K + j) * D.N + ci := by
    simp [trI, Index.eval, Size.eval, hN, hK, ej, ek, eci]; ring
  have imp : mpkI.eval κ E = k * D.N + cj := by
    simp [mpkI, Index.eval, Size.eval, hN, ek, ecj]; ring
  have isl : slotI.eval κ E = D.K * D.N + 2 * D.N := by
    simp [slotI, Index.eval, Size.eval, hN, hK]
  have ibk : bucketI.eval κ E = D.K * D.N + (ci + cj) := by
    simp [bucketI, Index.eval, Size.eval, hN, hK, eci, ecj]
  let z := wd D v ((k * D.K + j) * D.N + ci) * wd D u (k * D.N + cj)
  let g1 := Function.update g (D.K * D.N + 2 * D.N) z
  have r1 := wcall (D := D) S κ H h0 .times (r0 := ⟨"tr", trI⟩) (r1 := ⟨"mpk", mpkI⟩) (d := slotI)
    (E := E) (s := s) (L := L) (g := g) (z := z) hK hv (by rw [itr]; exact hiv) hwv
    hu (by rw [imp]; exact hiu) hwu hx isl hL (by
      rw [itr, imp, value_bit D.hK (getD_le hbit)]; rfl)
  have hx1 : (s.put "x1" (X D L g1)).lookup "x1" = some (X D L g1) :=
    lookup_put_self' _ _ _ (by rw [hx]; rfl)
  have r2 := wcall (D := D) S κ H h0 .plus (r0 := ⟨"x1", bucketI⟩) (r1 := ⟨"x1", slotI⟩)
    (d := bucketI) (E := E) (s := s.put "x1" (X D L g1)) (L := L) (g := g1)
    (z := g1 (D.K * D.N + (ci + cj)) + g1 (D.K * D.N + 2 * D.N))
    hK hx1 (by rw [ibk]; simp; omega) (X_lt _ _) hx1 (by rw [isl]; simp; omega) (X_lt _ _)
    hx1 ibk (by omega) (by
      rw [ibk, isl, X_getD _ (by omega), X_getD _ hL]
      exact Short.plus_eq D.K_pos _ _)
  rw [cell, Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  erw [r1]
  simp only [LawfulFailure.pure_eq, pure_bind]
  erw [r2]
  rw [put_put']
  simp only [LawfulFailure.pure_eq]
  rfl

include h0 in
theorem grid_run {j M : ℕ} {g : ℕ → ZMod D.q}
    (hN : E "N" = D.N) (hK : E "K" = D.K) (ej : E "j" = j) (hM : E "mb" = M) (hMp : 0 < M)
    (hj : j < D.K)
    (hu : s.lookup "mpk" = some u) (hv : s.lookup "tr" = some v)
    (hsu : M * D.N ≤ u.size) (hsv : M * D.K * D.N ≤ v.size)
    (hwu : ∀ y ∈ u.toList, y < 2 ^ D.K) (hwv : ∀ y ∈ v.toList, y < 2 ^ D.K)
    (hbit : ∀ y ∈ v.toList, y ≤ 1)
    (hx : s.lookup "x1" = some (X D L g)) (hL : D.K * D.N + 2 * D.N < L) :
    Node.run (explutCircuit S) κ H grid E s = pure (s.put "x1" (X D L (gridφ D u v j M g))) := by
  unfold grid gridφ
  refine loopX S κ H (by simp only [Size.eval]; exact hM) hMp _ g hx ?_
  intro k hk s1 fr1 g1 hx1
  refine loopX S κ H (by simp [Size.eval, bv_ne, hN]) D.N_pos _ g1 hx1 ?_
  intro ci hci s2 fr2 g2 hx2
  refine loopX S κ H (by simp [Size.eval, bv_ne, hN]) D.N_pos _ g2 hx2 ?_
  intro cj hcj s3 fr3 g3 hx3
  have hk' : k * D.N + cj < u.size := by
    have := Nat.mul_le_mul_right D.N (show k + 1 ≤ M by omega)
    rw [Nat.succ_mul] at this; omega
  have hv' : (k * D.K + j) * D.N + ci < v.size := by
    have h1 := Nat.mul_le_mul_right D.N (show k * D.K + j + 1 ≤ M * D.K by
      have := Nat.mul_le_mul_right D.K (show k + 1 ≤ M by omega)
      rw [Nat.succ_mul] at this; omega)
    rw [Nat.succ_mul] at h1; omega
  exact cell_run S κ H h0 (by simp [bindVar, hN]) (by simp [bindVar, hK])
    (by simp [bindVar, ej]) (by simp [bindVar]) (by simp [bindVar]) (by simp [bindVar])
    (by rw [fr3 _ (by decide), fr2 _ (by decide), fr1 _ (by decide), hu])
    (by rw [fr3 _ (by decide), fr2 _ (by decide), fr1 _ (by decide), hv])
    hk' hv' hwu hwv hbit hx3 hL (by omega)

include h0 in
theorem fold_run {j : ℕ} {g : ℕ → ZMod D.q}
    (hN : E "N" = D.N) (hK : E "K" = D.K) (ej : E "j" = j) (hj : j < D.K)
    (hx : s.lookup "x1" = some (X D L g)) (hL : D.K * D.N + 2 * D.N < L) :
    Node.run (explutCircuit S) κ H fold E s = pure (s.put "x1" (X D L (foldφ D j g))) := by
  unfold fold foldφ
  refine loopX S κ H (by simp only [Size.eval]; exact hN) D.N_pos _ g hx ?_
  intro zi hz s1 fr1 g1 hx1
  have hjN : j * D.N + D.N ≤ D.K * D.N := by
    have := Nat.mul_le_mul_right D.N (show j + 1 ≤ D.K by omega)
    rwa [Nat.succ_mul] at this
  have e : ∀ x, x ≠ "zi" → bindVar E "zi" zi x = E x := fun x h => bv_ne h zi
  have ilo : loI.eval κ (bindVar E "zi" zi) = D.K * D.N + zi := by
    simp [loI, Index.eval, Size.eval, bindVar, hN, hK]
  have ihi : hiI.eval κ (bindVar E "zi" zi) = D.K * D.N + D.N + zi := by
    simp [hiI, Index.eval, Size.eval, bindVar, hN, hK]
  have iout : outI.eval κ (bindVar E "zi" zi) = j * D.N + zi := by
    simp [outI, Index.eval, Size.eval, bindVar, hN, ej]; ring
  exact wcall (D := D) S κ H h0 .minus (r0 := ⟨"x1", loI⟩) (r1 := ⟨"x1", hiI⟩) (d := outI)
    (by simp [bindVar, hK]) hx1 (by rw [ilo]; simp; omega) (X_lt _ _)
    hx1 (by rw [ihi]; simp; omega) (X_lt _ _) hx1 iout (by omega) (by
      rw [ilo, ihi, X_getD _ (by omega), X_getD _ (by omega)]
      exact Short.minus_eq D.K_pos _ _)

include h0 in
theorem clear_run {g : ℕ → ZMod D.q}
    (hN : E "N" = D.N) (hK : E "K" = D.K)
    (hx : s.lookup "x1" = some (X D L g)) (hL : D.K * D.N + 2 * D.N < L) :
    Node.run (explutCircuit S) κ H clear E s = pure (s.put "x1" (X D L (clearφ D g))) := by
  unfold clear clearφ
  refine loopX S κ H (by simp [Size.eval, hN]) (by omega) _ g hx ?_
  intro zi hz s1 fr1 g1 hx1
  have ilo : loI.eval κ (bindVar E "zi" zi) = D.K * D.N + zi := by
    simp [loI, Index.eval, Size.eval, bindVar, hN, hK]
  exact wcall (D := D) S κ H h0 .minus (r0 := ⟨"x1", loI⟩) (r1 := ⟨"x1", loI⟩) (d := loI)
    (by simp [bindVar, hK]) hx1 (by rw [ilo]; simp; omega) (X_lt _ _)
    hx1 (by rw [ilo]; simp; omega) (X_lt _ _) hx1 ilo (by omega) (by
      rw [ilo, X_getD _ (by omega)]
      exact Short.minus_eq D.K_pos _ _)

include h0 in
theorem product_runX {M : ℕ} (hN : E "N" = D.N) (hK : E "K" = D.K) (hM : E "mb" = M)
    (hMp : 0 < M)
    (hu : s.lookup "mpk" = some u) (hv : s.lookup "tr" = some v)
    (hsu : M * D.N ≤ u.size) (hsv : M * D.K * D.N ≤ v.size)
    (hwu : ∀ y ∈ u.toList, y < 2 ^ D.K) (hwv : ∀ y ∈ v.toList, y < 2 ^ D.K)
    (hbit : ∀ y ∈ v.toList, y ≤ 1)
    (hx : s.lookup "x1" = some (X D L 0)) (hL : D.K * D.N + 2 * D.N < L) :
    Node.run (explutCircuit S) κ H product E s =
      pure (s.put "x1" (X D L (iter (roundφ D u v M) 0 D.K))) := by
  unfold product
  refine loopX S κ H (by simp only [Size.eval]; exact hK) D.K_pos _ 0 hx ?_
  intro j hj s1 fr1 g1 hx1
  have hu1 : s1.lookup "mpk" = some u := by rw [fr1 _ (by decide), hu]
  have hv1 : s1.lookup "tr" = some v := by rw [fr1 _ (by decide), hv]
  have eN : bindVar E "j" j "N" = D.N := by simp [bindVar, hN]
  have eK : bindVar E "j" j "K" = D.K := by simp [bindVar, hK]
  have ej : bindVar E "j" j "j" = j := bv_eq _ _
  have rg := grid_run S κ H h0 (L := L) (g := g1) eN eK ej (by simp [bindVar, hM]) hMp hj
    hu1 hv1 hsu hsv hwu hwv hbit hx1 hL
  have hx2 : (s1.put "x1" (X D L (gridφ D u v j M g1))).lookup "x1" =
      some (X D L (gridφ D u v j M g1)) := lookup_put_self' _ _ _ (by rw [hx1]; rfl)
  have rf := fold_run S κ H h0 eN eK ej hj hx2 hL
  have hx3 : ((s1.put "x1" (X D L (gridφ D u v j M g1))).put "x1"
      (X D L (foldφ D j (gridφ D u v j M g1)))).lookup "x1" =
      some (X D L (foldφ D j (gridφ D u v j M g1))) := lookup_put_self' _ _ _ (by rw [hx2]; rfl)
  have rc := clear_run S κ H h0 eN eK hx3 hL
  rw [Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  rw [rg]
  simp only [LawfulFailure.pure_eq, pure_bind]
  rw [rf]
  simp only [LawfulFailure.pure_eq, pure_bind]
  rw [rc, put_put', put_put']
  simp only [LawfulFailure.pure_eq]
  rfl

end Runs


/-! ### What the word functions compute -/

section Math

open EncRun.Schoolbook (coeff row rows)
open Finset

variable (D) (u v : Array ℕ) (M : ℕ)

/-- Ring `k` of `Ā` and ring `r` of `T`, read as in `x1Of`. -/
def Ar (k : ℕ) : Rg D := relems D.N D.K (u.toList.take (M * D.N)) k
def Tr (r : ℕ) : Rg D := relems D.N D.K (v.toList.take (M * D.K * D.N)) r
/-- Ring `c` of `Ā T`. -/
def Pr (c : ℕ) : Rg D := ∑ i ∈ range M, Ar D u M i * Tr D v M (i * D.K + c)

/-- `x1` after `j` rounds. -/
def Fr (j p : ℕ) : ZMod D.q := if p < j * D.N then coeff (Pr D u v M (p / D.N)) (p % D.N) else 0

/-- The buckets of `g` hold `w`, and `g` agrees with `h` outside the buckets and the slot. -/
def Bk (g w h : ℕ → ZMod D.q) : Prop :=
  (∀ t < 2 * D.N, g (D.K * D.N + t) = w t) ∧
    ∀ p, p < D.K * D.N ∨ D.K * D.N + 2 * D.N < p → g p = h p

variable {D u v M}

theorem coeff_relems_take (L : List ℕ) {n k i : ℕ} (hi : i < D.N) (h : k * D.N + i < n) :
    coeff (relems D.N D.K (L.take n) k : Rg D) i = ((L.getD (k * D.N + i) 0 : ℕ) : ZMod D.q) := by
  rw [coeff, dif_pos hi]
  simp only [relems, relem, Negacyclic.coeffs_ofCoeffs, List.getD_eq_getElem?_getD,
    List.getElem?_drop, List.getElem?_take, h, if_true]

theorem coeff_A {k cj : ℕ} (hk : k < M) (hc : cj < D.N) :
    coeff (Ar D u M k) cj = wd D u (k * D.N + cj) := by
  have : k * D.N + cj < M * D.N := by
    have := Nat.mul_le_mul_right D.N (show k + 1 ≤ M by omega)
    rw [Nat.succ_mul] at this; omega
  exact coeff_relems_take _ hc this

theorem coeff_T {j k ci : ℕ} (hk : k < M) (hj : j < D.K) (hc : ci < D.N) :
    coeff (Tr D v M (k * D.K + j)) ci = wd D v ((k * D.K + j) * D.N + ci) := by
  have : (k * D.K + j) * D.N + ci < M * D.K * D.N := by
    have h1 := Nat.mul_le_mul_right D.N (show k * D.K + j + 1 ≤ M * D.K by
      have := Nat.mul_le_mul_right D.K (show k + 1 ≤ M by omega)
      rw [Nat.succ_mul] at this; omega)
    rw [Nat.succ_mul] at h1; omega
  exact coeff_relems_take _ hc this

theorem cell_bk {j k ci cj : ℕ} {g w h : ℕ → ZMod D.q} (hb : Bk D g w h) (hc : ci + cj < 2 * D.N) :
    Bk D (cellφ D u v j k ci cj g) (fun t => w t + if ci + cj = t then
      wd D v ((k * D.K + j) * D.N + ci) * wd D u (k * D.N + cj) else 0) h := by
  obtain ⟨hw, hh⟩ := hb
  constructor
  · intro t ht
    simp only [cellφ]
    by_cases e : ci + cj = t
    · subst e
      simp [Function.update_of_ne (show D.K * D.N + (ci + cj) ≠ D.K * D.N + 2 * D.N by omega), hw _ ht]
    · rw [Function.update_of_ne (show D.K * D.N + t ≠ D.K * D.N + (ci + cj) by omega),
        Function.update_of_ne (show D.K * D.N + t ≠ D.K * D.N + 2 * D.N by omega), hw _ ht]
      simp [e]
  · intro p hp
    simp only [cellφ]
    rw [Function.update_of_ne (show p ≠ D.K * D.N + (ci + cj) by omega),
      Function.update_of_ne (show p ≠ D.K * D.N + 2 * D.N by omega), hh p hp]

theorem cells_bk {j k ci : ℕ} (hk : k < M) (hj : j < D.K) (hci : ci < D.N)
    {g w h : ℕ → ZMod D.q} (hb : Bk D g w h) {c : ℕ} (hc : c ≤ D.N) :
    Bk D (iter (fun cj g => cellφ D u v j k ci cj g) g c)
      (fun t => w t + row (Tr D v M (k * D.K + j)) (Ar D u M k) ci c t) h := by
  induction c with
  | zero => simpa [iter, row] using hb
  | succ c ih =>
    have h1 := cell_bk (u := u) (v := v) (j := j) (k := k) (ci := ci) (cj := c)
      (ih (by omega)) (by omega)
    refine ⟨fun t ht => ?_, h1.2⟩
    rw [iter, h1.1 t ht]
    simp only [row, sum_range_succ, coeff_A hk (show c < D.N by omega), coeff_T hk hj hci]
    ring

theorem rows_bk {j k : ℕ} (hk : k < M) (hj : j < D.K)
    {g w h : ℕ → ZMod D.q} (hb : Bk D g w h) {c : ℕ} (hc : c ≤ D.N) :
    Bk D (iter (fun ci g => iter (fun cj g => cellφ D u v j k ci cj g) g D.N) g c)
      (fun t => w t + rows (Tr D v M (k * D.K + j)) (Ar D u M k) c t) h := by
  induction c with
  | zero => simpa [iter, rows] using hb
  | succ c ih =>
    have h1 := cells_bk (u := u) (v := v) hk hj (show c < D.N by omega) (ih (by omega)) le_rfl
    refine ⟨fun t ht => ?_, h1.2⟩
    rw [iter, h1.1 t ht]
    simp only [rows, sum_range_succ]
    ring

theorem grid_bk {j : ℕ} (hj : j < D.K) {g w h : ℕ → ZMod D.q} (hb : Bk D g w h) {c : ℕ}
    (hc : c ≤ M) :
    Bk D (iter (fun k g => iter (fun ci g => iter (fun cj g => cellφ D u v j k ci cj g) g D.N)
        g D.N) g c)
      (fun t => w t + ∑ k ∈ range c, rows (Tr D v M (k * D.K + j)) (Ar D u M k) D.N t) h := by
  induction c with
  | zero => simpa [iter] using hb
  | succ c ih =>
    have h1 := rows_bk (u := u) (v := v) (show c < M by omega) hj (ih (by omega)) le_rfl
    refine ⟨fun t ht => ?_, h1.2⟩
    rw [iter, h1.1 t ht]
    simp only [sum_range_succ]
    ring

theorem fold_eq' {j : ℕ} (hj : j < D.K) {g w h : ℕ → ZMod D.q} (hb : Bk D g w h) {c : ℕ}
    (hc : c ≤ D.N) (p : ℕ) :
    iter (fun zi g => Function.update g (j * D.N + zi)
      (g (D.K * D.N + zi) - g (D.K * D.N + D.N + zi))) g c p =
      if j * D.N ≤ p ∧ p < j * D.N + c then w (p - j * D.N) - w (p - j * D.N + D.N) else g p := by
  have hjN : j * D.N + D.N ≤ D.K * D.N := by
    have := Nat.mul_le_mul_right D.N (show j + 1 ≤ D.K by omega)
    rwa [Nat.succ_mul] at this
  induction c generalizing p with
  | zero => simp [iter]
  | succ c ih =>
    simp only [iter]
    rw [ih (by omega) (D.K * D.N + c), ih (by omega) (D.K * D.N + D.N + c),
      if_neg (by omega), if_neg (by omega), hb.1 c (by omega),
      show D.K * D.N + D.N + c = D.K * D.N + (c + D.N) by ring, hb.1 (c + D.N) (by omega)]
    by_cases e : p = j * D.N + c
    · subst e
      simp
    · rw [Function.update_of_ne e, ih (by omega) p]
      by_cases h1 : j * D.N ≤ p ∧ p < j * D.N + c
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]

theorem clear_eq' {g : ℕ → ZMod D.q} {c : ℕ} (p : ℕ) :
    iter (fun zi g => Function.update g (D.K * D.N + zi)
      (g (D.K * D.N + zi) - g (D.K * D.N + zi))) g c p =
      if D.K * D.N ≤ p ∧ p < D.K * D.N + c then 0 else g p := by
  induction c generalizing p with
  | zero => simp [iter]
  | succ c ih =>
    simp only [iter]
    by_cases e : p = D.K * D.N + c
    · subst e; simp
    · rw [Function.update_of_ne e, ih p]
      by_cases h1 : D.K * D.N ≤ p ∧ p < D.K * D.N + c
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]

theorem coeff_sum {ι : Type} (s : Finset ι) (f : ι → Rg D) (i : ℕ) :
    coeff (∑ a ∈ s, f a) i = ∑ a ∈ s, coeff (f a) i := by
  unfold coeff
  split
  · rw [Negacyclic.coeffs_sum, Finset.sum_apply]
  · simp

theorem coeff_P {j z : ℕ} (hz : z < D.N) :
    coeff (Pr D u v M j) z = ∑ k ∈ range M, rows (Tr D v M (k * D.K + j)) (Ar D u M k) D.N z -
      ∑ k ∈ range M, rows (Tr D v M (k * D.K + j)) (Ar D u M k) D.N (z + D.N) := by
  rw [Pr, coeff_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_comm, coeff, dif_pos hz]
  exact EncRun.Schoolbook.product _ _ ⟨z, hz⟩

theorem round_eq {j : ℕ} (hj : j < D.K) :
    roundφ D u v M j (Fr D u v M j) = Fr D u v M (j + 1) := by
  have hjN : j * D.N + D.N ≤ D.K * D.N := by
    have := Nat.mul_le_mul_right D.N (show j + 1 ≤ D.K by omega)
    rwa [Nat.succ_mul] at this
  have h0 : Bk D (Fr D u v M j) (fun _ => 0) (Fr D u v M j) :=
    ⟨fun t _ => by simp [Fr]; omega, fun _ _ => rfl⟩
  have hg := grid_bk (u := u) (v := v) hj h0 (le_refl M)
  funext p
  unfold roundφ clearφ foldφ gridφ
  rw [clear_eq', fold_eq' hj hg le_rfl]
  by_cases h1 : D.K * D.N ≤ p ∧ p < D.K * D.N + (2 * D.N + 1)
  · rw [if_pos h1]
    simp [Fr, Nat.add_mul]; omega
  rw [if_neg h1]
  by_cases h2 : j * D.N ≤ p ∧ p < j * D.N + D.N
  · rw [if_pos h2]
    have hz : p - j * D.N < D.N := by omega
    have hdiv : p / D.N = j :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)
    have hmod : p % D.N = p - j * D.N := by
      have := Nat.div_add_mod p D.N
      rw [hdiv] at this
      rw [Nat.mul_comm] at this; omega
    rw [Fr, if_pos (by rw [Nat.add_mul, one_mul]; omega), hdiv, hmod, coeff_P hz]
    simp
  rw [if_neg h2, hg.2 p (by omega)]
  unfold Fr
  by_cases h3 : p < j * D.N
  · rw [if_pos h3, if_pos (by rw [Nat.add_mul]; omega)]
  · rw [if_neg h3, if_neg (by rw [Nat.add_mul, one_mul]; omega)]

theorem rounds_eq {n : ℕ} (hn : n ≤ D.K) : iter (roundφ D u v M) 0 n = Fr D u v M n := by
  induction n with
  | zero => funext p; simp [iter, Fr]
  | succ n ih => rw [iter, ih (by omega), round_eq (by omega)]

theorem final_eq :
    X D (2 * D.K * D.N) (Fr D u v M D.K) =
      wr (List.replicate (2 * D.K * D.N) 0).toArray 0
        (x1Of D.N D.K M (u.toList.take (M * D.N)) (v.toList.take (M * D.K * D.N))) := by
  have hx : x1Of D.N D.K M (u.toList.take (M * D.N)) (v.toList.take (M * D.K * D.N)) =
      (List.range (D.K * D.N)).map
        (fun p => (EncRun.Schoolbook.flat D (Pr D u v M) p).val % 2 ^ D.K) := by
    unfold x1Of
    rw [← EncRun.Schoolbook.scalar_list]
    exact EncRun.Schoolbook.flatten (D := D) (Pr D u v M) D.K
  have hl : (x1Of D.N D.K M (u.toList.take (M * D.N)) (v.toList.take (M * D.K * D.N))).length =
      D.K * D.N := by rw [hx]; simp
  unfold X wr
  congr 1
  apply List.ext_getElem
  · simp [hl]; ring_nf; omega
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.toList_toArray, List.take_zero,
    List.nil_append, zero_add, hl]
  by_cases hi : i < D.K * D.N
  · rw [List.getElem_append_left (by rw [hl]; exact hi)]
    simp only [hx, List.getElem_map, List.getElem_range, Fr, if_pos hi]
    rw [Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_le D.q_le)]
    rfl
  · rw [List.getElem_append_right (by rw [hl]; omega)]
    simp [Fr, hi]

end Math

/-! ### The drop-in replacement of the former `VecMat` loop -/

theorem three_le_K : 3 ≤ envG S κ "K" := by
  rw [env_K, envD_u]
  have := sixteen_le_unit S κ
  have h : 1 ≤ unit S κ * (envG S κ "b" + 16 + 4 * Nat.clog 2 (κ + 1)) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  omega

include h0 in
/-- **The trapdoor product of `setup`**, with the same conclusion as the former `VecMat` loop,
for a trapdoor of bits. -/
theorem product_run {N K : ℕ} (hn : envG S κ "N" = N) (hb : envG S κ "K" = K)
    {s : Store} {u v a : Array ℕ} (hu : s.lookup "mpk" = some u) (hv : s.lookup "tr" = some v)
    (ha : s.lookup "x1" = some a) (haz : a = (List.replicate (2*K*N) 0).toArray)
    (hsu : envG S κ "mb" * N ≤ u.size) (hsv : envG S κ "mb" * K * N ≤ v.size)
    (hwu : ∀ y ∈ u.toList, y < 2^K) (hwv : ∀ y ∈ v.toList, y < 2^K)
    (hbit : ∀ y ∈ v.toList, y ≤ 1) :
    Node.run (explutCircuit S) κ H product (envG S κ) s =
      pure (s.put "x1" (wr a 0 (x1Of N K (envG S κ "mb")
        (u.toList.take (envG S κ "mb"*N)) (v.toList.take (envG S κ "mb"*K*N))))) := by
  have h3 := three_le_K S κ
  rw [envD_N] at hn
  rw [envD_K] at hb h3
  subst hn hb
  have hM : 0 < envG S κ "mb" := by
    rw [env_mb, envD_u]
    have := sixteen_le_unit S κ
    omega
  have hL : (dims S κ).K * (dims S κ).N + 2 * (dims S κ).N <
      2 * (dims S κ).K * (dims S κ).N := by
    have := (dims S κ).N_pos
    have : 3 * (dims S κ).N ≤ (dims S κ).K * (dims S κ).N := Nat.mul_le_mul_right _ h3
    nlinarith
  have hx : s.lookup "x1" = some (X (dims S κ) (2 * (dims S κ).K * (dims S κ).N) 0) := by
    rw [ha, haz, X_zero]
  rw [product_runX S κ H h0 (envD_N S κ) (envD_K S κ) rfl hM hu hv hsu hsv hwu hwv hbit hx hL,
    rounds_eq le_rfl, final_eq, haz]


end TrapSetup

namespace SetupGadget

open TrapSetup

variable {D : Dims}

/-- With t entries installed, only the first coefficients of rings below t can be nonzero. -/
def row (D : Dims) (t p : ℕ) : ZMod D.q :=
  if p / D.N < t ∧ p % D.N = 0 then 2 ^ (p / D.N) else 0

theorem row_start (D : Dims) (t : ℕ) :
    row D (t+1) (t*D.N) = 2 ^ t ∧ row D t (t*D.N) = 0 := by
  simp [row, Nat.mul_div_cancel _ D.N_pos]

theorem extend (D : Dims) (t : ℕ) :
    Function.update (row D t) (t*D.N) (2 ^ t) = row D (t+1) := by
  funext p
  by_cases h : p = t * D.N
  · rw [h, Function.update_self, (row_start D t).1]
  rw [Function.update_of_ne h]
  have hne : p / D.N = t → p % D.N ≠ 0 := by
    intro he hz
    apply h
    simpa [he, hz] using (Nat.div_add_mod' p D.N).symm
  unfold row
  congr 1
  exact propext (by omega)

theorem seed_eq (D : Dims) :
    Function.update (0 : ℕ → ZMod D.q) 0 1 = row D 1 := by
  simpa [show row D 0 = 0 by funext p; simp [row]] using extend D 0

theorem clear_eq (D : Dims) :
    Function.update (row D (D.K+1)) (D.K*D.N) 0 = row D D.K := by
  rw [← extend, Function.update_idem, ← (row_start D D.K).2, Function.update_eq_self]

/-- Both halves agree with the old ScaleG result, coefficient for coefficient. -/
theorem row_eq (D : Dims) :
    X D (2 * D.K * D.N) (row D D.K) = (gRow D.N D.K).toArray := by
  unfold X gRow
  rw [Nat.one_mul]
  apply congrArg List.toArray
  symm
  refine ArithVecMatTM.rlist_eq' _ _ _ _ _ ?_
  intro r hr i hi
  have h1 : relem D.N D.K (rcoefs D.N D.K 1) = (1 : Rg D) := relem_coefsOf D 1
  have h0 : relem D.N D.K (List.replicate D.N 0) = (0 : Rg D) := by
    rw [← rcoefs_zero']
    exact relem_coefsOf D 0
  rw [Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
  simp only [relems, Nat.zero_mul, List.drop_zero, h1, one_mul]
  have hd : (r * D.N + i) / D.N = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ D.N_pos, Nat.div_eq_of_lt hi, zero_add]
  have hm : (r * D.N + i) % D.N = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  rw [row, hd, hm]
  by_cases h : r < D.K
  · rw [Nat.div_eq_of_lt h, Nat.zero_mul, List.drop_zero, relem_rcoefs_append D.K_pos,
      one_mul, Nat.mod_eq_of_lt h]
    simp only [gad, Negacyclic.coeffs_algebraMap, h, true_and]
    exact Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_le D.q_le)
  · have hd1 : r / D.K = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hd1, Nat.one_mul, List.drop_left' (by simp), h0]
    simp [h]

theorem space (D : Dims) : D.K * D.N < 2 * D.K * D.N :=
  Nat.mul_lt_mul_of_pos_right (by have := D.K_pos; omega) D.N_pos

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (H : Handler m) (h0 : H.coins 0 = pure [])

include h0 in
theorem write_const {E : String → ℕ} {s : Store} {g : ℕ → ZMod D.q} {L p : ℕ}
    {d : Index} {c : Size} {z : ZMod D.q}
    (hK : E "K" = D.K) (hc : c.eval κ E = z.val)
    (hx : s.lookup "g0" = some (X D L g)) (hd : d.eval κ E = p) (hp : p < L) :
    Node.run (explutCircuit S) κ H (.call ⟨Const, Const.tm⟩ ["K", c] [] [⟨"g0", d⟩]) E s =
      pure (s.put "g0" (X D L (Function.update g p z))) := by
  have hz := (ZMod.val_lt z).trans_le D.q_le
  have hpv : pvOf κ E ["K", c] = [D.K, z.val] := by simp [pvOf, Size.eval, hK, hc]
  have h := run_call_0_1 (explutCircuit S) κ H (op := ⟨Const, Const.tm⟩) (ps := ["K", c])
    (r := ⟨"g0", d⟩) (s := s) (env := E) (Y := fun _ => [z.val])
    (b := ⟨"g0", .mul "C2" "N", "K"⟩) rfl rfl rfl
    (fun _ => by rw [hpv]; exact congrArg (fun v => [[v]]) (Nat.mod_eq_of_lt hz))
    hx (buffer?_g0 S) (fun _ => by simp [hd]; omega)
    (fun _ y hy => by simpa [Size.eval, hK, List.mem_singleton.mp hy] using hz)
  rw [h]
  change H.coins 0 >>= _ = _
  rw [h0]
  simp only [LawfulFailure.pure_eq, pure_bind, hd, wr_X g hp]

include h0 in
theorem double_run {E : String → ℕ} {s : Store} {t : ℕ}
    (hN : E "N" = D.N) (hK : E "K" = D.K) (hj : E "j" = t) (ht : t < D.K)
    (hx : s.lookup "g0" = some (X D (2*D.K*D.N) (row D (t+1)))) :
    Node.run (explutCircuit S) κ H double E s =
      pure (s.put "g0" (X D (2*D.K*D.N) (row D (t+1+1)))) := by
  let a := X D (2*D.K*D.N) (row D (t+1))
  have hi : src.eval κ E = t * D.N := by simp [src, Index.eval, Size.eval, hN, hj, Nat.mul_comm]
  have hd : dst.eval κ E = (t+1) * D.N := by
    simp [dst, Index.eval, Size.eval, hN, hj, Nat.succ_mul, Nat.mul_comm, Nat.add_comm]
  have hp := (Nat.mul_le_mul_right D.N ht).trans_lt (space D)
  have hr := (Nat.mul_le_mul_right D.N ht.le).trans_lt (space D)
  have hread : src.eval κ E < a.size := by simpa [hi, a] using hr
  have hpv : pvOf κ E ["K"] = [D.K] := by simp [pvOf, Size.eval, hK]
  let z : ZMod D.q := 2 ^ (t+1)
  have hw : ∀ y ∈ (a.toList.drop (src.eval κ E)).take 1, y < 2 ^ D.K :=
    fun y hy => X_lt _ _ y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
  have h := run_call_2_1 (explutCircuit S) κ H (op := ⟨WordAdd, WordAdd.tm⟩) (ps := ["K"])
    (r0 := ⟨"g0", src⟩) (r1 := ⟨"g0", src⟩) (r := ⟨"g0", dst⟩) (s := s) (env := E)
    (p0 := pt "x" 1 "K") (p1 := pt "y" 1 "K") (Y := fun _ => [z.val])
    (a0 := a) (a1 := a) (a := a) (b := ⟨"g0", .mul "C2" "N", "K"⟩) rfl rfl
    hx (by rw [hpv]; exact hread) (by rw [hpv]; exact hw)
    hx (by rw [hpv]; exact hread) (by rw [hpv]; exact hw) rfl
    (fun _ => by
      rw [hpv]
      change WordAdd.meaning [D.K] [(a.toList.drop (src.eval κ E)).take 1,
        (a.toList.drop (src.eval κ E)).take 1] _ = _
      rw [read1 a hread, hi]
      unfold a
      rw [X_getD _ hr, (row_start D t).1]
      have he : z = (2 : ZMod D.q) ^ t + 2 ^ t := by unfold z; rw [pow_succ, mul_two]
      rw [he]
      exact congrArg (fun v => [[v]]) (Short.plus_eq D.K_pos _ _))
    hx (buffer?_g0 S) (fun _ => by simpa [a, hd] using hp)
    (fun _ y hy => by simpa [Size.eval, hK, List.mem_singleton.mp hy] using
      (ZMod.val_lt z).trans_le D.q_le)
  unfold double
  rw [h]
  change H.coins 0 >>= _ = _
  rw [h0]
  simp only [LawfulFailure.pure_eq, pure_bind, hd, a, wr_X _ hp, z, extend]

include h0 in
theorem doubles_run {E : String → ℕ} {s : Store}
    (hN : E "N" = D.N) (hK : E "K" = D.K) (hs : (s.lookup "g0").isSome) :
    Node.run (explutCircuit S) κ H doubles E (s.put "g0" (X D (2*D.K*D.N) (row D 1))) =
      pure (s.put "g0" (X D (2*D.K*D.N) (row D (D.K+1)))) := by
  let st := fun t => s.put "g0" (X D (2*D.K*D.N) (row D (t+1)))
  let go := fun u t => Node.run (explutCircuit S) κ H double (bindVar E "j" t) u
  rw [doubles, Node.run_loop, sev_var, hK]
  suffices h : ∀ t ≤ D.K, (List.range t).foldlM go (st 0) = pure (st t) from h _ le_rfl
  intro t
  induction t with
  | zero => intro _; simp only [List.range_zero, List.foldlM_nil, LawfulFailure.pure_eq]
  | succ t ih =>
    intro ht
    rw [List.range_succ, List.foldlM_append, ih (by omega)]
    simp only [List.foldlM_cons, List.foldlM_nil, LawfulFailure.pure_eq, pure_bind, bind_pure]
    unfold go st
    rw [double_run S κ H h0 (D := D) (E := bindVar E "j" t) (by simp [bindVar, hN]) (by simp [bindVar, hK])
      (by simp [bindVar]) ht (lookup_put_self' _ _ _ hs), put_put']
    simp only [LawfulFailure.pure_eq]

include h0 in
/-- The seed, K doublings and final clear change only g0. The final doubling
uses word K*N as scratch, which is in bounds by space. -/
theorem run {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} (hg : s.lookup "g0" = some (List.replicate (envG S κ "C2" * N) 0).toArray) :
    Node.run (explutCircuit S) κ H (.seq [seed, doubles, clear]) (envG S κ) s =
      pure (s.put "g0" (gRow N K).toArray) := by
  rw [envD_N] at hN
  rw [envD_K] at hK
  subst hN hK
  let D := dims S κ
  have hs : (s.lookup "g0").isSome := by rw [hg]; rfl
  have hx : s.lookup "g0" = some (X D (2*D.K*D.N) 0) := by
    rw [hg, env_C2, envD_K, X_zero]
  have hp : 0 < 2*D.K*D.N := Nat.zero_lt_of_lt (space D)
  have hseed := write_const S κ H h0 (D := D) (p := 0) (d := ⟨0, []⟩) (c := 1) (z := 1)
    (envD_K S κ) (by rw [size_eval_one, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt D.one_lt_q])
    hx rfl hp
  have hclear := write_const S κ H h0 (D := D) (d := spill) (c := 0) (z := 0)
    (g := row D (D.K+1)) (envD_K S κ) (by simp)
    (lookup_put_self' _ _ _ hs) (by simp [spill, Index.eval, Size.eval, envD_N, envD_K, D])
    (space D)
  rw [seed_eq] at hseed
  rw [clear_eq, row_eq, put_put'] at hclear
  simp only [Node.run_seq, Node.runAll_cons, Node.runAll_nil, bind_pure, LawfulFailure.pure_eq]
  unfold seed clear
  rw [hseed]
  simp only [LawfulFailure.pure_eq, pure_bind]
  rw [doubles_run S κ H h0 (envD_N S κ) (envD_K S κ) hs]
  simp only [LawfulFailure.pure_eq, pure_bind]
  simpa only [LawfulFailure.pure_eq] using hclear

include h0 in
theorem run_bind {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} (hg : s.lookup "g0" = some (List.replicate (envG S κ "C2" * N) 0).toArray)
    {α : Type} (k : Store → m α) :
    (Node.run (explutCircuit S) κ H seed (envG S κ) s >>= fun s₁ =>
      Node.run (explutCircuit S) κ H doubles (envG S κ) s₁ >>= fun s₂ =>
      Node.run (explutCircuit S) κ H clear (envG S κ) s₂ >>= k) =
    k (s.put "g0" (gRow N K).toArray) := by
  have h := congrArg (fun v : m Store => v >>= k) (run S κ H h0 hN hK hg)
  simpa only [Node.run_seq, Node.runAll_cons, Node.runAll_nil, bind_assoc,
    LawfulFailure.pure_eq, pure_bind] using h

end SetupGadget

namespace SetupTiles

open EncRun.Tiles

/-- Two adjacent writes have exactly the effect of writing the concatenation. -/
theorem wr_join (a : Array ℕ) (o : ℕ) (u v : List ℕ) (ho : o ≤ a.size) :
    wr (wr a o u) (o + u.length) v = wr a o (u ++ v) := by
  have ht : (a.toList.take o ++ u).length = o + u.length := by
    simp [Nat.min_eq_left ho]
  simp only [wr, List.toList_toArray, List.length_append]
  rw [List.take_left' ht, ← List.drop_drop, List.drop_left' ht, List.drop_drop,
    Nat.add_assoc, List.append_assoc (a.toList.take o) u v]

/-- The coins of the new ring may be an arbitrary list. Only the prefix
length is needed to align its first coefficient. -/
theorem uniform_join (N K k : ℕ) (x y : List Bool) (hx : x.length = k * (N * K)) :
    sampleCoefs N K (k+1) K (uCoef K) (x ++ y) =
      sampleCoefs N K k K (uCoef K) x ++ sampleCoefs N K 1 K (uCoef K) y := by
  rw [← Nat.mul_assoc] at hx
  simp only [sampleCoefs, Nat.succ_mul k, Nat.one_mul, List.range_add, List.map_append,
    List.map_map]
  congr 1
  · refine List.map_congr_left fun j hj => ?_
    rw [block_left hx y (List.mem_range.mp hj)]
  · refine List.map_congr_left fun j _ => ?_
    have eq : Samplers.block K (x ++ y) (k*N + j) = Samplers.block K y j := by
      unfold Samplers.block
      congr 1
      funext i
      simp only [Samplers.bit, List.getD_eq_getElem?_getD, Nat.mul_add,
        Nat.mul_comm K (k*N), ← hx, Nat.add_assoc, List.getElem?_append_right
          (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    simp only [Function.comp_apply, eq]

theorem trap_join (N K k : ℕ) (x y : List Bool) (hx : x.length = k * 1) :
    rlist N K (k+1) (fun j => bitVal (Samplers.bit (x ++ y) j)) =
      rlist N K k (fun j => bitVal (Samplers.bit x j)) ++
      rlist N K 1 (fun j => bitVal (Samplers.bit y j)) := by
  rw [Nat.mul_one] at hx
  subst k
  unfold rlist
  rw [List.range_succ, List.flatMap_append]
  congr 1
  · refine List.flatMap_congr fun j hj => ?_
    simp only [Samplers.bit, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (List.mem_range.mp hj)]
  · simp [Samplers.bit, List.getD_eq_getElem?_getD, List.getElem?_append_right]

variable (S κ : ℕ)
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (H : Handler m)

/-- Collapse the loop in the handler monad. An empty loop does no store
operation, so in that case require that putting back the current array
is redundant, even if the initial store contains duplicate keys. Give the
step the exact prefix written so far, so it can rely on an untouched suffix. -/
theorem run_draw (h0 : H.coins 0 = pure []) (hs : SplitCoins H)
    {s : Store} {buf : String} {a : Array ℕ} {sz : Size} {body : Node}
    {n N o w : ℕ} (F : ℕ → List Bool → List ℕ)
    (len : ∀ k x, (F k x).length = k * N)
    (join : ∀ k x y, x.length = k*w → F (k+1) (x ++ y) = F k x ++ F 1 y)
    (hn : sz.eval κ (envG S κ) = n)
    (ha : s.lookup buf = some a) (hb : o + n*N ≤ a.size)
    (hz : n = 0 → s.put buf a = s)
    (step : ∀ k < n, ∀ t : Store, ∀ b : Array ℕ, t.lookup buf = some b → b.size = a.size →
      ∀ x, b = wr a o (F k x) →
      Node.run (explutCircuit S) κ H body (bindVar (envG S κ) "tile" k) t =
        H.coins w >>= fun y => pure (t.put buf (wr b (o + k*N) (F 1 y)))) :
    Node.run (explutCircuit S) κ H (.loop "tile" sz body) (envG S κ) s =
      H.coins (n*w) >>= fun x => pure (s.put buf (wr a o (F n x))) := by
  let A := fun k x => wr a o (F k x)
  let state := fun k x => if k = 0 then s else s.put buf (A k x)
  have empty (x) : A 0 x = a := by
    have he : F 0 x = [] := List.length_eq_zero_iff.mp (by simp [len])
    simp [A, he, wr]
  have lookup (k x) : (state k x).lookup buf = some (A k x) := by
    unfold state
    split
    · subst k; rw [empty, ha]
    · exact lookup_put_self' _ _ _ (by rw [ha]; rfl)
  have size (k) (hk : k ≤ n) (x) : (A k x).size = a.size := by
    apply size_wr
    rw [len]
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right N hk) o) hb
  rw [Node.run_loop, hn]
  suffices h : ∀ k ≤ n,
      (List.range k).foldlM (fun t i =>
        Node.run (explutCircuit S) κ H body (bindVar (envG S κ) "tile" i) t) s =
      H.coins (k*w) >>= fun x => pure (state k x) by
    rw [h n le_rfl]
    refine congrArg (H.coins (n*w) >>= ·) (funext fun x => ?_)
    change pure (state n x) = pure (s.put buf (A n x))
    unfold state
    split
    · rename_i he; rw [he, empty, hz he]
    · rfl
  intro k hk
  induction k with
  | zero =>
    simp only [List.range_zero, List.foldlM_nil, Nat.zero_mul, h0, LawfulFailure.pure_eq, pure_bind]
    rfl
  | succ k ih =>
    have step' (x) := step k hk _ _ (lookup k x) (size k (by omega) x) x rfl
    simp only [List.range_succ, List.foldlM_append, ih (by omega), List.foldlM_cons,
      List.foldlM_nil, LawfulFailure.pure_eq, bind_pure, bind_assoc, pure_bind,
      step', Nat.succ_mul]
    apply hs
    intro x hx y
    have e := wr_join a o (F k x) (F 1 y) (by omega)
    rw [len, ← join k x y hx] at e
    simp only [state, A, Nat.succ_ne_zero, ite_false, e]
    split <;> simp only [put_put']

theorem mb_pos : 0 < envG S κ "mb" := by
  rw [envD_mb]
  change 0 < mbar S κ
  unfold mbar unit
  positivity

/-- A scalar sampler call with a positive stride, with the actual destination capacity and
element-width checks. The loop index may not change the base offset. -/
theorem run_one (op : Op) (buf : String) (len off stride : Size)
    (hbuf : (explutCircuit S).buffer? buf = some ⟨buf, len, "K"⟩)
    {N K w n : ℕ} (hN : 0 < N)
    (hstride : ∀ i, stride.eval κ (bindVar (envG S κ) "tile" i) = N)
    (hK : envG S κ "K" = K)
    (Y : List Bool → List ℕ)
    (hin : op.component.inputs = []) (hout : op.component.outputs.length = 1)
    (hreq : op.component.require [1,1,K] [] = true)
    (hY : ∀ cs, op.component.meaning [1,1,K] [] cs = [Y cs])
    (hr : op.component.randAt [1,1,K] = w)
    (hl : ∀ cs, (Y cs).length = 1) (hw : ∀ cs, ∀ z ∈ Y cs, z < 2^K)
    (hoff : ∀ i, off.eval κ (bindVar (envG S κ) "tile" i) = off.eval κ (envG S κ))
    {a : Array ℕ} (hb : off.eval κ (envG S κ) + n*N ≤ a.size)
    (k : ℕ) (hk : k < n) (s : Store) (b : Array ℕ)
    (ha : s.lookup buf = some b) (hsize : b.size = a.size) :
    Node.run (explutCircuit S) κ H (.call op [1,1,"K"] []
        [⟨buf, ⟨off, [("tile", stride)]⟩⟩]) (bindVar (envG S κ) "tile" k) s =
      H.coins w >>= fun y => pure (s.put buf (wr b (off.eval κ (envG S κ) + k*N) (Y y))) := by
  let E := bindVar (envG S κ) "tile" k
  have pv : pvOf κ E [1,1,"K"] = [1,1,K] := by
    simp [E, pvOf, Size.eval, bindVar, hK]
  have idx : (⟨off, [("tile", stride)]⟩ : Index).eval κ E =
      off.eval κ (envG S κ) + k*N := by
    unfold E Index.eval
    simp only [hoff, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hstride]
    simp [bindVar, Nat.mul_comm]
  have bound := Nat.mul_le_mul_right N hk
  rw [Nat.succ_mul] at bound
  have e := run_call_0_1 (explutCircuit S) κ H (op := op) (ps := [1,1,"K"])
    (r := ⟨buf, ⟨off, [("tile",stride)]⟩⟩) (s := s) (env := E)
    (Y := Y) (a := b) (b := ⟨buf,len,"K"⟩) hin hout
    (by rw [pv]; exact hreq) (fun cs => by rw [pv]; exact hY cs) ha hbuf
    (fun cs => by simp only [idx, hl]; omega)
    (fun cs z hz => by simpa [Size.eval, E, bindVar, hK] using hw cs z hz)
  simp only [pv, hr, idx] at e
  exact e

theorem run_uniform (h0 : H.coins 0 = pure []) (hs : SplitCoins H)
    (n off : Size) {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} {a : Array ℕ} (ha : s.lookup "mpk" = some a)
    (hb : off.eval κ (envG S κ) + n.eval κ (envG S κ) * N ≤ a.size)
    (hz : n.eval κ (envG S κ) = 0 → s.put "mpk" a = s)
    (hoff : ∀ i, off.eval κ (bindVar (envG S κ) "tile" i) = off.eval κ (envG S κ)) :
    Node.run (explutCircuit S) κ H (uniform n off) (envG S κ) s =
      H.coins (n.eval κ (envG S κ) * N * K) >>= fun cs =>
        pure (s.put "mpk" (wr a (off.eval κ (envG S κ))
          (sampleCoefs N K (n.eval κ (envG S κ)) K (uCoef K) cs))) := by
  let t := n.eval κ (envG S κ) * N
  have ht : (Size.mul n "N").eval κ (envG S κ) = t := by simp [t, Size.eval, hN]
  have hz' : t = 0 → s.put "mpk" a = s := by
    have hp : 0 < N := by rw [← hN, envD_N]; exact Dims.N_pos _
    intro h
    exact hz ((Nat.mul_eq_zero.mp h).resolve_right hp.ne')
  have flat : ∀ cs, sampleCoefs N K (n.eval κ (envG S κ)) K (uCoef K) cs =
      sampleCoefs 1 K t K (uCoef K) cs := by
    intro cs
    simp only [sampleCoefs, t, Nat.mul_one]
  simp only [flat]
  refine run_draw S κ H h0 hs (N := 1) (w := K) (fun k => sampleCoefs 1 K k K (uCoef K))
    (fun _ _ => length_sampleCoefs _ _ _ _ _ _) (by simpa only [Nat.one_mul] using uniform_join 1 K) ht ha
    (by rw [Nat.mul_one]; exact hb) hz' ?_
  intro k hk s b ha hsize _ _
  exact run_one S κ H ⟨SampleU, SampleU.tm⟩ "mpk" _ off 1 (buffer?_mpk S)
    (N := 1) (by decide) (fun _ => rfl) hK (sampleCoefs 1 K 1 K (uCoef K))
    rfl rfl rfl (fun _ => rfl) (by change 1*1*K = K; simp)
    (fun _ => by simp [length_sampleCoefs]) (sampleCoefs_lt _ _ _ _ _) hoff
    (a := a) (by rw [Nat.mul_one]; exact hb) k hk s b ha hsize

/-- A bit ring consists of the scalar sampler output followed by zeros.
The identity also holds when the modulus makes the coefficient of one zero. -/
theorem bit_padding {N : ℕ} (hp : 0 < N) (K : ℕ) (cs : List Bool) :
    (rlist N K 1 fun r => bitVal (Samplers.bit cs r)) =
      (rlist 1 K 1 fun r => bitVal (Samplers.bit cs r)) ++ List.replicate (N-1) 0 := by
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have eq (n : ℕ) (b : Bool) : rcoefs (n+1) K (bitVal b) =
      ((if b then (1 : ZMod (modQ K)) else 0).val % 2 ^ K) :: List.replicate n 0 := by
    rw [rcoefs, List.ofFn_succ]
    congr 1
    · cases b <;> simp [bitVal]
    · apply List.ext_getElem (by simp)
      intro i h1 h2
      cases b <;> simp [bitVal]
  simp [rlist, List.range_one, eq B, eq 0]

/-- After writing a prefix in a zero array, the next write can omit trailing zeros. -/
theorem wr_padding (L : ℕ) (u v : List ℕ) (d : ℕ) (h : u.length + v.length + d ≤ L) :
    let a := (List.replicate L 0).toArray
    wr (wr a 0 u) (0 + u.length) v =
      wr (wr a 0 u) (0 + u.length) (v ++ List.replicate d 0) := by
  dsimp only
  rw [wr_join _ _ _ _ (Nat.zero_le _), wr_join _ _ _ _ (Nat.zero_le _)]
  simp only [wr, List.take_zero, List.nil_append, Nat.zero_add,
    List.length_append, List.length_replicate, List.drop_replicate, List.append_assoc,
    List.replicate_append_replicate]
  rw [show L - (u.length + v.length) = d + (L - (u.length + (v.length + d))) by omega]

theorem run_trap (h0 : H.coins 0 = pure []) (hs : SplitCoins H)
    {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} {a : Array ℕ} (ha : s.lookup "tr" = some a)
    (hz : a = (List.replicate (envG S κ "Tn" * N) 0).toArray) :
    Node.run (explutCircuit S) κ H trap (envG S κ) s =
      H.coins (envG S κ "Tn") >>= fun cs =>
        pure (s.put "tr" (wr a 0 (rlist N K (envG S κ "Tn") fun r => bitVal (Samplers.bit cs r)))) := by
  have hp : 0 < envG S κ "Tn" := by
    rw [env_Tn, envD_K]
    exact Nat.mul_pos (mb_pos S κ) (Dims.K_pos _)
  have hpos : 0 < N := by rw [← hN, envD_N]; exact Dims.N_pos _
  have hb' : (0 : Size).eval κ (envG S κ) + envG S κ "Tn" * N ≤ a.size := by simp [hz]
  have e := run_draw S κ H h0 hs (sz := "Tn") (w := 1)
    (fun k cs => rlist N K k fun r => bitVal (Samplers.bit cs r))
    (fun _ _ => length_rlist _ _ _ _) (trap_join N K) rfl ha hb'
    (fun h => (Nat.ne_of_gt hp h).elim)
    (by
      intro k hk s b ha hsize x hprefix
      rw [run_one S κ H ⟨SampleBit, SampleBit.tm⟩ "tr" _ 0 "N" (buffer?_tr S)
        hpos (by simp [Size.eval, bindVar, hN]) hK
        (fun cs => rlist 1 K 1 fun r => bitVal (Samplers.bit cs r)) rfl rfl rfl
        (fun _ => rfl) rfl (fun _ => by simp) (fun _ => rlist_lt _ _ _ _)
        (fun _ => rfl) hb' k hk s b ha hsize]
      refine congrArg (H.coins 1 >>= ·) (funext fun y => ?_)
      rw [bit_padding hpos K y, hprefix, hz, size_eval_zero]
      change k < envG S κ "Tn" at hk
      have bound := Nat.mul_le_mul_right N hk
      rw [Nat.succ_mul] at bound
      have e := wr_padding (envG S κ "Tn" * N)
        (rlist N K k fun r => bitVal (Samplers.bit x r))
        (rlist 1 K 1 fun r => bitVal (Samplers.bit y r)) (N-1)
        (by simp only [length_rlist, Nat.one_mul]; omega)
      rw [length_rlist] at e
      rw [e])
  rw [Nat.mul_one] at e
  exact e

end SetupTiles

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
    (haz : a = (List.replicate (2*K*N) 0).toArray) (hbit : ∀ y ∈ v.toList, y ≤ 1) :
    Node.run (explutCircuit S) κ H TrapSetup.product (envG S κ) s =
      pure (s.put "x1" (wr a 0 (x1Of N K (envG S κ "mb") A T))) := by
  rw [TrapSetup.product_run S κ H hH0 hN hK hu hv ha haz hsu hsv hwu hwv hbit, hA, hT]

/-- The trapdoor has bit coefficients. -/
theorem rlist_bit_le (N K n : ℕ) (cs : List Bool) :
    ∀ y ∈ rlist N K n (fun r => bitVal (Samplers.bit cs r)), y ≤ 1 := by
  intro y hy
  simp only [rlist, List.mem_flatMap, rcoefs, List.mem_ofFn] at hy
  obtain ⟨r, -, i, rfl⟩ := hy
  refine (Nat.mod_le _ _).trans ?_
  cases Samplers.bit cs r
  · simp [bitVal]
  · by_cases hi : (i : ℕ) = 0
    · have e : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [e]
      simp [bitVal, ZMod.val_one_eq_one_mod, Nat.mod_le]
    · simp [bitVal, hi]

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
theorem run_setupBody (hs : EncRun.Tiles.SplitCoins H) {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K) {s : Store}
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
  rw [SetupTiles.run_uniform S κ H hH0 hs "mb" 0 hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl)
    (by simp only [List.size_toArray, List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, env_P, hN, hK, add_mul, mul_add, Nat.mul_assoc]; omega)
    (fun h => (Nat.ne_of_gt (SetupTiles.mb_pos S κ) h).elim) (fun _ => rfl)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two]
  congr 1; funext c1
  rw [wr_mid' (i := 0) (P := []) (Z := List.replicate ((envG S κ "mb") * N) 0) (Q := (List.replicate (K * N) 0) ++ (List.replicate ((envG S κ "BC") * N) 0) ++ (List.replicate ((envG S κ "J2" * envG S κ "M4") * N) 0) ++ (List.replicate ((κ * envG S κ "C2") * N) 0) ++ (List.replicate ((envG S κ "M4") * N) 0) ++ (List.replicate ((κ * envG S κ "AD") * N) 0) ++ (List.replicate ((envG S κ "b" * envG S κ "AD") * N) 0) ++ (List.replicate ((2) * N) 0))
    (by rw [hzero]; simp only [List.append_assoc, List.nil_append]) (rfl) (by simp [length_sampleCoefs])]
  rw [SetupTiles.run_trap S κ H hH0 hs hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl) rfl]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind]
  congr 1; funext c2
  rw [wr_all _ _ (by simp)]
  rw [SetupTiles.run_uniform S κ H hH0 hs "BC" (.mul "BC" "N") hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl)
    (by simp only [List.size_toArray, List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, env_P, hN, hK, add_mul, mul_add, Nat.mul_assoc]; omega)
    (by rw [sev_var, env_BC]; have := SetupTiles.mb_pos S κ; omega) (fun _ => rfl)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two]
  congr 1; funext c3
  rw [wr_mid' (i := envG S κ "BC" * envG S κ "N") (P := (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) ++ (List.replicate (K * N) 0)) (Z := List.replicate ((envG S κ "BC") * N) 0) (Q := (List.replicate ((envG S κ "J2" * envG S κ "M4") * N) 0) ++ (List.replicate ((κ * envG S κ "C2") * N) 0) ++ (List.replicate ((envG S κ "M4") * N) 0) ++ (List.replicate ((κ * envG S κ "AD") * N) 0) ++ (List.replicate ((envG S κ "b" * envG S κ "AD") * N) 0) ++ (List.replicate ((2) * N) 0))
    (by simp only [List.append_assoc, List.nil_append, List.append_nil]) (by simp only [List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, hN, hK]; ring) (by simp [length_sampleCoefs])]
  rw [SetupTiles.run_uniform S κ H hH0 hs (.mul "J2" "M4") (.mul "oH" "N") hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl)
    (by simp only [List.size_toArray, List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, env_P, hN, hK, add_mul, mul_add, Nat.mul_assoc]; omega)
    (fun _ => put_put' _ _ _ _) (fun _ => rfl)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two]
  congr 1; funext c4
  rw [wr_mid' (i := envG S κ "oH" * envG S κ "N") (P := (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) ++ (List.replicate (K * N) 0) ++ (sampleCoefs N K (envG S κ "BC") K (uCoef K) c3)) (Z := List.replicate ((envG S κ "J2" * envG S κ "M4") * N) 0) (Q := (List.replicate ((κ * envG S κ "C2") * N) 0) ++ (List.replicate ((envG S κ "M4") * N) 0) ++ (List.replicate ((κ * envG S κ "AD") * N) 0) ++ (List.replicate ((envG S κ "b" * envG S κ "AD") * N) 0) ++ (List.replicate ((2) * N) 0))
    (by simp only [List.append_assoc, List.nil_append, List.append_nil]) (by simp only [List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, hN, hK]; ring) (by simp [length_sampleCoefs])]
  rw [SetupTiles.run_uniform S κ H hH0 hs (.mul .kappa "C2") (.mul "oa" "N") hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl)
    (by simp only [List.size_toArray, List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, env_P, hN, hK, add_mul, mul_add, Nat.mul_assoc]; omega)
    (fun _ => put_put' _ _ _ _) (fun _ => rfl)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two]
  congr 1; funext c5
  rw [wr_mid' (i := envG S κ "oa" * envG S κ "N") (P := (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) ++ (List.replicate (K * N) 0) ++ (sampleCoefs N K (envG S κ "BC") K (uCoef K) c3) ++ (sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4)) (Z := List.replicate ((κ * envG S κ "C2") * N) 0) (Q := (List.replicate ((envG S κ "M4") * N) 0) ++ (List.replicate ((κ * envG S κ "AD") * N) 0) ++ (List.replicate ((envG S κ "b" * envG S κ "AD") * N) 0) ++ (List.replicate ((2) * N) 0))
    (by simp only [List.append_assoc, List.nil_append, List.append_nil]) (by simp only [List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, hN, hK]; ring) (by simp [length_sampleCoefs])]
  rw [SetupTiles.run_uniform S κ H hH0 hs "M4" (.mul "oA0" "N") hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl)
    (by simp only [List.size_toArray, List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, env_P, hN, hK, add_mul, mul_add, Nat.mul_assoc]; omega)
    (fun _ => put_put' _ _ _ _) (fun _ => rfl)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two]
  congr 1; funext c6
  rw [wr_mid' (i := envG S κ "oA0" * envG S κ "N") (P := (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) ++ (List.replicate (K * N) 0) ++ (sampleCoefs N K (envG S κ "BC") K (uCoef K) c3) ++ (sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4) ++ (sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5)) (Z := List.replicate ((envG S κ "M4") * N) 0) (Q := (List.replicate ((κ * envG S κ "AD") * N) 0) ++ (List.replicate ((envG S κ "b" * envG S κ "AD") * N) 0) ++ (List.replicate ((2) * N) 0))
    (by simp only [List.append_assoc, List.nil_append, List.append_nil]) (by simp only [List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, hN, hK]; ring) (by simp [length_sampleCoefs])]
  rw [SetupTiles.run_uniform S κ H hH0 hs (.mul .kappa "AD") (.mul "oAin" "N") hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl)
    (by simp only [List.size_toArray, List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, env_P, hN, hK, add_mul, mul_add, Nat.mul_assoc]; omega)
    (fun _ => put_put' _ _ _ _) (fun _ => rfl)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two]
  congr 1; funext c7
  rw [wr_mid' (i := envG S κ "oAin" * envG S κ "N") (P := (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) ++ (List.replicate (K * N) 0) ++ (sampleCoefs N K (envG S κ "BC") K (uCoef K) c3) ++ (sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4) ++ (sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5) ++ (sampleCoefs N K (envG S κ "M4") K (uCoef K) c6)) (Z := List.replicate ((κ * envG S κ "AD") * N) 0) (Q := (List.replicate ((envG S κ "b" * envG S κ "AD") * N) 0) ++ (List.replicate ((2) * N) 0))
    (by simp only [List.append_assoc, List.nil_append, List.append_nil]) (by simp only [List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, hN, hK]; ring) (by simp [length_sampleCoefs])]
  rw [SetupTiles.run_uniform S κ H hH0 hs (.mul "b" "AD") (.mul "oAaut" "N") hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl)
    (by simp only [List.size_toArray, List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, env_P, hN, hK, add_mul, mul_add, Nat.mul_assoc]; omega)
    (fun _ => put_put' _ _ _ _) (fun _ => rfl)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two]
  congr 1; funext c8
  rw [wr_mid' (i := envG S κ "oAaut" * envG S κ "N") (P := (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) ++ (List.replicate (K * N) 0) ++ (sampleCoefs N K (envG S κ "BC") K (uCoef K) c3) ++ (sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4) ++ (sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5) ++ (sampleCoefs N K (envG S κ "M4") K (uCoef K) c6) ++ (sampleCoefs N K (κ * envG S κ "AD") K (uCoef K) c7)) (Z := List.replicate ((envG S κ "b" * envG S κ "AD") * N) 0) (Q := (List.replicate ((2) * N) 0))
    (by simp only [List.append_assoc, List.nil_append, List.append_nil]) (by simp only [List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, hN, hK]; ring) (by simp [length_sampleCoefs])]
  rw [SetupTiles.run_uniform S κ H hH0 hs 2 (.mul "od" "N") hN hK (by simp (config := { decide := true, maxDischargeDepth := 8 }) only [lookup_put_ne', lookup_put_map, Option.map_some, hmpk, htr, hone, he10, hg0, hx1, hzbit, hwM, hsout] <;> rfl)
    (by simp only [List.size_toArray, List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, env_P, hN, hK, add_mul, mul_add, Nat.mul_assoc]; omega)
    (fun _ => put_put' _ _ _ _) (fun _ => rfl)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, sev_var, sev_mul, sev_add, sev_kappa, size_eval_zero, size_eval_two]
  congr 1; funext c9
  rw [wr_mid' (i := envG S κ "od" * envG S κ "N") (P := (sampleCoefs N K (envG S κ "mb") K (uCoef K) c1) ++ (List.replicate (K * N) 0) ++ (sampleCoefs N K (envG S κ "BC") K (uCoef K) c3) ++ (sampleCoefs N K (envG S κ "J2" * envG S κ "M4") K (uCoef K) c4) ++ (sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c5) ++ (sampleCoefs N K (envG S κ "M4") K (uCoef K) c6) ++ (sampleCoefs N K (κ * envG S κ "AD") K (uCoef K) c7) ++ (sampleCoefs N K (envG S κ "b" * envG S κ "AD") K (uCoef K) c8)) (Z := List.replicate ((2) * N) 0) (Q := [])
    (by simp only [List.append_assoc, List.nil_append, List.append_nil]) (by simp only [List.length_append, List.length_replicate, length_sampleCoefs, List.length_nil, env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_BC, hN, hK]; ring) (by simp [length_sampleCoefs])]

  simp only [List.append_assoc, List.append_nil]
  have hC2 : envG S κ "C2" = 2 * K := by rw [env_C2, hK]
  have hTn : envG S κ "Tn" = envG S κ "mb" * K := by rw [env_Tn, hK]
  -- Only g0 is written. Its second half is zero again before the product.
  rw [SetupGadget.run_bind S κ H hH0 hN hK (by
    simp (config := { decide := true, maxDischargeDepth := 8 }) only
      [lookup_put_ne', hg0])]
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
    (by rw [hC2]) (by simp only [List.toList_toArray]; exact rlist_bit_le _ _ _ _)]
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
  have hrun := run_setupBody S κ (Program.handler (ops := 0)) handler_coins_zero
    EncRun.Tiles.program_split hN hK l1 l2 l3 l4 l5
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
  have hbody : (explutCircuit S).body ⟨"setup", ["sin"], ["sout"], setupBody⟩ = setupBody := body_setup S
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
