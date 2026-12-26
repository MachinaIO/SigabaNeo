import PE.ExpLUT.ReductionSetupInit

/-!
# The setup of the attribute-hiding reduction: the run of `init`

`run_init`: from the initial store (the instance word in `r.x`, `r.xl`, every other own buffer
zero), `init` writes the instance coefficients `instCoefs`, the ring element `1`, `e₁₀`, `e₀₁`,
the gadget rows `gRow`, and the lengths `Lmpk`, `Lct`, `Lsk`, `1`; it needs the instance word to
fit the input region (`(Bridge.enc C.D inst).length ≤ C.Nx`).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AdvancedEncryption.ExpLUT.Red

open SigabaNeo SigabaNeo.Graph SigabaNeo.Graph.OracleXf Dim Arch
open SigabaNeo.Examples.Regev.Red (byName setAt)

namespace Stp

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)

/-- **A call without coins**, its outputs whole own buffers. -/
theorem run_call_own (op : Op) (ps : List Size) (ins outs : List Ref) (xs : List (List ℕ))
    (f : String → Array ℕ) (Z : Store) (env : String → ℕ)
    (hlen : ins.length = op.ir.inputs.length ∧ outs.length = op.ir.outputs.length)
    (hread : ((op.ir.inputs.zip ins).mapM fun (p, r) =>
        readRef kA (own C f Z) env r (p.count.eval 0 (op.ir.env (ps.map (·.eval kA env))))) =
      (pure xs : NB (List (List ℕ))))
    (hfit : (op.ir.inputs.zip xs).all (fun (p, x) =>
      x.all (· < 2 ^ p.width.eval 0 (op.ir.env (ps.map (·.eval kA env)))))= true)
    (hreq : op.ir.require (ps.map (·.eval kA env)) xs = true)
    (hrand : op.ir.randAt (ps.map (·.eval kA env)) = 0)
    (hys : (op.ir.meaning (ps.map (·.eval kA env)) xs []).length = outs.length)
    (hw : ∀ p ∈ outs.zip (op.ir.meaning (ps.map (·.eval kA env)) xs []),
      p.1.buf ∈ ownNames ∧ p.1.idx.eval kA env = 0 ∧ p.2.length = ownLen C p.1.buf ∧
        ∀ y ∈ p.2, y < 2 ^ ownWidth C p.1.buf)
    (hf : ∀ r ∈ outs, (f r.buf).size = ownLen C r.buf) :
    Node.run (rgraph C A kA a) kA HB (.call op ps ins outs) env (own C f Z) =
      pure (own C (writes f (outs.zip (op.ir.meaning (ps.map (·.eval kA env)) xs []))) Z) := by
  rw [Node.run]
  simp only [guardM, hlen, and_self, decide_true, ite_true, LawfulFailure.pure_eq, pure_bind,
    hread, hfit, hreq, hrand, HB_coins_zero, hys]
  exact foldlM_write_own C A kA a Z env _ hw f fun p hp => hf p.1 (List.of_mem_zip hp).1

/-! ### The initial store -/

/-- The instance word. -/
abbrev iw (inst : Bridge.CInst C.D) : List Bool := Bridge.enc C.D inst

/-- The own buffers of the initial store: the instance word in `r.x`, `r.xl`, zeros elsewhere. -/
def f0 (inst : Bridge.CInst C.D) : String → Array ℕ := fun x =>
  if x = "r.x" then (redInputs C inst).getD 0 #[]
  else if x = "r.xl" then (redInputs C inst).getD 1 #[]
  else Array.replicate (ownLen C x) 0

theorem redInputs_eq (inst : Bridge.CInst C.D) (hNx : (iw C inst).length ≤ C.Nx)
    (hW : C.Nx < 2 ^ C.W) :
    redInputs C inst = [(bitsToNats (iw C inst) ++
      List.replicate (C.Nx - (iw C inst).length) 0).toArray, #[(iw C inst).length]] := by
  simp [redInputs, SigabaNeo.Examples.Regev.Red.wordIn_bits C.Nx C.W _ hNx hW]; rfl

/-- The coefficients of the instance. -/
abbrev ic (inst : Bridge.CInst C.D) : List (List ℕ) := instCoefs C.D inst

theorem length_flatMap_coefs {α : Type} (D : Dims) (l : List α) (g : α → Rg D) :
    (l.flatMap fun c => coefsOf D (g c)).length = l.length * D.N := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ih]; ring

theorem length_flatMap_const {α : Type} (l : List α) (g : α → List ℕ) (L : ℕ)
    (h : ∀ x, (g x).length = L) : (l.flatMap g).length = l.length * L := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ih, h]; ring

theorem lt_flatMap {α : Type} (l : List α) (g : α → List ℕ) (B : ℕ)
    (h : ∀ x, ∀ y ∈ g x, y < B) : ∀ y ∈ l.flatMap g, y < B := by
  intro y hy
  simp only [List.mem_flatMap] at hy
  obtain ⟨c, -, hc⟩ := hy
  exact h c y hc

theorem lt_flatMap_coefs {α : Type} (D : Dims) (l : List α) (g : α → Rg D) :
    ∀ y ∈ l.flatMap (fun c => coefsOf D (g c)), y < 2 ^ D.K := by
  intro y hy
  simp only [List.mem_flatMap] at hy
  obtain ⟨c, -, hc⟩ := hy
  exact coefsOf_lt D _ y hc

theorem natsToBits_bitsToNats (w : List Bool) : natsToBits (bitsToNats w) = w := by
  simp [natsToBits, bitsToNats, Function.comp_def]

theorem meaning_parse (inst : Bridge.CInst C.D) (hNx : (iw C inst).length ≤ C.Nx) (env : String → ℕ) :
    ParseInst.meaning ([oc C "S", oc C "kk", oc C "Nx", oc C "Wq", .mul (oc C "BC") (oc C "N"),
        .mul (.mul (oc C "J2") (oc C "C2")) (oc C "N"), oc C "N", oc C "K"].map (·.eval kA env))
      [bitsToNats (iw C inst) ++ List.replicate (C.Nx - (iw C inst).length) 0,
        [(iw C inst).length]] [] = ic C inst := by
  have hX : (bitsToNats (iw C inst) ++ List.replicate (C.Nx - (iw C inst).length) 0).length =
      C.Nx := by simp [bitsToNats]; omega
  simp only [ParseInst, par, port, elem, List.map_cons, List.map_nil, Size.eval,
    List.getD_cons_zero, List.getD_cons_succ, List.headD_cons, Consts.oenv_S, Consts.oenv_kk,
    Consts.oenv_Nx]
  have hfit : fit C.Nx (bitsToNats (iw C inst) ++ List.replicate (C.Nx - (iw C inst).length) 0) =
      bitsToNats (iw C inst) ++ List.replicate (C.Nx - (iw C inst).length) 0 := by
    simp only [fit]; rw [List.take_append_of_le_length (le_of_eq hX.symm), List.take_of_length_le (le_of_eq hX)]
  have hq : qword C.Nx (bitsToNats (iw C inst) ++ List.replicate (C.Nx - (iw C inst).length) 0)
      (iw C inst).length = iw C inst := by
    rw [qword, hfit]
    simp only [natsToBits, bitsToNats, List.map_append, List.map_map, List.map_replicate]
    rw [show ((fun x : ℕ => x != 0) ∘ Bool.toNat) = id by funext b; cases b <;> rfl, List.map_id]
    simp
  rw [hq]
  show instCoefs (dims C.S C.κ) (Bridge.decode (dims C.S C.κ) (iw C inst)) = _
  rw [show dims C.S C.κ = C.D from rfl, Bridge.decode_enc]

theorem size_f0 (inst : Bridge.CInst C.D) (hNx : (iw C inst).length ≤ C.Nx) (hW : C.Nx < 2 ^ C.W) :
    ∀ x ∈ ownNames, (f0 C inst x).size = ownLen C x := by
  intro x _
  have hri := redInputs_eq C inst hNx hW
  unfold f0
  split_ifs with h1 h2
  · subst h1; simp [hri, len_x, Consts.oenv_Nx, bitsToNats]; omega
  · subst h2; simp [hri, len_xl]
  · simp

set_option maxRecDepth 100000 in
theorem run_parse (inst : Bridge.CInst C.D) (hNx : (iw C inst).length ≤ C.Nx)
    (hW : C.Nx < 2 ^ C.W) (Z : Store) (env : String → ℕ) :
    Node.run (rgraph C A kA a) kA HB (.call ⟨ParseInst, ParseInst.tm⟩ [oc C "S", oc C "kk",
        oc C "Nx", oc C "Wq", .mul (oc C "BC") (oc C "N"),
        .mul (.mul (oc C "J2") (oc C "C2")) (oc C "N"), oc C "N", oc C "K"]
        [fr "r.x", fr "r.xl"] [fr "r.iaB", fr "r.ivB", fr "r.iad", fr "r.ivd", fr "r.iaH", fr "r.ivH"])
        env (own C (f0 C inst) Z) =
      pure (own C (writes (f0 C inst) ([fr "r.iaB", fr "r.ivB", fr "r.iad", fr "r.ivd", fr "r.iaH",
        fr "r.ivH"].zip (ic C inst))) Z) := by
  have hri := redInputs_eq C inst hNx hW
  have fx : f0 C inst "r.x" = (bitsToNats (iw C inst) ++
      List.replicate (C.Nx - (iw C inst).length) 0).toArray := by simp [f0, hri]
  have fxl : f0 C inst "r.xl" = #[(iw C inst).length] := by simp [f0, hri]
  have mem : ∀ x ∈ ["r.x", "r.xl", "r.iaB", "r.ivB", "r.iad", "r.ivd", "r.iaH", "r.ivH"],
      x ∈ ownNames := by decide
  have e0 : ∀ r : String, (fr r).idx.eval kA env = 0 := fun r => by
    simp [fr, Index.eval, Size.eval]
  have hX : (bitsToNats (iw C inst) ++ List.replicate (C.Nx - (iw C inst).length) 0).length =
      C.Nx := by simp [bitsToNats]; omega
  rw [run_call_own C A kA a _ _ _ _
    [bitsToNats (iw C inst) ++ List.replicate (C.Nx - (iw C inst).length) 0, [(iw C inst).length]]]
  · rw [meaning_parse C kA inst hNx env]
  · exact ⟨rfl, rfl⟩
  · simp only [ParseInst, List.zip_cons_cons, List.zip_nil_left, List.mapM_cons, List.mapM_nil,
      pt, IR.env, Size.eval, List.map_cons, List.map_nil, List.lookup, List.zip_cons_cons,
      String.reduceBEq, Option.getD_some, Consts.oenv_Nx, Consts.oenv_Wq]
    rw [readRef_fr C kA _ Z env "r.x" (mem _ (by simp)) _ (by rw [fx]; simp [hX]),
      readRef_fr C kA _ Z env "r.xl" (mem _ (by simp)) _ (by rw [fxl]; simp)]
    simp [fx, fxl, hX, List.take_of_length_le (le_of_eq hX)]
  · simp only [ParseInst, pt, IR.env, Size.eval, List.map_cons, List.map_nil, List.zip_cons_cons,
      List.zip_nil_left, List.all_cons, List.all_nil, List.lookup, String.reduceBEq,
      Option.getD_some, Consts.oenv_Wq, Bool.and_true]
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_append,
      List.mem_replicate]
    refine ⟨fun y hy => ?_, by omega⟩
    rcases hy with hy | ⟨-, rfl⟩
    · simp only [bitsToNats, List.mem_map] at hy
      obtain ⟨b, -, rfl⟩ := hy
      cases b <;> simp
    · simp
  · rfl
  · rfl
  · rw [meaning_parse C kA inst hNx env]; simp [ic, instCoefs]
  · rw [meaning_parse C kA inst hNx env]
    intro p hp
    simp only [ic, instCoefs, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    have hB : ∀ (g : BCol (Wb C.D) (setting C.D).τ → Rg C.D),
        ((bcols C.D).flatMap fun c => coefsOf C.D (g c)).length = C.oenv "BC" * C.oenv "N" := by
      intro g
      rw [length_flatMap_const _ _ C.D.N (fun _ => length_coefsOf _ _), Consts.oenv_BC,
        Consts.oenv_N, length_bcolsOf, setting_τ]
    have hH : ∀ (g : Jh C.D → Col (setting C.D).τ → Rg C.D),
        ((jhs C.D).flatMap fun k => (cols (setting C.D).τ).flatMap fun c => coefsOf C.D (g k c)).length =
          C.oenv "J2" * C.oenv "C2" * C.oenv "N" := by
      intro g
      rw [length_flatMap_const _ _ (2 * C.D.K * C.D.N) (fun k => by
          rw [length_flatMap_const _ _ C.D.N (fun _ => length_coefsOf _ _), length_cols, setting_τ]),
        Consts.oenv_J2, Consts.oenv_C2, Consts.oenv_N, length_jhs]
      ring
    have lB : ∀ (g : BCol (Wb C.D) (setting C.D).τ → Rg C.D),
        ∀ y ∈ (bcols C.D).flatMap (fun c => coefsOf C.D (g c)), y < 2 ^ C.oenv "K" := by
      intro g; rw [Consts.oenv_K]; exact lt_flatMap_coefs _ _ _
    have lH : ∀ (g : Jh C.D → Col (setting C.D).τ → Rg C.D),
        ∀ y ∈ (jhs C.D).flatMap (fun k => (cols (setting C.D).τ).flatMap fun c => coefsOf C.D (g k c)),
          y < 2 ^ C.oenv "K" := by
      intro g; rw [Consts.oenv_K]
      exact lt_flatMap _ _ _ fun k => lt_flatMap_coefs _ _ _
    have l1 : ∀ r : Rg C.D, ∀ y ∈ coefsOf C.D r, y < 2 ^ C.oenv "K" := by
      intro r; rw [Consts.oenv_K]; exact coefsOf_lt _ _
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [fr]
    · exact ⟨mem _ (by simp), rfl, by rw [len_iaB, hB], by rw [wid_iaB]; exact lB _⟩
    · exact ⟨mem _ (by simp), rfl, by rw [len_ivB, hB], by rw [wid_ivB]; exact lB _⟩
    · exact ⟨mem _ (by simp), rfl, by rw [len_iad, length_coefsOf, Consts.oenv_N],
        by rw [wid_iad]; exact l1 _⟩
    · exact ⟨mem _ (by simp), rfl, by rw [len_ivd, length_coefsOf, Consts.oenv_N],
        by rw [wid_ivd]; exact l1 _⟩
    · exact ⟨mem _ (by simp), rfl, by rw [len_iaH, hH], by rw [wid_iaH]; exact lH _⟩
    · exact ⟨mem _ (by simp), rfl, by rw [len_ivH, hH], by rw [wid_ivH]; exact lH _⟩
  · intro r hr; exact size_f0 C inst hNx hW r.buf (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

/-! ### The other nodes of `init` -/

/-- Every own buffer has its declared length. -/
def SizesOK (f : String → Array ℕ) : Prop := ∀ x ∈ ownNames, (f x).size = ownLen C x

theorem sizesOK_update (f : String → Array ℕ) (hf : SizesOK C f) (x : String) (v : Array ℕ)
    (hv : v.size = ownLen C x) : SizesOK C (Function.update f x v) := by
  intro y hy
  by_cases e : y = x
  · subst e; simpa using hv
  · rw [Function.update_of_ne e]; exact hf y hy

theorem writes_one (f : String → Array ℕ) (x : String) (v : List ℕ) :
    writes f [(fr x, v)] = Function.update f x v.toArray := rfl

theorem coefsOf_zero (D : Dims) : coefsOf D 0 = List.replicate D.N 0 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [coefsOf, rcoefs]

theorem coefsL_10 : coefsL C [1, 0] = coefsOf C.D 1 ++ List.replicate C.D.N 0 := by
  simp [coefsL, coefsOf_zero]

theorem coefsL_01 : coefsL C [0, 1] = List.replicate C.D.N 0 ++ coefsOf C.D 1 := by
  simp [coefsL, coefsOf_zero]

theorem lt_coefsL (l : List (Rg C.D)) : ∀ y ∈ coefsL C l, y < 2 ^ C.D.K :=
  lt_flatMap _ _ _ fun r => coefsOf_lt _ _

variable (env : String → ℕ) (Z : Store)

set_option maxRecDepth 100000

theorem meaning_mono (D : Dims) :
    MonoMul.meaning [D.N, D.K, 1, 0] [[0]] [] = [coefsOf D 1] := by
  simp only [MonoMul, par, elem, port, List.getD_cons_zero, List.getD_cons_succ, List.headD_cons,
    Nat.mul_zero, pow_zero]
  rfl

theorem pv_NK10 (env : String → ℕ) :
    [oc C "N", oc C "K", 1, 0].map (·.eval kA env) = [C.D.N, C.D.K, 1, 0] := by
  simp [Size.eval, Consts.oenv_N, Consts.oenv_K]

theorem run_mono (f : String → Array ℕ) (hf : (f "r.one").size = ownLen C "r.one")
    (hz : f "r.zbit" = #[0]) :
    Node.run (rgraph C A kA a) kA HB (.call ⟨MonoMul, MonoMul.tm⟩ [oc C "N", oc C "K", 1, 0]
        [fr "r.zbit"] [fr "r.one"]) env (own C f Z) =
      pure (own C (Function.update f "r.one" (coefsOf C.D 1).toArray) Z) := by
  have hm : MonoMul.meaning ([oc C "N", oc C "K", 1, 0].map (·.eval kA env)) [[0]] [] =
      [coefsOf C.D 1] := by
    rw [pv_NK10, meaning_mono]
  rw [run_call_own C A kA a _ _ _ _ [[0]] f Z env ⟨rfl, rfl⟩ ?_ ?_ rfl rfl ?_ ?_
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact hf)]
  · simp only [hm]; rfl
  · simp only [MonoMul, pt, IR.env, Size.eval, List.zip_cons_cons, List.zip_nil_left,
      List.mapM_cons, List.mapM_nil]
    rw [readRef_fr C kA f Z env "r.zbit" (by decide) _ (by rw [hz]; decide)]
    simp [hz]
  · simp [MonoMul, pt, IR.env, Size.eval]
  · rw [hm]; rfl
  · rw [hm]
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    subst hp
    dsimp only [fr]
    exact ⟨by decide, rfl, by rw [len_one, length_coefsOf, Consts.oenv_N],
      by rw [wid_one, Consts.oenv_K]; exact coefsOf_lt _ _⟩

theorem setAt_rep_head (n m : ℕ) (xs : List ℕ) (h : xs.length = n) :
    setAt (Array.replicate (n + m) 0) 0 xs = (xs ++ List.replicate m 0).toArray := by
  apply Array.ext'
  simp [setAt, h, List.drop_replicate]

theorem setAt_rep_tail (n m : ℕ) (xs : List ℕ) (h : xs.length = m) :
    setAt (Array.replicate (n + m) 0) n xs = (List.replicate n 0 ++ xs).toArray := by
  apply Array.ext'
  simp [setAt, h, List.take_replicate, List.drop_replicate]

theorem run_e10 (f : String → Array ℕ) (ho : f "r.one" = (coefsOf C.D 1).toArray)
    (he : f "r.e10" = Array.replicate (ownLen C "r.e10") 0) :
    Node.run (rgraph C A kA a) kA HB (.copy { buf := "r.e10", idx := { base := 0 } }
        { buf := "r.one", idx := { base := 0 } } (oc C "N")) env (own C f Z) =
      pure (own C (Function.update f "r.e10" (coefsL C [1, 0]).toArray) Z) := by
  rw [run_copy_own C A kA a f Z env _ _ _ (show "r.e10" ∈ ownNames by decide)
    (show "r.one" ∈ ownNames by decide)]
  · simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, List.drop_zero,
      ho, he, len_e10, Consts.oenv_N, List.toList_toArray]
    rw [List.take_of_length_le (by simp), show 2 * C.D.N = C.D.N + C.D.N by ring,
      setAt_rep_head _ _ _ (by simp), coefsL_10]
  · simp [Index.eval, Size.eval, ho, Consts.oenv_N]
  · simp [Index.eval, Size.eval, he, len_e10, Consts.oenv_N]
  · simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, List.drop_zero,
      ho, List.toList_toArray, wid_e10, Consts.oenv_K]
    exact fun y hy => coefsOf_lt _ _ y (List.mem_of_mem_take hy)

theorem run_e01 (f : String → Array ℕ) (ho : f "r.one" = (coefsOf C.D 1).toArray)
    (he : f "r.e01" = Array.replicate (ownLen C "r.e01") 0) :
    Node.run (rgraph C A kA a) kA HB (.copy { buf := "r.e01", idx := { base := oc C "N" } }
        { buf := "r.one", idx := { base := 0 } } (oc C "N")) env (own C f Z) =
      pure (own C (Function.update f "r.e01" (coefsL C [0, 1]).toArray) Z) := by
  rw [run_copy_own C A kA a f Z env _ _ _ (show "r.e01" ∈ ownNames by decide)
    (show "r.one" ∈ ownNames by decide)]
  · simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, List.drop_zero,
      ho, he, len_e01, Consts.oenv_N, List.toList_toArray]
    rw [List.take_of_length_le (by simp), show 2 * C.D.N = C.D.N + C.D.N by ring,
      setAt_rep_tail _ _ _ (by simp), coefsL_01]
  · simp [Index.eval, Size.eval, ho, Consts.oenv_N]
  · simp [Index.eval, Size.eval, he, len_e01, Consts.oenv_N]; omega
  · simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, List.drop_zero,
      ho, List.toList_toArray, wid_e01, Consts.oenv_K]
    exact fun y hy => coefsOf_lt _ _ y (List.mem_of_mem_take hy)

/-- The gadget row at dimensions `D`. -/
def gRowD (D : Dims) (ρ : ℕ) : List ℕ :=
  ((List.range (2 * D.K)).map fun q =>
    if q / D.K = ρ then (gad D.N D.K (q % D.K) : Rg D) else (0 : Rg D)).flatMap (coefsOf D)

theorem gRow_eq (ρ : ℕ) : gRow C ρ = gRowD C.D ρ := rfl

theorem meaning_scaleG (D : Dims) (ρ : ℕ) (v : List (Rg D))
    (hv : ∀ r < 2, v.getD r 0 = if r = ρ then 1 else 0) :
    ScaleG.meaning [1, D.N, D.K] [coefsOf D 1, v.flatMap (coefsOf D)] [] = [gRowD D ρ] := by
  show [rlist D.N D.K (1 * (2 * D.K)) fun q => relems D.N D.K (coefsOf D 1) (q / (2 * D.K)) *
      relems D.N D.K (v.flatMap (coefsOf D)) (q % (2 * D.K) / D.K) * gad D.N D.K (q % D.K)] = _
  rw [Nat.one_mul, rlist_eq]
  congr 2
  apply List.map_congr_left
  intro q hq
  have hq' : q < 2 * D.K := List.mem_range.mp hq
  have hK : 0 < D.K := by have := D.hK; omega
  have h1 : relems D.N D.K (coefsOf D 1) (q / (2 * D.K)) = 1 := by
    rw [Nat.div_eq_of_lt hq', show coefsOf D 1 = [(1 : Rg D)].flatMap (coefsOf D) by simp,
      relems_flatMap]
    rfl
  have h2 : relems D.N D.K (v.flatMap (coefsOf D)) (q % (2 * D.K) / D.K) =
      if q / D.K = ρ then 1 else 0 := by
    rw [Nat.mod_eq_of_lt hq', relems_flatMap, hv _ (by
      rw [Nat.div_lt_iff_lt_mul hK]; linarith)]
  rw [h1, h2]
  split_ifs <;> simp

theorem run_scaleG (src dst : String) (hs : src ∈ ownNames) (hd : dst ∈ ownNames)
    (ρ : ℕ) (v : List (Rg C.D)) (hv : ∀ r < 2, v.getD r 0 = if r = ρ then 1 else 0)
    (hvl : v.length = 2)
    (f : String → Array ℕ) (hf : (f dst).size = ownLen C dst)
    (ho : f "r.one" = (coefsOf C.D 1).toArray)
    (he : f src = (v.flatMap (coefsOf C.D)).toArray)
    (hlen : ownLen C dst = C.oenv "C2" * C.oenv "N") (hwid : ownWidth C dst = C.oenv "K") :
    Node.run (rgraph C A kA a) kA HB (.call ⟨ScaleG, ScaleG.tm⟩ [1, oc C "N", oc C "K"]
        [fr "r.one", fr src] [fr dst]) env (own C f Z) =
      pure (own C (Function.update f dst (gRowD C.D ρ).toArray) Z) := by
  have hpv : [(1 : Size), oc C "N", oc C "K"].map (·.eval kA env) = [1, C.D.N, C.D.K] := by
    simp [Size.eval, Consts.oenv_N, Consts.oenv_K]
  have hvf : (v.flatMap (coefsOf C.D)).length = 2 * C.D.N := by
    rw [length_flatMap_const _ _ C.D.N (fun _ => length_coefsOf _ _), hvl]
  have hm : ScaleG.meaning ([(1 : Size), oc C "N", oc C "K"].map (·.eval kA env))
      [coefsOf C.D 1, v.flatMap (coefsOf C.D)] [] = [gRowD C.D ρ] := by
    rw [hpv, meaning_scaleG C.D ρ v hv]
  rw [run_call_own C A kA a _ _ _ _ [coefsOf C.D 1, v.flatMap (coefsOf C.D)] f Z env ⟨rfl, rfl⟩
    ?_ ?_ rfl rfl ?_ ?_
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact hf)]
  · simp only [show (⟨ScaleG, ScaleG.tm⟩ : Op).ir = ScaleG from rfl, hm, List.zip_cons_cons,
      List.zip_nil_left, writes_one]
  · simp only [ScaleG, pt, IR.env, Size.eval, List.zip_cons_cons, List.zip_nil_left,
      List.mapM_cons, List.mapM_nil, hpv, List.lookup, String.reduceBEq, Option.getD_some]
    rw [readRef_fr C kA f Z env "r.one" (by decide) _ (by rw [ho]; simp),
      readRef_fr C kA f Z env src hs _ (by rw [he]; simp [hvf])]
    simp only [ho, he, List.toList_toArray]
    rw [List.take_of_length_le (by simp), List.take_of_length_le (le_of_eq hvf)]
    simp only [pure_bind]
  · simp only [ScaleG, pt, IR.env, Size.eval, List.zip_cons_cons, List.zip_nil_left, hpv,
      List.lookup, String.reduceBEq, Option.getD_some, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨coefsOf_lt _ _, lt_flatMap _ _ _ fun r => coefsOf_lt _ _⟩
  · simp only [show (⟨ScaleG, ScaleG.tm⟩ : Op).ir = ScaleG from rfl, hm, List.length_cons,
      List.length_nil]
  · simp only [show (⟨ScaleG, ScaleG.tm⟩ : Op).ir = ScaleG from rfl, hm]
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    subst hp
    dsimp only [fr]
    refine ⟨hd, rfl, ?_, ?_⟩
    · rw [hlen, gRowD, length_flatMap_const _ _ C.D.N (fun _ => length_coefsOf _ _),
        Consts.oenv_C2, Consts.oenv_N]; simp
    · rw [hwid, Consts.oenv_K]; exact lt_flatMap _ _ _ fun r => coefsOf_lt _ _

end Stp

end AdvancedEncryption.ExpLUT.Red

end
