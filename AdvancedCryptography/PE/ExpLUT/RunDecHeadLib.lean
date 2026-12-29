import PE.ExpLUT.RunDecState

/-!
# Steps of the parsing of a well-formed input of `dec`

Generic facts for `headSpec` (`PE.ExpLUT.RunDecHead`): the unpacking of a word of ring
elements by `Pack` (`head_pack_step`), the full outputs of `TableParse` (`head_table_step`) and
their values on a table word (`head_tableParse_good`), and the ring view of a buffer holding
the coefficients of a list of ring elements (`head_rv_flatMap`).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim
open AdvancedCryptography.PE.BranchingProgram

/-! ### Lists -/

theorem head_length_flatMap_coefsOf (D : Dims) (L : List (Rg D)) :
    (L.flatMap (coefsOf D)).length = L.length * D.N := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.flatMap_cons, List.length_append, length_coefsOf, ih,
      List.length_cons]; ring

theorem head_coefsOf_lt (D : Dims) (L : List (Rg D)) :
    ∀ x ∈ L.flatMap (coefsOf D), x < 2 ^ D.K := by
  intro x hx
  obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hx
  exact coefsOf_lt D a x ha

/-- The ring view of a buffer holding the coefficients of a list of ring elements. -/
theorem head_rv_flatMap (D : Dims) {s : Store} {b : String} {L : List (Rg D)}
    (h : s.lookup b = some (L.flatMap (coefsOf D)).toArray) (p : ℕ) :
    rv D.N D.K s b p = L.getD p 0 := by
  unfold rv
  rw [h, getD_some_sf, List.toList_toArray]
  exact relems_flatMap D L p

theorem head_natsToBits_slice (w : List Bool) (o c : ℕ) :
    natsToBits (((bitsToNats w).drop o).take c) = (w.drop o).take c := by
  have h := natsToBits_bitsToNats w
  unfold natsToBits bitsToNats at h ⊢
  rw [List.map_take, List.map_drop, h]

/-- The word the `Field` calls read from the input buffer, for an input of at most `D` bits. -/
theorem head_word (D Wl : ℕ) (hD : D < 2 ^ Wl) (x : List Bool) (htake : x.take D = x) :
    (natsToBits (fit D (chunks D 1 x).toArray.toList)).take
      (#[min x.length (D * 1) % 2 ^ Wl].toList.headD 0) = x := by
  simp only [List.toList_toArray, List.headD_cons]
  rw [fieldWord D Wl hD x, htake]

theorem head_fieldOut0_some {f : List Bool} {M : ℕ} (Wl : ℕ) (h : f.length = M) :
    ((fieldOut (some f) M Wl).getD 0 []).toArray = (bitsToNats f).toArray := by
  simp only [fieldOut, List.getD_cons_zero]
  rw [fit_of_length (by rw [length_bitsToNats, h])]

theorem head_okv_some {α : Type} (a : α) : okv (some a) = 1 := rfl

/-! ### Lengths of the blocks of ring elements -/

theorem head_len_mpk (S κ : ℕ) (mpk : MPKt (dims S κ) κ) :
    envG S κ "P" * envG S κ "N" = ((mpkList mpk).flatMap (coefsOf (dims S κ))).length := by
  rw [head_length_flatMap_coefsOf, length_mpkList, envD_P, envD_N]

theorem head_len_key (S κ : ℕ) (k : Keyt (dims S κ)) :
    envG S κ "KC" * envG S κ "N" = ((keyList k).flatMap (coefsOf (dims S κ))).length := by
  rw [head_length_flatMap_coefsOf, length_keyList, envD_KC, envD_N]

theorem head_len_ct (S κ : ℕ) (ct : CTt (dims S κ) κ) :
    envG S κ "Cc" * envG S κ "N" = ((ctList ct).flatMap (coefsOf (dims S κ))).length := by
  rw [head_length_flatMap_coefsOf, length_ctList, envD_Cc, envD_N]

theorem head_len_Lmpk (S κ : ℕ) (mpk : MPKt (dims S κ) κ) :
    envG S κ "Lmpk" =
      (unchunk (dims S κ).K ((mpkList mpk).flatMap (coefsOf (dims S κ)))).length := by
  rw [length_unchunk, head_length_flatMap_coefsOf, length_mpkList, envD_Lmpk, Nat.mul_assoc]

/-! ### `TableParse` on a table word -/

/-- The tables `TableParse` outputs for a program. -/
def head_tabs {S t : ℕ} (hS : 0 < S) (F : LayeredProgram (Symbol w8) S t) (b : ℕ) : List ℕ :=
  (List.range (t + 1)).flatMap fun i =>
    (List.range (2 ^ b)).map fun u => Growing.tableEntry hS F i u % 2 ^ b

/-- The modes `TableParse` outputs. -/
def head_modes (t : ℕ) : List ℕ := (List.range (t + 1)).map fun i => if i = t then 1 else 0

theorem head_length_tabs {S t : ℕ} (hS : 0 < S) (F : LayeredProgram (Symbol w8) S t) (b : ℕ) :
    (head_tabs hS F b).length = (t + 1) * 2 ^ b := by
  simp [head_tabs, List.length_flatMap]

theorem head_length_modes (t : ℕ) : (head_modes t).length = t + 1 := by
  simp [head_modes]

theorem head_tableParse_good {S t : ℕ} (hS : 0 < S) (F : LayeredProgram (Symbol w8) S t) (b : ℕ) :
    tableParse S b (t + 1) (Growing.layerTableWord hS F) =
      [[1], head_tabs hS F b, head_modes t] := by
  unfold tableParse
  simp only [hS, dite_true]
  show [[(decide (Growing.layerTableWord hS (Growing.decodeLayerTable hS t
      (Growing.layerTableWord hS F)) = Growing.layerTableWord hS F)).toNat], _, _] = _
  rw [Growing.decodeLayerTable_encode]
  simp [head_tabs, head_modes]

/-- `TableParse` on the table word of a program of the problem. -/
theorem head_tableParse_tw (t b : ℕ) (F : Growing.Program Sw (t + 1)) :
    tableParse (envG Sw (t + 1) "S") b (t + 1) (Growing.tableWord Growing.width_pos (t + 1) F) =
      [[1], head_tabs Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t) b, head_modes t] := by
  rw [env_S]
  exact head_tableParse_good Growing.width_pos F b

section Steps

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- **A `TableParse` call**: its three outputs. -/
theorem head_table_step {s : Store}
    (hsafe : Safe (explutCircuit S) κ (.call ⟨TableParse, TableParse.tm⟩ ["S", "b", .kappa, "Lt", "Wl"]
      [{ buf := "wT" }, { buf := "flen" }] [{ buf := "vok" }, { buf := "tab" }, { buf := "mode" }])
      (envG S κ))
    (hs : Fits (explutCircuit S) κ (envG S κ) s)
    {w : Array ℕ} (hw : s.lookup "wT" = some w) (hwz : w.size = envG S κ "Lt")
    {l : Array ℕ} (hl : s.lookup "flen" = some l) (hlz : l.size = 1)
    {a ta mo : Array ℕ} (ha : s.lookup "vok" = some a) (hta : s.lookup "tab" = some ta)
    (hmo : s.lookup "mode" = some mo) :
    Good NF (fun s' => Fits (explutCircuit S) κ (envG S κ) s' ∧
      (∀ c, c ∉ ["vok", "tab", "mode"] → s'.lookup c = s.lookup c) ∧
      s'.lookup "vok" = some (wr a 0 ((tableParse (envG S κ "S") (envG S κ "b") κ
        ((natsToBits (fit (envG S κ "Lt") w.toList)).take (l.toList.headD 0))).getD 0 [])) ∧
      s'.lookup "tab" = some (wr ta 0 ((tableParse (envG S κ "S") (envG S κ "b") κ
        ((natsToBits (fit (envG S κ "Lt") w.toList)).take (l.toList.headD 0))).getD 1 [])) ∧
      s'.lookup "mode" = some (wr mo 0 ((tableParse (envG S κ "S") (envG S κ "b") κ
        ((natsToBits (fit (envG S κ "Lt") w.toList)).take (l.toList.headD 0))).getD 2 [])))
      (Node.run (explutCircuit S) κ H (.call ⟨TableParse, TableParse.tm⟩ ["S", "b", .kappa, "Lt", "Wl"]
        [{ buf := "wT" }, { buf := "flen" }] [{ buf := "vok" }, { buf := "tab" }, { buf := "mode" }])
        (envG S κ) s) := by
  refine good_mono NF ?_ (good_call_vals (explutCircuit S) κ H NF hc hsafe hs (by decide))
  rintro s' ⟨hfit, hkeep, cs, hval⟩
  refine ⟨hfit, fun c hc' => hkeep c (by simpa using hc'), ?_⟩
  have hxs : (TableParse.inputs.zip [({ buf := "wT" } : Ref), { buf := "flen" }]).map (fun q =>
      rdRef κ s (envG S κ) q.2 (q.1.count.eval 0 (TableParse.env
        [envG S κ "S", envG S κ "b", κ, envG S κ "Lt", envG S κ "Wl"]))) = [w.toList, l.toList] := by
    simp only [TableParse, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
      Size.eval, Component.env, lookup_cons_ite]
    simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some,
      rdRef_full hw hwz, rdRef_full hl hlz]
  have hpv : (["S", "b", .kappa, "Lt", "Wl"] : List Size).map (·.eval κ (envG S κ)) =
      [envG S κ "S", envG S κ "b", κ, envG S κ "Lt", envG S κ "Wl"] := by
    simp [Size.eval]
  rw [hpv, hxs] at hval
  have hm : TableParse.meaning [envG S κ "S", envG S κ "b", κ, envG S κ "Lt", envG S κ "Wl"]
      [w.toList, l.toList] cs = tableParse (envG S κ "S") (envG S κ "b") κ
        ((natsToBits (fit (envG S κ "Lt") w.toList)).take (l.toList.headD 0)) := rfl
  rw [hm] at hval
  obtain ⟨tab, mode, htp⟩ := tableParse_eq (envG S κ "S") (envG S κ "b") κ
    ((natsToBits (fit (envG S κ "Lt") w.toList)).take (l.toList.headD 0))
  rw [htp] at hval ⊢
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Index.eval, List.map_nil, List.sum_nil, size_eval_lit,
    Nat.add_zero] at hval
  obtain ⟨⟨a1, h1, h1'⟩, ⟨a2, h2, h2'⟩, ⟨a3, h3, h3'⟩⟩ := hval
  rw [ha] at h1; rw [hta] at h2; rw [hmo] at h3
  cases h1; cases h2; cases h3
  exact ⟨h1', h2', h3'⟩

include hc in
/-- **A `Pack` call** on a bit buffer holding `pre ++ unchunk K xs ++ post`, read at
`|pre|`: the output buffer holds `xs`. -/
theorem head_pack_step {n o : Size} {src dst : String} {s : Store}
    (hsafe : Safe (explutCircuit S) κ (.call ⟨Pack, Pack.tm⟩ [n, "K"]
      [{ buf := src, idx := { base := o, terms := [] } }]
      [{ buf := dst, idx := { base := 0, terms := [] } }]) (envG S κ))
    (hs : Fits (explutCircuit S) κ (envG S κ) s) {pre post : List Bool} {xs : List ℕ} {K : ℕ}
    (hK : envG S κ "K" = K) (hn : n.eval κ (envG S κ) = xs.length)
    (ho : o.eval κ (envG S κ) = pre.length) (hx : ∀ x ∈ xs, x < 2 ^ K)
    {w : List Bool} (hsrc : s.lookup src = some (bitsToNats w).toArray)
    (hw : w = pre ++ unchunk K xs ++ post)
    {a : Array ℕ} (ha : s.lookup dst = some a) (hz : a.size = xs.length) :
    Good NF (fun s' => Fits (explutCircuit S) κ (envG S κ) s' ∧
      (∀ c, c ≠ dst → s'.lookup c = s.lookup c) ∧ s'.lookup dst = some xs.toArray)
      (Node.run (explutCircuit S) κ H (.call ⟨Pack, Pack.tm⟩ [n, "K"]
        [{ buf := src, idx := { base := o, terms := [] } }]
        [{ buf := dst, idx := { base := 0, terms := [] } }]) (envG S κ) s) := by
  subst hw
  refine good_mono NF ?_ (good_call_vals (explutCircuit S) κ H NF hc hsafe hs (by simp))
  rintro s' ⟨hfit, hkeep, cs, hval⟩
  refine ⟨hfit, fun c hc' => hkeep c (by simpa using hc'), ?_⟩
  have hpv : ([n, "K"] : List Size).map (·.eval κ (envG S κ)) = [xs.length, K] := by
    simp only [List.map_cons, List.map_nil, hn]
    rw [show Size.eval κ (envG S κ) "K" = envG S κ "K" from rfl, hK]
  have hxs : (Pack.inputs.zip [({ buf := src, idx := { base := o, terms := [] } } : Ref)]).map
      (fun q => rdRef κ s (envG S κ) q.2 (q.1.count.eval 0 (Pack.env [xs.length, K]))) =
      [rdRef κ s (envG S κ) { buf := src, idx := { base := o, terms := [] } } (xs.length * K)] := by
    simp only [Pack, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
      Size.eval, Component.env, lookup_cons_ite]
    simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]
  rw [hpv, hxs] at hval
  have hrd : natsToBits (rdRef κ s (envG S κ) { buf := src, idx := { base := o, terms := [] } }
      (xs.length * K)) = unchunk K xs := by
    simp only [rdRef, hsrc, getD_some_sf, List.toList_toArray, Index.eval, List.map_nil,
      List.sum_nil, Nat.add_zero, ho]
    rw [head_natsToBits_slice, List.append_assoc, List.drop_left,
      List.take_left' (length_unchunk K xs)]
  have hm : ∀ L : List ℕ, Pack.meaning [xs.length, K] [L] cs = [chunks xs.length K (natsToBits L)] :=
    fun _ => rfl
  rw [hm, hrd, chunks_unchunk _ _ _ rfl hx] at hval
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq] at hval
  obtain ⟨a', ha', h'⟩ := hval
  rw [ha] at ha'
  cases ha'
  simp only [Index.eval, List.map_nil, List.sum_nil, size_eval_lit, Nat.add_zero] at h'
  rw [h', wr_all _ _ hz.symm]

end Steps

end AdvancedCryptography.ExpLUT.Arch
