import PE.ExpLUT.RunStepEnv
import PE.ExpLUT.RunStepParse
import PE.ExpLUT.RunStepTop

/-!
# The parsing steps of `dec` and `keyGen`

The values the parsing nodes write: `field_step` (a `Field` call: the field of the input tuple, its
length and the bit `ok`), `table_step` (`TableParse`: the bit `ok` of the table word read) and
`select_step` (a selection between one-element buffers). Each is stated with the safety of its
node as a hypothesis (`sf_safe` proves it for the nodes of the circuit).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit

@[simp] theorem size_eval_lit (κ : ℕ) (env : String → ℕ) (n : ℕ) :
    Size.eval κ env (no_index (OfNat.ofNat n : Size)) = n := rfl

/-- The outputs of `Field` for the field found (or not). -/
def fieldOut (o : Option (List Bool)) (M Wl : ℕ) : List (List ℕ) :=
  match o with
  | some f => [fit M (bitsToNats f), [f.length % 2 ^ Wl], [1]]
  | none => [zeros M, [0], [0]]

/-- The bit of an option. -/
def okv {α : Type} (o : Option α) : ℕ := if o.isSome then 1 else 0

theorem field_meaning (L Wl n j M xf : ℕ) (w l : List ℕ) (cs : List Bool) :
    Field.meaning [L, Wl, n, j, M, xf] [w, l] cs =
      fieldOut (field? n j M xf ((natsToBits (fit L w)).take (l.headD 0))) M Wl := by
  simp only [Field, par, port, elem, fieldOut, List.getD_cons_succ, List.getD_cons_zero]
  split <;> rename_i h <;> rw [h]

/-- The bit `ok` of `TableParse`. -/
def tpOk (S b T : ℕ) (w : List Bool) : ℕ := ((tableParse S b T w).headD []).headD 0

theorem tableParse_eq (S b T : ℕ) (w : List Bool) :
    ∃ tab mode, tableParse S b T w = [[tpOk S b T w], tab, mode] := by
  unfold tpOk tableParse
  split
  · cases T <;> exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem tpOk_zero (S b : ℕ) (w : List Bool) : tpOk S b 0 w = 0 := by
  unfold tpOk tableParse; split <;> rfl

theorem tpOk_succ {S b t : ℕ} (hS : 0 < S) (w : List Bool) :
    tpOk S b (t + 1) w =
      (decide (PE.BranchingProgram.Growing.layerTableWord hS
        (PE.BranchingProgram.Growing.decodeLayerTable hS t w) = w)).toNat := by
  unfold tpOk tableParse
  simp only [hS, dite_true]
  rfl

/-- A full write at index `0`. -/
theorem lookup_full {s s' : Store} {b : String} {y : List ℕ}
    (hq : ∃ a, s.lookup b = some a ∧ s'.lookup b = some (wr a 0 y)) {a : Array ℕ}
    (ha : s.lookup b = some a) (hsz : a.size = y.length) : s'.lookup b = some y.toArray := by
  obtain ⟨a', ha', h'⟩ := hq
  rw [ha] at ha'
  cases ha'
  rw [h', wr_all _ _ hsz.symm]

theorem rdRef_full {s : Store} {env : String → ℕ} {κ : ℕ} {b : String} {a : Array ℕ}
    (ha : s.lookup b = some a) {c : ℕ} (hc : a.size = c) :
    rdRef κ s env { buf := b } c = a.toList := by
  simp [rdRef, ha, Index.eval, ← hc]

section Steps

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

/-- The size of a buffer in a fitting store. -/
theorem size_of_fits {s : Store} (hs : Fits (explutCircuit S) κ (envG S κ) s) {b : String}
    {B : Buffer} (hB : (explutCircuit S).buffer? b = some B) :
    ∃ a, s.lookup b = some a ∧ a.size = B.length.eval κ (envG S κ) := by
  obtain ⟨a, ha, hsz, -⟩ := hs b B hB
  exact ⟨a, ha, hsz⟩

include hc in
/-- **A `Field` call** into three buffers of `M`, `1` and `1` elements. -/
theorem field_step {Ln Mn : String} {n j xf : ℕ} {bin bl b1 b2 b3 : String} {s : Store}
    (hsafe : Safe (explutCircuit S) κ (.call ⟨Field, Field.tm⟩ [Ln, "Wl", (.const n), (.const j), Mn,
      (.const xf)] [{ buf := bin }, { buf := bl }] [{ buf := b1 }, { buf := b2 }, { buf := b3 }])
      (envG S κ))
    (hs : Fits (explutCircuit S) κ (envG S κ) s) (hnd : [b1, b2, b3].Nodup)
    {w : Array ℕ} (hw : s.lookup bin = some w) (hwz : w.size = envG S κ Ln)
    {l : Array ℕ} (hl : s.lookup bl = some l) (hlz : l.size = 1)
    {a1 a2 a3 : Array ℕ} (ha1 : s.lookup b1 = some a1) (hz1 : a1.size = envG S κ Mn)
    (ha2 : s.lookup b2 = some a2) (hz2 : a2.size = 1)
    (ha3 : s.lookup b3 = some a3) (hz3 : a3.size = 1) :
    Good NF (fun s' => Fits (explutCircuit S) κ (envG S κ) s' ∧
      (∀ c, c ∉ [b1, b2, b3] → s'.lookup c = s.lookup c) ∧
      s'.lookup b1 = some ((fieldOut (field? n j (envG S κ Mn) xf
          ((natsToBits (fit (envG S κ Ln) w.toList)).take (l.toList.headD 0))) (envG S κ Mn)
          (envG S κ "Wl")).getD 0 []).toArray ∧
      s'.lookup b2 = some ((fieldOut (field? n j (envG S κ Mn) xf
          ((natsToBits (fit (envG S κ Ln) w.toList)).take (l.toList.headD 0))) (envG S κ Mn)
          (envG S κ "Wl")).getD 1 []).toArray ∧
      s'.lookup b3 = some #[okv (field? n j (envG S κ Mn) xf
          ((natsToBits (fit (envG S κ Ln) w.toList)).take (l.toList.headD 0)))])
      (Node.run (explutCircuit S) κ H (.call ⟨Field, Field.tm⟩ [Ln, "Wl", (.const n), (.const j), Mn,
        (.const xf)] [{ buf := bin }, { buf := bl }] [{ buf := b1 }, { buf := b2 }, { buf := b3 }])
        (envG S κ) s) := by
  refine good_mono NF ?_ (good_call_vals (explutCircuit S) κ H NF hc hsafe hs (by simpa using hnd))
  rintro s' ⟨hfit, hkeep, cs, hval⟩
  refine ⟨hfit, fun c hc' => hkeep c (by simpa using hc'), ?_⟩
  have hpv : ([Ln, "Wl", .const n, .const j, Mn, .const xf] : List Size).map
      (·.eval κ (envG S κ)) = [envG S κ Ln, envG S κ "Wl", n, j, envG S κ Mn, xf] := by
    simp [Size.eval]
  have hxs : (Field.inputs.zip [({ buf := bin } : Ref), { buf := bl }]).map (fun q => rdRef κ s
      (envG S κ) q.2 (q.1.count.eval 0 (Field.env [envG S κ Ln, envG S κ "Wl", n, j, envG S κ Mn, xf])))
      = [w.toList, l.toList] := by
    simp only [Field, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
      Size.eval, Component.env, lookup_cons_ite]
    simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some,
      rdRef_full hw hwz, rdRef_full hl hlz]
  rw [hpv, hxs, field_meaning] at hval
  generalize field? n j (envG S κ Mn) xf
    ((natsToBits (fit (envG S κ Ln) w.toList)).take (l.toList.headD 0)) = o at hval ⊢
  have h1 := hval
  simp only [fieldOut] at h1
  cases o with
  | some f =>
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Index.eval, List.map_nil, List.sum_nil, size_eval_lit,
      Nat.add_zero] at h1
    obtain ⟨q1, q2, q3⟩ := h1
    simp only [fieldOut, List.getD_cons_zero, List.getD_cons_succ, okv, Option.isSome_some,
      ite_true]
    refine ⟨lookup_full q1 ha1 (by simp [hz1]), lookup_full q2 ha2 (by simp [hz2]), ?_⟩
    exact lookup_full q3 ha3 (by simp [hz3])
  | none =>
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Index.eval, List.map_nil, List.sum_nil, size_eval_lit,
      Nat.add_zero] at h1
    obtain ⟨q1, q2, q3⟩ := h1
    simp only [fieldOut, List.getD_cons_zero, List.getD_cons_succ, okv, Option.isSome_none,
      Bool.false_eq_true, ite_false]
    refine ⟨lookup_full q1 ha1 (by simp [hz1, zeros]), lookup_full q2 ha2 (by simp [hz2]), ?_⟩
    exact lookup_full q3 ha3 (by simp [hz3])

include hc in
/-- **A `TableParse` call**: the bit `ok` of the word read. -/
theorem table_step {s : Store}
    (hsafe : Safe (explutCircuit S) κ (.call ⟨TableParse, TableParse.tm⟩ ["S", "b", .kappa, "Lt", "Wl"]
      [{ buf := "wT" }, { buf := "flen" }] [{ buf := "vok" }, { buf := "tab" }, { buf := "mode" }])
      (envG S κ))
    (hs : Fits (explutCircuit S) κ (envG S κ) s)
    {w : Array ℕ} (hw : s.lookup "wT" = some w) (hwz : w.size = envG S κ "Lt")
    {l : Array ℕ} (hl : s.lookup "flen" = some l) (hlz : l.size = 1)
    {a : Array ℕ} (ha : s.lookup "vok" = some a) (hz : a.size = 1) :
    Good NF (fun s' => Fits (explutCircuit S) κ (envG S κ) s' ∧
      (∀ c, c ∉ ["vok", "tab", "mode"] → s'.lookup c = s.lookup c) ∧
      s'.lookup "vok" = some #[tpOk (envG S κ "S") (envG S κ "b") κ
        ((natsToBits (fit (envG S κ "Lt") w.toList)).take (l.toList.headD 0))])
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
  rw [htp] at hval
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Index.eval, List.map_nil, List.sum_nil, size_eval_lit,
    Nat.add_zero] at hval
  exact lookup_full hval.1 ha (by simp [hz])

include hc in
/-- **A selection between one-element buffers.** -/
theorem select_step {d c a b : String} {s : Store}
    (hsafe : Safe (explutCircuit S) κ (.select { buf := d } { buf := c } { buf := a } { buf := b })
      (envG S κ))
    (hs : Fits (explutCircuit S) κ (envG S κ) s)
    {vd vc va vb : ℕ} (hd : s.lookup d = some #[vd]) (hcv : s.lookup c = some #[vc])
    (hav : s.lookup a = some #[va]) (hbv : s.lookup b = some #[vb]) :
    Good NF (fun s' => Fits (explutCircuit S) κ (envG S κ) s' ∧ (∀ x, x ≠ d → s'.lookup x = s.lookup x) ∧
      s'.lookup d = some #[if vc ≠ 0 then va else vb])
      (Node.run (explutCircuit S) κ H (.select { buf := d } { buf := c } { buf := a } { buf := b })
        (envG S κ) s) := by
  refine good_mono NF ?_ (good_select_val (explutCircuit S) κ H NF hc hsafe hs)
  rintro s' ⟨hfit, hkeep, ad, had, hval⟩
  refine ⟨hfit, hkeep, ?_⟩
  rw [hd] at had
  cases had
  rw [hval, rdRef_full (c := 1) hcv rfl, rdRef_full (c := 1) hav rfl, rdRef_full (c := 1) hbv rfl]
  by_cases h : vc = 0 <;> simp [h, wr, Index.eval]

end Steps

end AdvancedCryptography.ExpLUT.Arch
