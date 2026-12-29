import SigabaNeoStd.Circuit.Ops.Shapes
import SigabaNeoStd.Circuit.Ops.Const

/-!
# `Uniform` on column primitives

The output word of `Uniform⟨n, w⟩` is its coin word: `n w` coins read as `n` words of `w` bits. On
nine tapes (`0` `n`, `1` `w`, then scratch) the program `pre` writes `1^n` and `1^w` from the
binary parameters (`unaryB`) and the template `1^(n w)` on tape `7` (a loop over `1^n` appending
`1^w`); the coin machine draws `n w` coins onto tape `3`; `post` moves them to tape `0` and clears
the other tapes.

Every primitive sweeps all the tapes, so building a word of `m` bits bit by bit costs `Θ(m²)`.
The time is `Θ((n + w + n w)²)`: `pre` also counts down each of `1^n`, `1^w`, `1^(n w)` once
(`burn`), so that the bound is two-sided.

`implements_coins₂` is `implements_coins` with separate public tapes for `pre` (here all tapes:
`Uniform` has no inputs) and for `post` (none: it writes the coins to tape `0`).
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines ConstTM

namespace UniformTM

section Generic

variable {k : ℕ}

theorem Agree.mono {P Q : Finset (Fin k)} {s s' : Tape.Store k} (h : Agree P s s') (hQ : Q ⊆ P) :
    Agree Q s s' :=
  ⟨h.1, fun i hi => h.2 i (hQ hi)⟩

/-- **A randomized Component**, with public tapes `P` for `pre` and `Q ⊆ P` for `post`. -/
theorem implements_coins₂ (component : Component) (pre post : Prog k) {r t : Fin k} (hrt : r ≠ t)
    (hpre : pre.WF) (hcpre : pre.CoinFree) (hpost : post.WF) (hcpost : post.CoinFree)
    {P Q : Finset (Fin k)} (hP : ∀ i ∈ P, ParamOrBlank component i.val) (hQ : Q ⊆ P) (hrQ : r ∉ Q)
    (hopre : ObP P pre) (hopost : ObP Q post)
    (hk : component.params.length + component.outputs.length ≤ k)
    (hr : ∀ ps xs, component.Admissible ps xs → run pre (component.inputStore k ps xs) r = [])
    (ht : ∀ ps xs, component.Admissible ps xs →
      (run pre (component.inputStore k ps xs) t).length = component.randAt ps)
    (hrun : ∀ ps xs, component.Admissible ps xs → ∀ l : List Bool, l.length = component.randAt ps →
      run post (Function.update (run pre (component.inputStore k ps xs)) r l) =
        component.outputStore0 k ps (component.meaning ps xs l)) :
    (toComponent (coinsMachine pre r t (relay component post))).Implements component
      (coinsSteps component pre r t (relay component post)) := by
  refine implements_toComponent _ component _ fun ps xs hx => ?_
  have ha := agree_canon component hP hx (k := k)
  obtain ⟨e₁, a₁⟩ := hopre.agree ha
  set s₁ := run pre (component.inputStore k ps xs)
  have hpre' := exact_progM pre hpre hcpre (component.inputStore k ps xs)
  rw [e₁] at hpre'
  refine ⟨(PMF.pure s₁).bind fun s => ((Circuit.Component.uniformBits (component.randAt ps)).map
    fun l => Function.update s r l).bind fun s => PMF.pure (run (relay component post) s), ?_, ?_⟩
  · unfold coinsSteps coinsMachine
    rw [Nat.add_assoc]
    refine hpre'.seq fun s hs => ?_
    rw [PMF.support_pure, Set.mem_singleton_iff] at hs
    subst hs
    have hc := exact_coinsM hrt s₁ (hr ps xs hx)
    rw [ht ps xs hx] at hc
    refine hc.seq fun s hs => ?_
    obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    have hlen := length_of_mem_uniformBits _ l hl
    have hag : Agree Q (Function.update s₁ r l) (Function.update (run pre (canon component k ps)) r
        (List.replicate (component.randAt ps) false)) := (Agree.mono a₁ hQ).update hrQ (by simp [hlen])
    have hA := hopost.agree hag
    rw [← exactTime_relay_congr component post hA.1 hA.2.1]
    exact exact_progM _ (wf_relay component hpost) (coinFree_relay component hcpost) _
  · rw [PMF.pure_bind, PMF.bind_map, PMF.map_bind,
      show component.law ps xs = (Circuit.Component.uniformBits (component.randAt ps)).map (component.meaning ps xs) from rfl,
      PMF.map_comp, ← PMF.bind_pure_comp]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun l hl => ?_
    simp only [Function.comp_apply, PMF.pure_map]
    congr 1
    funext i
    simp only [cut]
    split_ifs with hi
    · exact run_relay_agree component hk post hx.1 _ _
        (hrun ps xs hx l (length_of_mem_uniformBits _ l hl)) i hi
    · rfl

/-- Count down a copy of tape `c` on the blank tape `D`, clearing the blank tape `Z` each round:
`Θ(|s c| maxLen)` steps, no effect. -/
def burn (c D Z : Fin k) : Prog k := .seq (.prim (.copy D c)) (.loop D (.prim (.clear Z)))

theorem clear_step {D Z : Fin k} (hDZ : D ≠ Z) (s : Tape.Store k) (hZ : s Z = [])
    (v : List Bool) :
    run (.prim (.clear Z)) (Function.update s D v) = Function.update s D v := by
  funext t
  by_cases h : t = Z
  · subst h; simp [run_prim, Prim.apply, Function.update_of_ne hDZ.symm, hZ]
  · simp [run_prim, Prim.apply, h]

theorem run_burn {c D Z : Fin k} (hDZ : D ≠ Z) (s : Tape.Store k) (hD : s D = [])
    (hZ : s Z = []) : run (burn c D Z) s = s := by
  have := run_loop_iter (σ := Unit) D (.prim (.clear Z)) (fun _ => s) id (fun _ => True)
    (fun _ v _ => clear_step hDZ s hZ v) (fun _ _ => trivial) (s c) () trivial
  rw [burn, run_seq, run_prim, Prim.apply, this]
  exact Function.update_eq_self_iff.mpr hD.symm

theorem cnt_burn (M : ℕ) (c D Z : Fin k) (s : Tape.Store k) :
    ComponentMachines.cnt M (burn c D Z) s =
      2 * M + 3 + (1 + if s c = [] then 1 else (s c).length * (2 * M + 4 + (2 * M + 3))) := by
  show ComponentMachines.cnt M (.prim _) _ + ComponentMachines.cnt M (.loop D _) (run (.prim _) _) = _
  rw [cnt_loop_const M D _ _ (R := 2 * M + 3) (fun _ _ => rfl)]
  simp [run_prim, Prim.apply, ComponentMachines.cnt, Prim.pad]

theorem maxLe_burn {M : ℕ} {c D Z : Fin k} (hDZ : D ≠ Z) (s : Tape.Store k) (hZ : s Z = [])
    (h : maxLen s ≤ M) : MaxLe M (burn c D Z) s := by
  refine ⟨h, ?_⟩
  rw [run_prim, Prim.apply]
  refine maxLe_loop (M := M) D _ _ (fun X h => maxLe_prim _ X h) le_rfl fun j _ => ?_
  have hc := length_le_maxLen s c
  rw [(iter_loop (σ := Unit) D (.prim (.clear Z)) (fun _ => s) id (fun _ => True)
    (fun _ v _ => clear_step hDZ s hZ v) (fun _ _ => trivial) (s c) () trivial j).2]
  exact maxLen_update_le _ _ _ h (by simp; omega)

theorem maxGe_burn {c D Z : Fin k} (hDc : D ≠ c) (hZc : Z ≠ c) (s : Tape.Store k) :
    MaxGe (s c).length (burn c D Z) s :=
  maxGe_of_preserves (burn c D Z) rfl
    (by simp [burn, Prog.Preserves, Prim.writes, hDc, Ne.symm hDc, Ne.symm hZc]) s

/-- The time of `burn` on a store of words at most `M` long, at least `m = |s c|` long. -/
theorem time_burn {M : ℕ} {c D Z : Fin k} (hDZ : D ≠ Z) (hDc : D ≠ c) (hZc : Z ≠ c)
    (s : Tape.Store k) (hZ : s Z = []) (h : maxLen s ≤ M) :
    (s c).length * (4 * (s c).length + 7) ≤ exactTime (burn c D Z) s ∧
      exactTime (burn c D Z) s ≤ 2 * M + 5 + (s c).length * (4 * M + 7) := by
  constructor
  · have := cnt_le_exactTime _ _ (maxGe_burn hDc hZc s)
    rw [cnt_burn] at this
    have hb := (ite_nil_bounds (s c) (2 * (s c).length + 4 + (2 * (s c).length + 3))).1
    nlinarith
  · have := exactTime_le_cnt _ _ (maxLe_burn (c := c) hDZ s hZ h)
    rw [cnt_burn] at this
    have hb := (ite_nil_bounds (s c) (2 * M + 4 + (2 * M + 3))).2
    nlinarith

end Generic

/-! ### The programs -/

/-- `5 := 1^n`. -/
def ph1 : Prog 9 := unaryB 0 2 3 5 4
/-- Count down `1^n`. -/
def ph2 : Prog 9 := burn 5 8 2
/-- `6 := 1^w`. -/
def ph3 : Prog 9 := unaryB 1 2 3 6 4
/-- Count down `1^w`. -/
def ph4 : Prog 9 := burn 6 8 2
/-- One round of the template loop: `7 := 7 ++ 1^w`. -/
def body5 : Prog 9 := .seq (.prim (.copy 8 6)) (.loop 8 (.prim (.snoc 7 true)))
/-- `7 := 1^(n w)`, consuming `1^n`. -/
def ph5 : Prog 9 := .loop 5 body5
/-- Count down `1^(n w)`. -/
def ph6 : Prog 9 := burn 7 8 2

def pre : Prog 9 := .seq ph1 (.seq ph2 (.seq ph3 (.seq ph4 (.seq ph5 ph6))))

/-- Move the coins to tape `0`, clear the other tapes. -/
def post : Prog 9 :=
  .seq (.prim (.copy 0 3)) (.seq (.prim (.clear 1)) (.seq (.prim (.clear 2))
    (.seq (.prim (.clear 3)) (.seq (.prim (.clear 4)) (.seq (.prim (.clear 5))
      (.seq (.prim (.clear 6)) (.seq (.prim (.clear 7)) (.prim (.clear 8)))))))))

theorem wf_pre : pre.WF := by
  simp [pre, ph1, ph2, ph3, ph4, ph5, ph6, body5, burn, unaryB, unaryBody, Prog.WF,
    Prog.Preserves, Prim.writes]

theorem wf_post : post.WF := by simp [post, Prog.WF]

/-! ### Stores -/

def U0 (n w : ℕ) : Tape.Store 9 := ofList [Wb n, Wb w]
def U1 (n w : ℕ) : Tape.Store 9 := ofList [Wb n, Wb w, [], [], [], List.replicate n true]
def U3 (n w : ℕ) : Tape.Store 9 :=
  ofList [Wb n, Wb w, [], [], [], List.replicate n true, List.replicate w true]
/-- The rounds of the template loop, without the counter `5`. -/
def G5 (n w a : ℕ) : Tape.Store 9 :=
  ofList [Wb n, Wb w, [], [], [], [], List.replicate w true, List.replicate a true]
def U5 (n w : ℕ) : Tape.Store 9 := G5 n w (n * w)

theorem run1 (n w : ℕ) : run ph1 (U0 n w) = U1 n w := by
  rw [ph1, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  funext i
  fin_cases i <;> simp [U0, U1, Wb, bitsVal_bitsBE_size]

theorem run2 (n w : ℕ) : run ph2 (U1 n w) = U1 n w := run_burn (by decide) _ rfl rfl

theorem run3 (n w : ℕ) : run ph3 (U1 n w) = U3 n w := by
  rw [ph3, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  funext i
  fin_cases i <;> simp [U1, U3, Wb, bitsVal_bitsBE_size]

theorem run4 (n w : ℕ) : run ph4 (U3 n w) = U3 n w := run_burn (by decide) _ rfl rfl

theorem body5_copy (n w a : ℕ) (v : List Bool) :
    run (.prim (.copy 8 6)) (Function.update (G5 n w a) 5 v) =
      Function.update (Function.update (Function.update (G5 n w a) 5 v) 7
        (List.replicate a true)) 8 (List.replicate w true) := by
  funext i
  fin_cases i <;> simp [G5, run_prim, Prim.apply]

theorem hstep5 (n w a : ℕ) (v : List Bool) :
    run body5 (Function.update (G5 n w a) 5 v) = Function.update (G5 n w (a + w)) 5 v := by
  rw [body5, run_seq, body5_copy, run_fill (by decide)]
  funext i
  fin_cases i <;> simp [G5]

theorem iterate_add (w : ℕ) : ∀ n, (fun a => a + w)^[n] 0 = n * w
  | 0 => by simp
  | n + 1 => by rw [Function.iterate_succ_apply', iterate_add w n]; ring

theorem U3_eq (n w : ℕ) : U3 n w = Function.update (G5 n w 0) 5 (List.replicate n true) := by
  funext i
  fin_cases i <;> simp [U3, G5]

theorem run5 (n w : ℕ) : run ph5 (U3 n w) = U5 n w := by
  rw [ph5, U3_eq, run_loop_iter 5 body5 (G5 n w) (· + w) (fun _ => True)
    (fun a v _ => hstep5 n w a v) (fun _ _ => trivial) _ _ trivial, List.length_replicate,
    iterate_add]
  funext i
  fin_cases i <;> simp [U5, G5]

theorem run6 (n w : ℕ) : run ph6 (U5 n w) = U5 n w := run_burn (by decide) _ rfl rfl

theorem run_pre (n w : ℕ) : run pre (U0 n w) = U5 n w := by
  rw [pre, run_seq, run1, run_seq, run2, run_seq, run3, run_seq, run4, run_seq, run5, run6]

theorem run_post (n w : ℕ) (l : List Bool) :
    run post (Function.update (U5 n w) 3 l) = ofList [l] := by
  funext i
  fin_cases i <;> simp [post, U5, G5, run_prim, Prim.apply]

/-! ### Correctness -/

theorem inputStore_eq (n w : ℕ) : Uniform.inputStore 9 [n, w] [] = U0 n w := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, Uniform, U0, Wb]

theorem randAt_eq (n w : ℕ) : Uniform.randAt [n, w] = n * w := rfl

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : Uniform.Admissible ps xs) :
    ∃ n w, ps = [n, w] ∧ xs = [] := by
  obtain ⟨hps, ⟨hxl, -⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [n, w], [], _, _ => exact ⟨n, w, rfl, rfl⟩

theorem outputStore_eq (n w : ℕ) (l : List Bool) (hl : l.length = n * w) :
    Uniform.outputStore0 9 [n, w] (Uniform.meaning [n, w] [] l) = ofList [l] := by
  have e : Uniform.meaning [n, w] [] l = [chunks n w l] := rfl
  have ho : Uniform.outputStore0 9 [n, w] [chunks n w l] = ofList [unchunk w (chunks n w l)] := by
    funext i
    fin_cases i <;> simp [Component.outputStore0, Component.words, Uniform, pt, Component.env, Size.eval, unchunk,
      List.lookup]
  rw [e, ho, unchunk_chunks_of_length hl]

theorem implements :
    (toComponent (coinsMachine pre 3 7 (relay Uniform post))).Implements Uniform
      (coinsSteps Uniform pre 3 7 (relay Uniform post)) :=
  implements_coins₂ Uniform pre post (by decide) wf_pre rfl wf_post rfl (P := Finset.univ)
    (Q := ∅) (fun i _ => by simp only [ParamOrBlank, Uniform, List.length_cons, List.length_nil]; omega)
    (Finset.empty_subset _) (Finset.notMem_empty _) (obP_univ pre rfl) (by obp_tac) (by decide)
    (fun ps xs h => by
      obtain ⟨n, w, rfl, rfl⟩ := admissible h
      rw [inputStore_eq, run_pre]; rfl)
    (fun ps xs h => by
      obtain ⟨n, w, rfl, rfl⟩ := admissible h
      rw [inputStore_eq, run_pre, randAt_eq]; simp [U5, G5])
    (fun ps xs h l hl => by
      obtain ⟨n, w, rfl, rfl⟩ := admissible h
      rw [inputStore_eq, run_pre, run_post, outputStore_eq n w l hl])

/-! ### Running time -/

/-- A bound on every word along the run (but for one bit). -/
def L (n w : ℕ) : ℕ := Nat.size n + Nat.size w + n + w + n * w

theorem maxLen_G5 (n w a : ℕ) (ha : a ≤ L n w) : maxLen (G5 n w a) ≤ L n w := by
  simp only [L] at ha
  rw [maxLen_le_iff]; intro i; fin_cases i <;> simp [G5, length_Wb, L] <;> omega

theorem maxLen_U0 (n w : ℕ) : maxLen (U0 n w) ≤ L n w := by
  rw [maxLen_le_iff]; intro i; fin_cases i <;> simp [U0, length_Wb, L] <;> omega

theorem maxLen_U1 (n w : ℕ) : maxLen (U1 n w) ≤ L n w := by
  rw [maxLen_le_iff]; intro i; fin_cases i <;> simp [U1, length_Wb, L] <;> omega

theorem maxLen_U3 (n w : ℕ) : maxLen (U3 n w) ≤ L n w := by
  rw [maxLen_le_iff]; intro i; fin_cases i <;> simp [U3, length_Wb, L] <;> omega

theorem maxLen_U5 (n w : ℕ) : maxLen (U5 n w) ≤ L n w := maxLen_G5 n w _ (by simp only [L]; omega)

theorem time1 (n w : ℕ) : exactTime ph1 (U0 n w) ≤ 20 * (Nat.size n + n + 1) * (L n w + 2) := by
  have h := exactTime_le_cnt _ _ (maxLe_unaryB (src := 0) (rem := 2) (cnt := 3) (dst := 5)
    (tmp := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (U0 n w) rfl rfl rfl rfl (M := L n w + 1)
    ((maxLen_U0 n w).trans (by omega))
    (by simp [U0, Wb, bitsVal_bitsBE_size, L]; omega))
  have h' := cnt_unaryB_le (src := 0) (rem := 2) (cnt := 3) (dst := 5) (tmp := 4) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (U0 n w) rfl rfl rfl rfl (L n w + 1)
  simp only [U0, ofList_apply, Fin.val_zero, List.getD_cons_zero, Wb, Component.length_bitsBE,
    bitsVal_bitsBE_size] at h'
  exact h.trans (h'.trans (le_of_eq (by ring)))

theorem time3 (n w : ℕ) : exactTime ph3 (U1 n w) ≤ 20 * (Nat.size w + w + 1) * (L n w + 2) := by
  have h := exactTime_le_cnt _ _ (maxLe_unaryB (src := 1) (rem := 2) (cnt := 3) (dst := 6)
    (tmp := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (U1 n w) rfl rfl rfl rfl (M := L n w + 1)
    ((maxLen_U1 n w).trans (by omega))
    (by simp [U1, Wb, bitsVal_bitsBE_size, L]; omega))
  have h' := cnt_unaryB_le (src := 1) (rem := 2) (cnt := 3) (dst := 6) (tmp := 4) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (U1 n w) rfl rfl rfl rfl (L n w + 1)
  simp only [U1, ofList_apply, Fin.val_one, List.getD_cons_zero, List.getD_cons_succ, Wb,
    Component.length_bitsBE, bitsVal_bitsBE_size] at h'
  exact h.trans (h'.trans (le_of_eq (by ring)))

theorem time2 (n w : ℕ) : n * (4 * n + 7) ≤ exactTime ph2 (U1 n w) ∧
    exactTime ph2 (U1 n w) ≤ 2 * L n w + 5 + n * (4 * L n w + 7) := by
  have := time_burn (c := 5) (D := 8) (Z := 2) (by decide) (by decide) (by decide) (U1 n w) rfl
    (maxLen_U1 n w)
  simpa [U1, ph2] using this

theorem time4 (n w : ℕ) : w * (4 * w + 7) ≤ exactTime ph4 (U3 n w) ∧
    exactTime ph4 (U3 n w) ≤ 2 * L n w + 5 + w * (4 * L n w + 7) := by
  have := time_burn (c := 6) (D := 8) (Z := 2) (by decide) (by decide) (by decide) (U3 n w) rfl
    (maxLen_U3 n w)
  simpa [U3, ph4] using this

theorem time6 (n w : ℕ) : n * w * (4 * (n * w) + 7) ≤ exactTime ph6 (U5 n w) ∧
    exactTime ph6 (U5 n w) ≤ 2 * L n w + 5 + n * w * (4 * L n w + 7) := by
  have := time_burn (c := 7) (D := 8) (Z := 2) (by decide) (by decide) (by decide) (U5 n w) rfl
    (maxLen_U5 n w)
  simpa [U5, G5, ph6] using this

/-- The cost of one round of the template loop. -/
def Rb (M w : ℕ) : ℕ :=
  2 * M + 3 + (1 + if List.replicate w true = [] then 1 else w * (2 * M + 4 + (2 * (M + 1) + 3)))

theorem cnt_body5 (M n w a : ℕ) (v : List Bool) :
    ComponentMachines.cnt M body5 (Function.update (G5 n w a) 5 v) = Rb M w := by
  show ComponentMachines.cnt M (.prim _) _ + ComponentMachines.cnt M (.loop 8 _) (run (.prim _) _) = _
  rw [body5_copy, cnt_loop_const M 8 _ _ (R := 2 * (M + 1) + 3) (fun _ _ => rfl)]
  simp [Rb, ComponentMachines.cnt, Prim.pad]

theorem iter5 (n w : ℕ) (j : ℕ) :
    (roundStep 5 body5)^[j] (U3 n w) =
      Function.update (G5 n w (j * w)) 5 ((List.replicate n true).drop j) := by
  rw [U3_eq, (iter_loop 5 body5 (G5 n w) (· + w) (fun _ => True) (fun a v _ => hstep5 n w a v)
    (fun _ _ => trivial) _ 0 trivial j).2, iterate_add]

theorem cnt5 (M n w : ℕ) : ComponentMachines.cnt M ph5 (U3 n w) =
    1 + if List.replicate n true = [] then 1 else n * (2 * M + 4 + Rb M w) := by
  rw [ph5, cnt_loop_const M 5 body5 _ (R := Rb M w) (fun j _ => by
    rw [iter5, tailAt_update, cnt_body5])]
  simp [U3]

theorem maxLe_body5 (n w a : ℕ) (v : List Bool) (ha : a + w ≤ n * w) (hv : v.length ≤ n) :
    MaxLe (L n w + 1) body5 (Function.update (G5 n w a) 5 v) := by
  have hL : n * w ≤ L n w := by simp only [L]; omega
  have hb : maxLen (Function.update (G5 n w a) 5 v) ≤ L n w :=
    maxLen_update_le _ _ _ (maxLen_G5 n w a (by omega)) (by simp only [L]; omega)
  refine ⟨hb.trans (Nat.le_succ _), ?_⟩
  rw [body5_copy]
  refine maxLe_loop (M := L n w) 8 _ _ (fun X h => maxLe_prim _ X (h.trans (Nat.le_succ _)))
    (Nat.le_succ _) fun i hi => ?_
  simp only [Function.update_self, List.length_replicate] at hi
  rw [(iter_loop 8 (.prim (.snoc 7 true))
    (fun d => Function.update (Function.update (G5 n w a) 5 v) 7 (List.replicate d true)) (· + 1)
    (fun _ => True) (fun d u _ => snoc_step (by decide) true _ d u) (fun _ _ => trivial)
    (List.replicate w true) a trivial i).2, ConstTM.iterate_add_one]
  refine maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hb ?_) ?_
  · simp; omega
  · simp; omega

theorem maxLe5 (n w : ℕ) : MaxLe (L n w + 1) ph5 (U3 n w) := by
  intro j hj
  have hj' : j < n := by simpa [U3] using hj
  have hjw : j * w + w ≤ n * w := by
    have := Nat.mul_le_mul_right w (show j + 1 ≤ n by omega); rw [Nat.add_mul] at this; omega
  rw [iter5, tailAt_update]
  have hjL : j * w ≤ L n w := by simp only [L]; omega
  refine ⟨maxLen_update_le _ _ _ ((maxLen_G5 n w (j * w) hjL).trans
    (Nat.le_succ _)) (by simp [L]; omega), maxLe_body5 n w _ _ hjw (by simp; omega)⟩

theorem time5 (n w : ℕ) :
    exactTime ph5 (U3 n w) ≤ 2 + n * (4 * L n w + 14 + w * (4 * L n w + 13)) := by
  have := exactTime_le_cnt _ _ (maxLe5 n w)
  have e : 2 * (L n w + 1) + 4 + (2 * (L n w + 1 + 1) + 3) = 4 * L n w + 13 := by ring
  rw [cnt5, Rb, e] at this
  generalize hI : (if List.replicate w true = [] then 1 else w * (4 * L n w + 13)) = I at this
  have h2 := (ite_nil_bounds (List.replicate w true) (4 * L n w + 13)).2
  rw [List.length_replicate, hI] at h2
  have h1 := (ite_nil_bounds (List.replicate n true)
    (2 * (L n w + 1) + 4 + (2 * (L n w + 1) + 3 + (1 + I)))).2
  rw [List.length_replicate] at h1
  have h3 : n * (2 * (L n w + 1) + 4 + (2 * (L n w + 1) + 3 + (1 + I))) ≤
      n * (4 * L n w + 14 + w * (4 * L n w + 13)) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem time_post (n w : ℕ) (l : List Bool) (hl : l.length ≤ L n w) :
    exactTime post (Function.update (U5 n w) 3 l) ≤ 9 * (2 * L n w + 3) := by
  have := exactTime_le_cnt (M := L n w) _ _ (maxLe_of_noGrow post rfl
    (Function.update (U5 n w) 3 l) (maxLen_update_le _ _ _ (maxLen_U5 n w) hl))
  have hc : ComponentMachines.cnt (L n w) post (Function.update (U5 n w) 3 l) = 9 * (2 * L n w + 3) := by
    simp only [post, ComponentMachines.cnt, Prim.pad]; ring
  omega

theorem sq3 (a b c : ℕ) : (a + b + c) * (a + b + c) ≤ 3 * (a * a + b * b + c * c) := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((b : ℤ) - c), sq_nonneg ((a : ℤ) - c)]

theorem canon_eq (n w : ℕ) : canon Uniform 9 [n, w] = U0 n w := inputStore_eq n w

theorem steps_eq (n w : ℕ) : coinsSteps Uniform pre 3 7 post [n, w] =
    exactTime ph1 (U0 n w) + (exactTime ph2 (U1 n w) + (exactTime ph3 (U1 n w) +
      (exactTime ph4 (U3 n w) + (exactTime ph5 (U3 n w) + exactTime ph6 (U5 n w))))) +
      (2 * (n * w) + 2) +
      exactTime post (Function.update (U5 n w) 3 (List.replicate (n * w) false)) := by
  rw [coinsSteps, canon_eq, run_pre, randAt_eq, pre, exactTime_seq, run1, exactTime_seq, run2,
    exactTime_seq, run3, exactTime_seq, run4, exactTime_seq, run5]

theorem steps_bounds (n w : ℕ) :
    n * n + w * w + n * w * (n * w) ≤ coinsSteps Uniform pre 3 7 post [n, w] ∧
      coinsSteps Uniform pre 3 7 post [n, w] ≤ 100 * (L n w + 2) * (L n w + 2) := by
  rw [steps_eq]
  have h1 := time1 n w
  have h2 := time2 n w
  have h3 := time3 n w
  have h4 := time4 n w
  have h5 := time5 n w
  have h6 := time6 n w
  have hp := time_post n w (List.replicate (n * w) false) (by simp only [List.length_replicate, L]; omega)
  have hn : n ≤ L n w := by simp only [L]; omega
  have hw : w ≤ L n w := by simp only [L]; omega
  have hnw : n * w ≤ L n w := by simp only [L]; omega
  constructor
  · nlinarith
  · have a1 : 20 * (Nat.size n + n + 1) * (L n w + 2) ≤ 20 * (L n w + 2) * (L n w + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by simp only [L]; omega))
    have a3 : 20 * (Nat.size w + w + 1) * (L n w + 2) ≤ 20 * (L n w + 2) * (L n w + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by simp only [L]; omega))
    have a2 : n * (4 * L n w + 7) ≤ (L n w + 2) * (4 * L n w + 7) := Nat.mul_le_mul_right _ (by omega)
    have a4 : w * (4 * L n w + 7) ≤ (L n w + 2) * (4 * L n w + 7) := Nat.mul_le_mul_right _ (by omega)
    have a6 : n * w * (4 * L n w + 7) ≤ (L n w + 2) * (4 * L n w + 7) :=
      Nat.mul_le_mul_right _ (by omega)
    have a5 : n * (4 * L n w + 14 + w * (4 * L n w + 13)) ≤
        (L n w + 2) * (4 * L n w + 14) + (L n w + 2) * (4 * L n w + 13) := by
      rw [Nat.mul_add, ← Nat.mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
    nlinarith

end UniformTM

/-- **`Uniform` on column primitives**, `Θ((n + w + n w)²)` steps. -/
def Uniform.tm : Impl Uniform :=
  coinsImpl Uniform Uniform.shaped UniformTM.pre 3 7 UniformTM.post
    (.mul (.add (.add "n" "w") (.mul "n" "w")) (.add (.add "n" "w") (.mul "n" "w")))
    UniformTM.implements (by decide)
    ⟨1000, by norm_num, fun ps hps => by
    match ps, hps with
    | [n, w], _ =>
      have h := UniformTM.steps_bounds n w
      have e1 : Uniform.env [n, w] "n" = n := rfl
      have e2 : Uniform.env [n, w] "w" = w := rfl
      simp only [Size.eval, e1, e2]
      simp only [UniformTM.L] at h
      have hs1 := size_le_self n
      have hs2 := size_le_self w
      have h3 := UniformTM.sq3 n w (n * w)
      set X := n + w + n * w
      constructor
      · have : Nat.size n + Nat.size w + n + w + n * w + 2 ≤ 2 * X + 2 := by omega
        have := Nat.mul_le_mul this this
        nlinarith
      · nlinarith⟩

end SigabaNeo.Circuit.Ops
