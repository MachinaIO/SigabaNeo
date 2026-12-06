import PE.Impl.RingBTVW.FamilyStreamDegree
import PE.Impl.RingBTVW.Prog.KeyTightGen
import PE.Impl.RingBTVW.Prog.KeyTightConf
import SigabaNeoStd.Machines.Prog.WeightedPolynomial
import PE.Impl.RingBTVW.FamilyBlockCost
import PE.Impl.RingBTVW.FamilyCostLower
import PE.Impl.RingBTVW.FamilyMachineStateDegree
import PE.Impl.RingBTVW.FamilySetupCharge

namespace AdvancedEncryption.RingBTVW.Family.KeyCost

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Lattices
open AdvancedEncryption.RingBTVW.Prog
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

open BlockParams SigabaNeo.Lattices.Algo
theorem cfgD (n : ℕ) : (cfg n).d = columns n := rfl

scoped macro "key_degree_tree" : tactic => `(tactic| repeat' first
  | with_reducible assumption
  | with_reducible exact ringUpper
  | with_reducible exact widthUpper
  | with_reducible exact digitsUpper
  | with_reducible exact columnsUpper
  | with_reducible exact PolyCost.const _
  | with_reducible apply PolyCost.add
  | with_reducible apply PolyCost.mul
  | with_reducible apply PolyCost.max
  | with_reducible apply PolyCost.pow
  | with_reducible apply PolyCost.sub
  | with_reducible apply PolyCost.size)
scoped macro "key_degree_bound" : tactic => `(tactic| (
  apply PolyCost.weaken
  · key_degree_tree
  · decide))
scoped macro "key_layout_degree" : tactic => `(tactic| (
  try simp only [lenPK, lenKA, lenCj, lenT, lenZ, lPsi, nJ, offBk, offWk, fixLen, fencLen, rowL,
    Enum.length_prod, Prog.len_fin, Prog.len_trap, Prog.len_col, Prog.len_Attr, Prog.len_Index,
    Prog.len_JC, Prog.len_AI, preTmpl, preTmplC, postTmpl, postTmplC, tmplMax, Prod.snd]
  try simp only [cfgD]
  key_degree_bound))


theorem budget_degree {m : ℕ → ℕ} (hm : PolyCost m 22) :
    PolyCost (fun n => keyBudget n (m n)) 22 := by
  unfold keyBudget
  key_layout_degree

/-- Input tapes used by the public stream call. Only the seed and front-end result are live. -/
def InputCharge (p : ℕ → XProg 256) (d : ℕ) : Prop :=
  ∀ x y : ℕ → ℕ, PolyCost x 22 → PolyCost y 22 →
    ∃ time space : ℕ → ℕ, PolyCost time d ∧ PolyCost space 22 ∧
      ∀ n, (p n).timeBoundT (wfIn (x n) (y n)) ≤ time n ∧
        ∀ i, (p n).lenBoundT (wfIn (x n) (y n)) i ≤ space n

abbrev StreamCharge := InputCharge stream

attribute [local irreducible] PolyCost in
theorem streamCharge_of_runAt {p d} (h : RunAt 22 d p) : InputCharge p d := by
  intro x y hx hy
  have hxy : PolyCost (fun n => max (x n) (y n)) 22 := PolyCost.max (f := x) (g := y) hx hy
  obtain ⟨t,s,ht,hs,hp⟩ := h (fun n => max (x n) (y n)) hxy
  refine ⟨t,s,ht,hs,fun n => ?_⟩
  have init (i : Fin 256) : wfIn (x n) (y n) i ≤ max (x n) (y n) := by
    simp only [wfIn,io2]; split_ifs <;> omega
  exact hp n (wfIn (x n) (y n)) init

attribute [local irreducible] PolyCost in
theorem block_charge {d : ℕ} (hd : 52 ≤ d) (hsr : StreamCharge d)
    (m : ℕ → ℕ) (hm : PolyCost m 22) :
    ∃ t s : ℕ → ℕ, PolyCost t d ∧ PolyCost s 22 ∧ ∀ n,
      Ph (bfX (cap n) (cfg n) (stream n)) (fun _ => m n) (t n) (v02 (s n)) := by
  let budget n := keyBudget n (m n)
  have hb : PolyCost budget 22 := budget_degree hm
  obtain ⟨tw,g,ht,hg,hw⟩ := hsr budget m hb hm
  let scratch n := max (g n) (budget n)
  have hs : PolyCost scratch 22 := PolyCost.max (f := g) (g := budget) hg hb
  let out n := postMd (lenPK (cap n) (cfg n)) (lenT (degree n) (modulusBits n) (digits n)) (scratch n)
  have ho : PolyCost out 22 := by unfold out postMd; key_layout_degree
  let sweep n := Sym.pEval (ρP (out n) (degree n) (modulusBits n) (digits n)) PostV.wGA
  have env : Sym.Degrees (fun n => ρP (out n) (degree n) (modulusBits n) (digits n)) [22,4,2,2] :=
    .cons ho <| .cons ringUpper <| .cons widthUpper <| .cons digitsUpper .nil
  have sw : PolyCost sweep 30 := (env.polyCost PostV.wGA).weaken (by decide +kernel)
  let t n := 256*(2*(m n+1)+3)+(2*(m n+1)+3)+(mvBitT (m n) (m n)+
    (preTV (budget n) (nJ (N := degree n) (cap n)) (lenZ (cfg n)+rowL (degree n) (modulusBits n) (digits n))+
    (tw n + postTVv (lenPK (cap n) (cfg n)) (lenT (degree n) (modulusBits n) (digits n))
      (offWk (cap n) (cfg n)) (lenZ (cfg n)) (scratch n) (sweep n))))
  have pre : PolyCost (fun n => preTV (budget n) (nJ (N := degree n) (cap n))
        (lenZ (cfg n) + rowL (degree n) (modulusBits n) (digits n))) 52 := by
    unfold preTV wTV getT prefT
    key_layout_degree
  have postTime : PolyCost (fun n => postTVv (lenPK (cap n) (cfg n)) (lenT (degree n) (modulusBits n) (digits n))
      (offWk (cap n) (cfg n)) (lenZ (cfg n)) (scratch n) (sweep n)) 52 := by
    unfold postTVv postMd getT prefT
    key_layout_degree
  have copyTime : PolyCost (fun n => 256*(2*(m n+1)+3)+(2*(m n+1)+3)) 22 := by key_degree_bound
  have moveTime : PolyCost (fun n => mvBitT (m n) (m n)) 22 := by unfold mvBitT; key_degree_bound
  have clock : PolyCost t d := (copyTime.add (moveTime.add (pre.add (ht.add postTime)))).weaken (by omega)
  refine ⟨t,out,clock,ho,fun n => ?_⟩
  have post : ∀ x ∈ postTmpl (degree n) (modulusBits n) (digits n), x.2 ≤ out n := by
    intro x hx
    have h : tmplMax (postTmpl (degree n) (modulusBits n) (digits n)) ≤ budget n := by unfold budget keyBudget; omega
    exact (le_tmplMax _ x hx).trans (h.trans ((le_max_right ..).trans (by unfold out postMd; omega : scratch n ≤ out n)))
  have H := hw n
  have phase := ph_bfX_v (hk := cap n) (c := cfg n) (X := budget n) (Lw := budget n)
    (a := m n) (LF := m n) (Tw := tw n) (Gw := scratch n) (Mβ := m n)
    H.1 (fun i => (H.2 i).trans (le_max_left ..)) (wfB2S_clear _ _ _ _)
    (by unfold budget keyBudget; omega) (by unfold budget keyBudget; omega)
    (by unfold budget keyBudget; omega) (by unfold budget keyBudget; omega)
    (by unfold budget keyBudget; omega) (by unfold budget keyBudget; omega) post
    (β := fun _ => m n) le_rfl le_rfl (fun _ => le_rfl)
  intro l hl
  have r := phase l hl
  exact ⟨r.1.trans (by dsimp only [t]; gcongr; exact postTV_le _ _ _ _ _ _ _ _ _ post le_rfl),r.2⟩

open AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram
open SigabaNeo.Tape.Prog

theorem smallWidth n : (keyCfg n).sW.length = modulusBits n := (keyCfg_valid n).hsl
theorem highWidth n : (powW (modulusBits n) ((keyCfg n).B-1)).length = modulusBits n := length_powW ..
private theorem keyB n : (keyCfg n).B = boxBits n := rfl

private theorem boxDegree : PolyCost boxBits 2 := (PolyCost.const _).mul (scaleUpper.pow 2)

private theorem tryCoinsDegree : PolyCost (fun n => (keyCfg n).m) 12 := by
  have eq n := (keyCfg_valid n).hm.symm
  have hB := boxDegree
  simp only [Algo.nCoef_trap, cfgD, keyB, Algo.nT] at eq
  simp only [eq]
  key_degree_bound

private theorem keySweepDegree : Sym.pDegree [22,4,2,2,6,2,16,2,12] KeyV.wKR ≤ 30 := by
  set_option maxRecDepth 120000 in decide +kernel

/-- The initialized window uses separate polynomial degrees for the sampler, templates and public key. -/
theorem windowTail_degree {g : ℕ → ℕ} (hg : PolyCost g 22) :
    PolyCost (fun n => winTV (cap n) (cfg n) (g n) (keyCfg n)) 52 := by
  have hpk : PolyCost (fun n => lenPK (cap n) (cfg n)) 16 := by key_layout_degree
  have htop : PolyCost (fun n => winTop (cap n) (cfg n) (g n)) 22 := by
    unfold winTop
    key_degree_bound
  have hT : PolyCost (fun n => Algo.nT (digits n)) 2 := by
    unfold Algo.nT
    key_degree_bound
  have env : Sym.Degrees (fun n => ρK (cap n) (cfg n) (g n) (keyCfg n)) [22,4,2,2,6,2,16,2,12] :=
    .cons htop <| .cons ringUpper <| .cons widthUpper <| .cons digitsUpper <|
    .cons columnsUpper <| .cons hT <| .cons hpk <| .cons boxDegree <| .cons tryCoinsDegree .nil
  have ht := (env.polyCost KeyV.wKR).weaken keySweepDegree
  have hm := tryCoinsDegree
  simp only [winTV,smallWidth,highWidth,coinT,etT,frT,prefT]
  key_degree_bound

theorem templateUpper : PolyCost
    (fun n => tmplMax (keyTmplR (cap n) (cfg n) (keyCfg n))) 22 := by
  have hbox := boxDegree
  have hM := tryCoinsDegree.weaken (show 12 ≤ 22 by decide)
  simp only [keyTmplR, keyTmpl, List.cons_append, List.nil_append, tmplMax, Prod.snd, keyB, cfgD, Algo.nT]
  key_layout_degree

attribute [local irreducible] PolyCost in
/-- Charged time of the actual key window, entered with only the two result tapes populated. -/
theorem window_clock_degree {l : ℕ → Fin 256 → ℕ} {g : ℕ → ℕ} (hg : PolyCost g 22)
    (hl : ∀ n, l n ≤ v02 (g n)) :
    PolyCost (fun n => (winTail (cap n) (cfg n) (keyCfg n)).timeBoundT (l n)) 52 := by
  let size n := max (g n) (max (modulusBits n) (tmplMax (keyTmplR (cap n) (cfg n) (keyCfg n))))
  have hs := PolyCost.max hg (PolyCost.max widthUpper templateUpper)
  have bound : PolyCost (fun n => winTV (cap n) (cfg n) (size n) (keyCfg n)) 52 :=
    windowTail_degree (g := size) hs
  apply PolyCost.mono (g := fun n => winTV (cap n) (cfg n) (size n) (keyCfg n)) bound
  intro n
  have htop : size n ≤ winTop (cap n) (cfg n) (size n) :=
    Nat.le_trans (Nat.le_add_right _ _) ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hk : modulusBits n ≤ winTop (cap n) (cfg n) (size n) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans htop)
  have ht : ∀ x ∈ keyTmplR (cap n) (cfg n) (keyCfg n), x.2 ≤ winTop (cap n) (cfg n) (size n) :=
    fun x hx => (le_tmplMax _ x hx).trans ((le_max_right _ _).trans ((le_max_right _ _).trans htop))
  have hentry : l n ≤ v02 (size n) := by
    intro i
    apply (hl n i).trans
    simp only [v02]
    split <;> first | exact le_max_left .. | exact le_rfl
  exact (ph_winTail_v (cap n) (cfg n) (size n) (keyCfg n) (smallWidth n).le (highWidth n).le
    hk ht (l n) hentry).1

theorem dummyDegree : PolyCost
    (fun n => ((keyEnc (N := degree n) (K := modulusBits n) (cfg n)).enc (dummyKey (cfg n))).length) 22 := by
  simp only [length_enc_fixLen, fixLen, Algo.len_fin, Algo.len_col, Algo.len_trapCol]
  simp only [cfgD]
  key_degree_bound

end AdvancedEncryption.RingBTVW.Family.KeyCost
