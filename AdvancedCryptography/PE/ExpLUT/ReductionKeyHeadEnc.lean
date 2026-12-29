import PE.ExpLUT.ReductionKeyState
import PE.ExpLUT.ReductionOracleSelMidOk
import PE.ExpLUT.ReductionOracleSelChanRun

/-!
# The head of `key`: the buffers of ring elements of the encoding

On the encoding of a good state with a selected secret `σ` (and a query word), the buffers of
ring elements of `key` hold `sig0`: the view in `mpk` and `ct`, the programming rows in `Zm`, the
constants `one`, `e10`, `e01`, `g0`, and zero in every other buffer (`krep_init`). The fields of
`HeadOut` about these buffers follow (`zmAt_sig0`, `g0_sig0`, ...).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib Arch Dim
open Arch.EncRun Oracle
open AdvancedCryptography.PE.BranchingProgram

variable (C : Consts)

/-- The programming rows of the selection coins `cs`, as ring elements (as `zmOf`). -/
def zmL (cs : List Bool) : List (Rg C.D) :=
  ((cs.drop (offZ C.D C.κ (floodBits C.S C.κ))).take ((prL C.D C.κ).length * C.D.mb)).map
    fun z => (bitVal z : Rg C.D)

/-- The ring elements of the buffers of `key` in the encoding. -/
def sig0 (ml cl zl : List (Rg C.D)) : KB → ℕ → Rg C.D
  | .mpk => fun p => ml.getD p 0
  | .ct => fun p => cl.getD p 0
  | .Zm => fun p => zl.getD p 0
  | .one => fun _ => 1
  | .e10 => fun p => ([1, 0] : List (Rg C.D)).getD p 0
  | .e01 => fun p => ([0, 1] : List (Rg C.D)).getD p 0
  | .g0 => fun p => (gL C 0).getD p 0
  | _ => fun _ => 0

variable (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ)

/-- The view of a secret. -/
abbrev vwOf (σ : Growing.Attribute C.κ × List Bool) : MPKt C.D C.κ × CTt C.D C.κ :=
  redView C.D C.κ C.S (floodBits C.S C.κ) inst (Predicate.attr σ.1) σ.2

theorem qk_of (w : List Bool) (x : String) (h1 : x ≠ "r.ql") (h2 : x ≠ "r.q") :
    qk C (fE C inst il st) w x = fE C inst il st x := by
  simp only [qk, Function.update_of_ne h1, Function.update_of_ne h2]

theorem kb_ne_ql (b : KB) : b.name ≠ "r.ql" := by cases b <;> decide
theorem kb_ne_q (b : KB) : b.name ≠ "r.q" := by cases b <;> decide

private theorem rlist_zeros (D : Dims) (n : ℕ) :
    List.replicate (n * D.N) 0 = rlist D.N D.K n (fun _ ↦ (0 : Rg D)) :=
  (rlist_zero D.N D.K n).symm

theorem zero_case (w : List Bool) (b : KB) (hb : b.name ∉ valNames) :
    qk C (fE C inst il st) w b.name =
      rlist C.D.N C.D.K (b.len C.D C.κ) (fun _ ↦ (0 : Rg C.D)) := by
  rw [qk_of C inst il st w _ (kb_ne_ql b) (kb_ne_q b), fE_none C inst il st _ hb, ownL_kb]
  exact rlist_zeros C.D _

theorem length_zmL (cs : List Bool) (h : cs.length = selN C.D C.κ (floodBits C.S C.κ)) :
    (zmL C cs).length = KB.Zm.len C.D C.κ := by
  rw [zmL, List.length_map, List.length_take, List.length_drop, h, selN]
  show _ = nP C.D C.κ * C.D.mb
  rw [← sm_length_prL]
  omega

theorem gL_len : (gL C 0).length = KB.g0.len C.D C.κ := by
  rw [length_gL]; rfl

private theorem rlist_getD (D : Dims) (l : List (Rg D)) {n : ℕ} (h : l.length = n) :
    l.flatMap (coefsOf D) = rlist D.N D.K n (fun i ↦ l.getD i 0) :=
  (rlist_of_getD D h (fun _ _ ↦ rfl)).symm

private theorem rlist_one (D : Dims) :
    coefsOf D 1 = rlist D.N D.K 1 (fun _ ↦ (1 : Rg D)) := by
  have h := rlist_of_getD D (n := 1) (l := [1]) (f := fun _ ↦ 1) rfl (by
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    rfl)
  simpa using h.symm

private theorem sig0_rep (F : String → List ℕ) (ml cl zl : List (Rg C.D))
    (hm : F "r.mpk" = coefsL C ml) (hc : F "r.ct" = coefsL C cl)
    (hz : F "r.Zm" = coefsL C zl) (ho : F "r.one" = coefsOf C.D 1)
    (h10 : F "r.e10" = coefsL C [1, 0]) (h01 : F "r.e01" = coefsL C [0, 1])
    (hg : F "r.g0" = gRow C 0)
    (hml : ml.length = KB.mpk.len C.D C.κ) (hcl : cl.length = KB.ct.len C.D C.κ)
    (hzl : zl.length = KB.Zm.len C.D C.κ)
    (hs : ∀ b : KB, b.name ∉ valNames →
      F b.name = rlist C.D.N C.D.K (b.len C.D C.κ) (fun _ ↦ (0 : Rg C.D))) :
    KRep C F (sig0 C ml cl zl) := by
  intro b
  cases b
  case mpk => exact hm.trans (rlist_getD C.D ml hml)
  case ct => exact hc.trans (rlist_getD C.D cl hcl)
  case Zm => exact hz.trans (rlist_getD C.D zl hzl)
  case one => exact ho.trans (rlist_one C.D)
  case e10 => exact h10.trans (rlist_getD C.D [1, 0] (n := 2) rfl)
  case e01 => exact h01.trans (rlist_getD C.D [0, 1] (n := 2) rfl)
  case g0 => exact hg.trans (rlist_getD C.D (gL C 0) (gL_len C))
  all_goals exact hs _ (by decide +kernel)

/-- **The encoding with a query word holds `sig0`.** -/
theorem krep_init (hG : Good C st) (w : List Bool) (σ : Growing.Attribute C.κ × List Bool)
    (hsec : st.sec = some σ) :
    KRep C (qk C (fE C inst il st) w)
      (sig0 C (mpkList (vwOf C inst σ).1) (ctList (vwOf C inst σ).2) (zmL C σ.2)) := by
  refine sig0_rep C _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (length_zmL C σ.2 (hG.2 σ hsec).2) (zero_case C inst il st w)
  · rw [qk_of C inst il st w _ (by decide) (by decide)]
    simp only [fE_mpk, hsec, Option.map_some, Option.getD_some, vwOf]
  · rw [qk_of C inst il st w _ (by decide) (by decide)]
    simp only [fE_ct, hsec, Option.map_some, Option.getD_some, vwOf]
  · rw [qk_of C inst il st w _ (by decide) (by decide)]
    simp only [fE_Zm, hsec, Option.map_some, Option.getD_some, zmOf, zmL]
  · rw [qk_of C inst il st w _ (by decide) (by decide)]
    simp [fE, ownVal]
  · rw [qk_of C inst il st w _ (by decide) (by decide)]
    simp [fE, ownVal]
  · rw [qk_of C inst il st w _ (by decide) (by decide)]
    simp [fE, ownVal]
  · rw [qk_of C inst il st w _ (by decide) (by decide)]
    simp [fE, ownVal]
  · rw [length_mpkList, nMPK_eq]
    rfl
  · rw [length_ctList, nCT_eq]
    rfl

/-! ### The fields of `HeadOut` on the ring elements -/

variable {C}

theorem zmAt_sig0 (ml cl : List (Rg C.D)) (cs : List Bool)
    (h : cs.length = selN C.D C.κ (floodBits C.S C.κ)) :
    ZmAt C.D C.κ (sig0 C ml cl (zmL C cs) .Zm) (zrOf C.S C.κ cs) := by
  intro p w
  show (zmL C cs).getD _ 0 = bitVal ((cs.drop (offZ C.D C.κ (floodBits C.S C.κ))).getD _ false)
  have hlen : (cs.drop (offZ C.D C.κ (floodBits C.S C.κ))).length ≤
      (prL C.D C.κ).length * C.D.mb := by
    rw [List.length_drop, h, selN]; omega
  rw [zmL, List.take_of_length_le hlen]
  generalize cs.drop (offZ C.D C.κ (floodBits C.S C.κ)) = L
  generalize (prL C.D C.κ).idxOf p * C.D.mb + (w : ℕ) = i
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getD_eq_getElem _ _ hi]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
    simp [bitVal]

theorem g0_sig0 (ml cl zl : List (Rg C.D)) :
    ∀ q < C2 C.D, sig0 C ml cl zl .g0 q = g0F C.D q := by
  intro q hq
  have hK := C.D.K_pos
  show (gL C 0).getD q 0 = _
  unfold gL g0F
  rw [List.getD_eq_getElem _ _ (by simpa using hq), List.getElem_map, List.getElem_range]
  by_cases h : q < C.D.K
  · rw [ite_eq_left (Nat.div_eq_of_lt h), ite_eq_left h, Nat.mod_eq_of_lt h]
  · rw [ite_eq_right (by rw [Nat.div_eq_zero_iff]; omega), ite_eq_right h]

theorem scratch_sig0 (ml cl zl : List (Rg C.D)) :
    ∀ b ∈ scratchKB, ZeroAt C.D (sig0 C ml cl zl b) (b.len C.D C.κ) := by
  intro b hb r _
  cases b
  case mpk | ct | Zm | one | e10 | e01 | g0 => exact absurd hb (by decide +kernel)
  all_goals rfl

theorem zero_sig0 (ml cl zl : List (Rg C.D)) :
    ZeroAt C.D (sig0 C ml cl zl .zero) (KB.zero.len C.D C.κ) := fun _ _ => rfl

end AdvancedCryptography.ExpLUT.Red.Key

end
