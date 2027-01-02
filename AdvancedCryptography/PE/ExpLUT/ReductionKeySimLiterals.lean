import PE.ExpLUT.ReductionKeySimWords

/-!
# The non-ring inputs of a simulation step

The exponent words and lookup table left by the head are preserved by every ring write.
Their declared lengths and widths follow from `KFits`, including those of the state and
address words even for an arbitrary abstract branching program in `HeadOut`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Sim

open SigabaNeo.Encode

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

variable {D : Dims} {C : Consts} {F₀ : String → List ℕ} {env : String → ℕ} {σ : Mem C.D}

/-- The data of a read-only word buffer at the entry to a step. -/
theorem wordPort {x : String} {n w : ℕ} (A : Implementation) (a : Algorithm)
    (hf : KFits C F₀) (hx : (oimp C).buffer? x = some ⟨x, .const n, .const w⟩) :
    x ∈ ownNames C ∧ (F₀ x).length = n ∧ ∀ y ∈ F₀ x, y < 2 ^ w := by
  obtain ⟨hm, hb, _, _, hl, hw⟩ := oimp_buf C A 0 a hx
  obtain ⟨hl', hw'⟩ := hf _ hb
  exact ⟨hm, hl'.trans (hl 0 C.oenv).symm, fun y hy ↦ by
    have h : w = ownW C x := hw 0 C.oenv
    rw [h]
    exact hw' y hy⟩

theorem meaningMonomial (D : Dims) (v : ℕ) (cs : List Bool) :
    MonoMul.meaning [D.N, D.K, D.b, 1] [[v]] cs =
      [rlist D.N D.K 1 fun _ ↦ (setting D).E.X ^ v] := by
  change [rcoefs D.N D.K ((setting D).E.X ^ (1 * v))] = _
  rw [Nat.one_mul, rlist_one]

def monoWrite (σ : Mem D) (b : KB) (v : ℕ) : Mem D :=
  write σ b 0 1 (fun _ ↦ (setting D).E.X ^ v)

theorem monoRead (σ : Mem D) (b : KB) (v : ℕ) :
    monoWrite σ b v b 0 = (setting D).E.X ^ v := by
  rw [monoWrite, write_eq, upd_all _ _ _ (by decide : 0 < 1)]

theorem stepMonomial {x : String} {b : KB} {i v L : ℕ}
    (hf : KFits C F₀) (hx : (oimp C).buffer? x = some ⟨x, .const L, .const (C.oenv "b")⟩)
    (hu : ∀ k : KB, k.name ≠ x) (hi : env "i" = i) (hil : i < L)
    (hv : (F₀ x).getD i 0 = v) (hb : 1 ≤ b.len C.D C.κ) :
    Step C F₀ env (monomial C x b) σ (monoWrite σ b v) := by
  apply Step.of_out
  intro A k a s F hr hfr
  obtain ⟨hm, hl, hw⟩ := wordPort A a hf hx
  have e := hfr x hu
  have hlt : i < (F₀ x).length := hl.symm ▸ hil
  have hv' : v < 2 ^ C.D.b := by
    rw [← hv, List.getD_eq_getElem _ _ hlt, ← oe_b C]
    exact hw _ (List.getElem_mem _)
  let ps := [z C "N", z C "K", z C "b", Size.const 1]
  have hps : ps.map (·.eval k env) = [C.D.N, C.D.K, C.D.b, 1] := by unfold ps; simIx
  have hin : MonoMul.inputs = [pt "x" 1 "E"] := rfl
  have hidx : (Index.mk (.var "i") []).eval k env = i := by
    simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hi]
  have hrd : rdIns k env F ⟨MonoMul, MonoMul.tm⟩ ps [⟨x, ⟨.var "i", []⟩⟩] = [[v]] := by
    simp only [rdIns, hin, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
    change [((F x).drop _).take 1] = _
    rw [e, hidx, take_drop_one hlt, hv]
  refine k_call (op := ⟨MonoMul, MonoMul.tm⟩) (ps := ps) (bo := b) (io := origin)
    (oo := 0) (n := 1) hr rfl rfl ?_ ?_ rfl (by rw [hps]; rfl)
    (fun cs ↦ by rw [hrd, hps]; exact meaningMonomial C.D v cs)
    (by simIx) (by rw [zero_add]; exact hb)
  · simp only [hin, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton]
    rintro q rfl
    refine ⟨hm, ?_⟩
    change (Index.mk (.var "i") []).eval k env + 1 ≤ (F x).length
    rw [hidx, e]
    exact hlt
  · rw [hrd]
    simp only [hin, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton]
    rintro q rfl r hy
    obtain rfl := List.mem_singleton.mp hy
    rw [hps]
    exact hv'

theorem stepState {i : ℕ} {f : ℕ → ℕ}
    (hf : KFits C F₀) (hi : env "i" = i) (hik : i < C.κ)
    (h : F₀ "r.zst" = (List.range (C.κ + 1)).map f) :
    Step C F₀ env (monomial C "r.zst" .mu) σ (monoWrite σ .mu (f i)) := by
  refine stepMonomial hf (ob_zst C) (by intro b; cases b <;> decide) hi ?_ ?_ le_rfl
  · rw [oe_kk]
    omega
  · rw [h]
    simp [List.getD_eq_getElem?_getD, show i < C.κ + 1 by omega]

theorem stepAddress {i : ℕ} {f : ℕ → ℕ}
    (hf : KFits C F₀) (hi : env "i" = i) (hik : i < C.κ)
    (h : F₀ "r.ust" = (List.range C.κ).map f) :
    Step C F₀ env (monomial C "r.ust" .mu2) σ (monoWrite σ .mu2 (f i)) := by
  refine stepMonomial hf (ob_ust C) (by intro b; cases b <;> decide) hi ?_ ?_ le_rfl
  · rw [oe_kk]
    exact hik
  · rw [h]
    simp [List.getD_eq_getElem?_getD, hik]

theorem meaningCoefficients {κ i : ℕ} (Fb : BP (Pos κ)) (hT : Fb.T = κ) (hi : i < κ)
    {L M : List ℕ} (hL : ∀ u < 2 ^ D.b, L.getD (i * 2 ^ D.b + u) 0 = Fb.table i u)
    (hM : M = Key.modeL κ) (cs : List Bool) :
    LutCoefs.meaning [D.N, D.K, D.b, D.b]
      [((L.drop (i * 2 ^ D.b)).take (2 ^ D.b)), (M.drop i).take 1] cs =
        [rlist D.N D.K (2 ^ D.b) (Fb.coefs (setting D) i)] := by
  let t := (L.drop (i * 2 ^ D.b)).take (2 ^ D.b)
  change [rlist D.N D.K (2 ^ D.b) fun j ↦
    if ((M.drop i).take 1).headD 0 = 0 then
      lutc D.N D.K D.b (fun u ↦ monoX D.N ^ t.getD u 0) j
    else lutc D.N D.K D.b (fun u ↦ ((t.getD u 0 : ℕ) : RR D.N D.K)) j] = _
  have hm : ((M.drop i).take 1).headD 0 = if i + 1 < κ then 0 else 1 := by
    rw [KGA.headD_take_drop, hM]
    exact KGA.getD_modeL hi
  have hl : ∀ u < 2 ^ D.b, t.getD u 0 = Fb.table i u := by
    intro u hu
    unfold t
    rw [KGA.getD_take_drop _ _ hu, hL u hu]
  rw [hm]
  refine congrArg (fun l ↦ [l]) (rlist_congr fun j _ ↦ ?_)
  rw [coefs_eq, hT]
  by_cases h : i + 1 < κ
  · rw [ite_eq_left h, ite_eq_left rfl, ite_eq_left h]
    exact KGA.lutc_congr (fun u hu ↦ by rw [hl u hu]; rfl) j
  · rw [ite_eq_right h, ite_eq_right (by decide), ite_eq_right h]
    exact KGA.lutc_congr (fun u hu ↦ by rw [hl u hu]) j

theorem stepCoef {i : ℕ} {Fb : BP (Pos C.κ)}
    (hf : KFits C F₀) (hi : env "i" = i) (hik : i < C.κ) (hT : Fb.T = C.κ)
    (hL : F₀ "r.tab" = Key.tabL C.S C.κ Fb) (hM : F₀ "r.mode" = Key.modeL C.κ) :
    Step C F₀ env (coefCall C) σ
      (write σ .coef 0 (2 ^ C.D.b) (Fb.coefs (setting C.D) i)) := by
  apply Step.of_out
  intro A k a s F hr hfr
  obtain ⟨mL, nL, wL⟩ := wordPort A a hf (ob_tab C)
  obtain ⟨mM, nM, wM⟩ := wordPort A a hf (ob_mode C)
  rw [oe_kk, oe_W] at nL
  rw [oe_b] at wL
  rw [oe_kk] at nM
  have eL := hfr "r.tab" (by intro b; cases b <;> decide)
  have eM := hfr "r.mode" (by intro b; cases b <;> decide)
  let ps := [z C "N", z C "K", z C "b", z C "b"]
  have hps : ps.map (·.eval k env) = [C.D.N, C.D.K, C.D.b, C.D.b] := by unfold ps; simIx
  have hin : LutCoefs.inputs = [pt "L" (.pow2 "b") "E", pt "mode" 1 1] := rfl
  let ixL : Index := ⟨.mul (.var "i") (z C "W"), []⟩
  let ixM : Index := ⟨.var "i", []⟩
  have hixL : ixL.eval k env = i * 2 ^ C.D.b := by
    simp only [ixL, Index.eval, z, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hi, oe_W]
  have hixM : ixM.eval k env = i := by
    simp only [ixM, Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hi]
  let ins : List Ref := [⟨"r.tab", ixL⟩, ⟨"r.mode", ixM⟩]
  have hrd : rdIns k env F ⟨LutCoefs, LutCoefs.tm⟩ ps ins =
      [((F₀ "r.tab").drop (i * 2 ^ C.D.b)).take (2 ^ C.D.b), ((F₀ "r.mode").drop i).take 1] := by
    simp only [rdIns, hin, ins, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
      hps, eL, eM, hixL, hixM]
    rfl
  refine k_call (op := ⟨LutCoefs, LutCoefs.tm⟩) (ps := ps) (ins := ins)
    (bo := .coef) (io := origin) (oo := 0) (n := 2 ^ C.D.b) hr rfl rfl ?_ ?_ rfl
    (by rw [hps]; rfl) ?_ (by simIx) (by rw [zero_add]; exact le_rfl)
  · simp only [hin, ins, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      or_false, hps]
    rintro q (rfl | rfl)
    · refine ⟨mL, ?_⟩
      change ixL.eval k env + 2 ^ C.D.b ≤ (F "r.tab").length
      rw [hixL, eL, nL]
      exact mul_add_le_mul hik
    · refine ⟨mM, ?_⟩
      change ixM.eval k env + 1 ≤ (F "r.mode").length
      rw [hixM, eM, nM]
      exact hik
  · rw [hrd]
    simp only [hin, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      or_false, hps]
    rintro q (rfl | rfl) y hy
    · exact wL y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
    · exact wM y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
  · intro cs
    rw [hrd, hps]
    apply meaningCoefficients Fb hT hik _ hM
    intro u hu
    rw [hL]
    exact KGA.getD_tabL C.S C.κ Fb hik hu

end AdvancedCryptography.ExpLUT.Red.Key.Sim

end
