import PE.ExpLUT.ReductionOracleSelMidViewM
import PE.ExpLUT.ReductionSetupRun

/-!
# The middle of `sel`: the meaning of the initial contents

`sigI F`: the ring elements read from the contents `F`. When every buffer of ring elements holds a
list of ring elements of its length (`srep_sigI`), `sigI F` is the meaning of `F`; its values at
the instance and the constants are those of the lists (`sigI_val`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Arch Dim Arch.EncRun

variable {C : Consts}

/-- The ring elements read from the contents. -/
def sigI (F : String → List ℕ) : SB → ℕ → Rg C.D := fun b => relems C.D.N C.D.K (F b.name)

theorem srep_sigI {F : String → List ℕ}
    (h : ∀ b : SB, ∃ f, F b.name = rlist C.D.N C.D.K (b.len C.D C.κ) f) : SRep C F (sigI F) := by
  intro b
  obtain ⟨f, hf⟩ := h b
  unfold sigI
  rw [hf]
  exact rlist_congr fun r hr => (EncRun.relems_rlist C.D f hr).symm

theorem map_range_getD' {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun r => l.getD r d) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem?_eq_getElem h2]

theorem flatMap_rlist (D : Dims) (l : List (Rg D)) :
    l.flatMap (coefsOf D) = rlist D.N D.K l.length (fun r => l.getD r 0) := by
  rw [rlist_eq, map_range_getD']

theorem ex_rlist {F : String → List ℕ} {b : SB} {l : List (Rg C.D)}
    (hF : F b.name = l.flatMap (coefsOf C.D)) (hl : l.length = b.len C.D C.κ) :
    ∃ f, F b.name = rlist C.D.N C.D.K (b.len C.D C.κ) f :=
  ⟨_, by rw [hF, flatMap_rlist, hl]⟩

theorem ex_zero {F : String → List ℕ} {b : SB}
    (hF : F b.name = List.replicate (b.len C.D C.κ * C.D.N) 0) :
    ∃ f, F b.name = rlist C.D.N C.D.K (b.len C.D C.κ) f :=
  ⟨fun _ => 0, by rw [hF, rlist_zero]⟩

theorem sigI_val {F : String → List ℕ} {b : SB} {l : List (Rg C.D)}
    (hF : F b.name = l.flatMap (coefsOf C.D)) {r : ℕ} (hr : r < l.length) :
    sigI F b r = l.getD r 0 := by
  unfold sigI
  rw [hF, flatMap_rlist, EncRun.relems_rlist C.D _ hr]

/-! ### The lists of the instance and the constants -/

variable (inst : CircInst (setting C.D) (Wb C.D) (Jh C.D))

theorem ic0 : (instCoefs C.D inst).getD 0 [] = ((bcols C.D).map inst.aB).flatMap (coefsOf C.D) := by
  simp only [instCoefs, List.getD_cons_zero, List.getD_cons_succ]
  exact (List.flatMap_map _ _ _).symm
theorem ic1 : (instCoefs C.D inst).getD 1 [] = ((bcols C.D).map inst.vB).flatMap (coefsOf C.D) := by
  simp only [instCoefs, List.getD_cons_zero, List.getD_cons_succ]
  exact (List.flatMap_map _ _ _).symm
theorem ic2 : (instCoefs C.D inst).getD 2 [] = [inst.ad].flatMap (coefsOf C.D) := by
  simp [instCoefs]
theorem ic3 : (instCoefs C.D inst).getD 3 [] = [inst.vd].flatMap (coefsOf C.D) := by
  simp [instCoefs]
theorem ic4 : (instCoefs C.D inst).getD 4 [] =
    ((jhs C.D).flatMap fun k => rowL (inst.aH k)).flatMap (coefsOf C.D) := by
  show (jhs C.D).flatMap (fun k => (cols (setting C.D).τ).flatMap fun c =>
    coefsOf C.D (inst.aH k c)) = _
  rw [List.flatMap_assoc]
  refine congrArg (fun g => List.flatMap g (jhs C.D)) (funext fun k => ?_)
  exact (List.flatMap_map _ _ _).symm
theorem ic5 : (instCoefs C.D inst).getD 5 [] =
    ((jhs C.D).flatMap fun k => rowL (inst.vH k)).flatMap (coefsOf C.D) := by
  show (jhs C.D).flatMap (fun k => (cols (setting C.D).τ).flatMap fun c =>
    coefsOf C.D (inst.vH k c)) = _
  rw [List.flatMap_assoc]
  refine congrArg (fun g => List.flatMap g (jhs C.D)) (funext fun k => ?_)
  exact (List.flatMap_map _ _ _).symm

theorem length_hl (f : Jh C.D → Col (setting C.D).τ → Rg C.D) :
    ((jhs C.D).flatMap fun k => rowL (f k)).length = J2 C.D * C2 C.D := by
  rw [length_flatMap_uniform _ (fun x => length_rowL' (D := C.D) (f x))]
  have hj : (jhs C.D).length = 2 * C.D.b := by
    simp only [jhs, List.length_flatMap, List.length_map, fins, List.length_finRange]
    simp; ring
  rw [hj]; simp only [nC2, J2, C2]

theorem getD_hl (f : Jh C.D → Col (setting C.D).τ → Rg C.D) (j : Jh C.D) (col : Col C.D.K) :
    ((jhs C.D).flatMap fun k => rowL (f k)).getD (jIdx j * C2 C.D + colIdx col) 0 = f j col := by
  rw [show C2 C.D = nC2 C.D from rfl]
  exact (getD_flatMap_jhs (fun x => length_rowL' (D := C.D) (f x)) 0 j (Arch.colIdx_lt col)).trans
    (getD_rowL _ col)

theorem length_bc (f : BCol (Wb C.D) (setting C.D).τ → Rg C.D) :
    ((bcols C.D).map f).length = BC C.D := by
  rw [List.length_map]
  simp only [bcols, length_bcolsOf, setting_τ, BC]

theorem gRow_eq (ρ : ℕ) : gRow C ρ = ((List.range (2 * C.D.K)).map fun q =>
    if q / C.D.K = ρ then gad C.D.N C.D.K (q % C.D.K) else 0).flatMap (coefsOf C.D) := by
  simp only [gRow, coefsL]

theorem getD_gRow (ρ : Fin 2) (col : Col C.D.K) :
    ((List.range (2 * C.D.K)).map fun q =>
      if q / C.D.K = ρ then gad C.D.N C.D.K (q % C.D.K) else (0 : Rg C.D)).getD (colIdx col) 0 =
      (setting C.D).G ρ col := by
  have hc := colIdx_lt' C.D col
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range, colIdx_div', colIdx_mod', G_eq]
  by_cases h : (col.1 : ℕ) = ρ
  · rw [if_pos h, if_pos (Fin.ext h).symm]
  · rw [if_neg h, if_neg (fun e => h (congrArg Fin.val e).symm)]

/-- The gadget row as ring elements. -/
def gL (C : Consts) (ρ : ℕ) : List (Rg C.D) :=
  (List.range (2 * C.D.K)).map fun q => if q / C.D.K = ρ then gad C.D.N C.D.K (q % C.D.K) else 0

theorem gRow_gL (ρ : ℕ) : gRow C ρ = (gL C ρ).flatMap (coefsOf C.D) := rfl

theorem length_gL (ρ : ℕ) : (gL C ρ).length = 2 * C.D.K := by simp [gL]

theorem getD_gL (ρ : Fin 2) (col : Col C.D.K) : (gL C ρ).getD (colIdx col) 0 = (setting C.D).G ρ col := by
  have hc := colIdx_lt' C.D col
  unfold gL
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range,
    colIdx_div', colIdx_mod', G_eq]
  by_cases h : (col.1 : ℕ) = ρ
  · rw [if_pos h, if_pos (Fin.ext h).symm]
  · rw [if_neg h, if_neg (fun e => h (congrArg Fin.val e).symm)]

theorem sigI_g0 {F : String → List ℕ} {b : SB} (hF : F b.name = gRow C 0) (col : Col C.D.K) :
    sigI F b (colIdx col) = (setting C.D).G 0 col := by
  have hc := colIdx_lt' C.D col
  rw [sigI_val (hF.trans (gRow_gL 0)) (by rw [length_gL]; exact hc)]
  exact getD_gL 0 col

theorem sigI_g1 {F : String → List ℕ} {b : SB} (hF : F b.name = gRow C 1) (col : Col C.D.K) :
    sigI F b (colIdx col) = (setting C.D).G 1 col := by
  have hc := colIdx_lt' C.D col
  rw [sigI_val (hF.trans (gRow_gL 1)) (by rw [length_gL]; exact hc)]
  exact getD_gL 1 col

end AdvancedCryptography.ExpLUT.Red.Oracle

end
