import PE.ExpLUT.ReductionCostSite
import PE.ExpLUT.ReductionOracleSizes
import PE.ExpLUT.ReductionNx
import PE.ExpLUT.Regime

/-!
# The two envelopes for the reduction's constants

`base C` bounds the dimensions of the own code. It has degree zero in the adversary's cost.
`limit C` also bounds all its buffers and the bits of a query and answer. It has degree one.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Cost

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Dim Turing.MultiTapeTM

def fixedNames : List String :=
  Body.ownSizeNames.filter fun x ↦ x != "L" && x != "Wq"

def base (C : Consts) : ℕ :=
  (fixedNames.map C.oenv).sum + C.oenv "W" + 1

def initial (C : Consts) : ℕ :=
  base C + C.L + C.W + C.inpLen + C.Lans + 16

def bufCharge (C : Consts) (b : Buffer) : ℕ :=
  (rp ++ b.name).length + b.length.eval C.κ C.oenv + b.width.eval C.κ C.oenv

def limit (C : Consts) : ℕ :=
  initial C + (ownRaw.buffers.map (bufCharge C)).sum + ownRaw.buffers.length

theorem global_good (C : Consts) {M : ℕ} (hm : initial C ≤ M) :
    Good global (base C) M C.oenv := by
  intro x
  by_cases hx : x ∈ Body.ownSizeNames
  · simp only [global, hx, ite_true]
    by_cases h : x = "L" ∨ x = "Wq"
    · simp [h]
      unfold initial at hm
      rcases h with rfl | rfl
      · rw [Oracle.oenv_L]; omega
      · rw [Oracle.oenv_Wq]; omega
    · have hf : x ∈ fixedNames := by
        simp only [fixedNames, List.mem_filter, hx, bne_iff_ne, Bool.and_eq_true, true_and]
        tauto
      have hv := List.le_sum_of_mem (List.mem_map_of_mem (f := C.oenv) hf)
      unfold base
      by_cases hb : x = "b"
      · subst x
        simp [Oracle.oenv_W]
        omega
      · simp [h, hb]
        omega
  · simp [global, hx]

theorem input_le (C : Consts) : C.inpLen ≤ 3 * (2 * C.κ + 1) := by
  refine length_encList_le encBits C.κ
    [List.replicate C.κ true, List.replicate C.κ true, []] ?_
  intro x hx
  change x.length ≤ C.κ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> simp

/-! ### The named sizes at a fixed width -/

section Fixed

open Oracle

variable (S : ℕ) (D : Point → Consts) (hS : ∀ p, (D p).S = S) (hk : ∀ p, (D p).κ = p.1)

private theorem c (n : ℕ) : Poly 0 (fun _ ↦ n) := .const n

private def Named (x : String) : Prop := Poly 0 (fun p ↦ (D p).oenv x)

include hS hk in
theorem dims_poly :
    Poly 0 (fun p ↦ (D p).D.N) ∧ Poly 0 (fun p ↦ (D p).D.K) ∧
    Poly 0 (fun p ↦ (D p).Nx) := by
  have hκ : Poly 0 (fun p ↦ p.1 + 1) := Est.x.add (.const 1)
  have hl : Poly 0 (fun p ↦ 2 ^ Nat.clog 2 (p.1 + 1)) :=
    (((c 2).mul hκ).add (.const 1)).le fun _ _ ↦ pow_clog_le _
  have hu : Poly 0 (fun p ↦ Dim.unit S p.1) := (c (addr S + 16)).mul hκ
  have hN : Poly 0 (fun p ↦ (dims S p.1).N) := by
    simp only [Regime.N_eq]
    have hll : Poly 0 (fun p ↦ 2 ^ Bounds.lc (Bounds.lc p.1)) := by
      refine hl.le fun p _ ↦ Nat.pow_le_pow_right (by decide) ?_
      exact Nat.clog_mono_right _ (Nat.add_le_add_right (Bounds.lc_le _) _)
    exact ((c (2 ^ (addr S + 1))).mul (hl.pow 2)).mul hll
  have hK : Poly 0 (fun p ↦ (dims S p.1).K) := by
    have he : Poly 0 (fun p ↦ Dim.logUnit S p.1) :=
      (c (addr S + 16)).add ((c 4).mul (hκ.le (fun _ _ ↦ clog_le_self _)))
    exact (c 8).mul (hu.mul he)
  have hres : Poly 0 (fun p ↦ (D p).nRes) := by
    change Poly 0 (fun p ↦ Regime.samples (D p).S (D p).κ)
    simp only [hS, hk, Regime.samples_eq]
    have hJ := hK.mul (c (addr S * 2))
    exact ((((((c 3).mul (hK.mul hN)).add ((c 408).mul hu)).add hK).add
      (c 1)).add hJ).add hJ |>.mul hN
  have hN' : Poly 0 (fun p ↦ (D p).D.N) := by simp only [Consts.D, hS, hk]; exact hN
  have hK' : Poly 0 (fun p ↦ (D p).D.K) := by simp only [Consts.D, hS, hk]; exact hK
  have hB : Poly 0 (fun p ↦ (D p).nB) := by
    refine hK'.le fun p _ ↦ Nat.size_le.mpr ?_
    change 2 ^ (D p).D.K - 1 < 2 ^ (D p).D.K
    exact Nat.sub_lt (by positivity) (by decide)
  have hbits := ((c 2).mul hB).add (c 1)
  have hrow := ((c 2).mul (((c 1).mul hN').mul hbits)).add (c 1)
  exact ⟨hN', hK', (((c 2).mul (hres.mul hrow)).add (c 1)).add (hres.mul hbits)⟩

set_option maxRecDepth 10000 in
private theorem fixedNames_eq : fixedNames =
    ["S", "Nx", "kk", "b", "W", "u", "e", "N", "K", "mb", "fl", "shB", "bxB", "C2", "M4", "G4",
     "AD", "CD", "J2", "BC", "oH", "oa", "oA0", "oAin", "oAaut", "od", "P", "ch", "cca", "ccb",
     "cci", "cc0", "ccm", "Cc", "kE", "kL", "KC", "RB", "Lmpk", "Lct", "Lsk", "Lans", "oR0",
     "oIn", "oAu", "nP", "nL", "nLp", "nR", "nV"] := by decide +kernel

set_option maxHeartbeats 1500000 in
include hS hk in
private theorem named_poly : ∀ x ∈ fixedNames, Named D x := by
  obtain ⟨hN0, hK0, hNx0⟩ := dims_poly S D hS hk
  have hS0 : Named D "S" := by simp only [Named, oenv_S, hS]; exact c S
  have hNx : Named D "Nx" := by simp only [Named, oenv_Nx]; exact hNx0
  have hκp : Poly 0 (fun p ↦ (D p).κ) := by simp only [hk]; exact Est.x
  have hkk : Named D "kk" := by simp only [Named, oenv_kk]; exact hκp
  have hb : Named D "b" := by simp only [Named, oenv_b, oenv_S, hS]; exact c _
  have hW : Named D "W" := by simp only [Named, oenv_W, oenv_b, oenv_S, hS]; exact c _
  have hu : Named D "u" := by
    simp only [Named, oenv_u]
    exact (hb.add (c 16)).mul (hκp.add (c 1))
  have he : Named D "e" := by
    simp only [Named, oenv_e]
    have hl : Poly 0 (fun p ↦ Nat.clog 2 ((D p).κ + 1)) :=
      (hκp.add (c 1)).le (fun _ _ ↦ clog_le_self _)
    exact ((hb.add (c 1)).add ((c 2).mul hl)).add
      ((hl.add (c 1)).le (fun _ _ ↦ clog_le_self _))
  have hN : Named D "N" := by simp only [Named, oenv_N_eq]; exact hN0
  have hK : Named D "K" := by simp only [Named, oenv_K_eq]; exact hK0
  have hmb : Named D "mb" := by
    simp only [Named, oenv_mb]
    exact ((c 3).mul (hN.mul hK)).add ((c 408).mul hu)
  have hfl : Named D "fl" := by
    simp only [Named, oenv_fl]
    exact (c 16).mul hu
  have hlog : Poly 0 (fun p ↦ (D p).oenv "b" + 16 + 4 * Nat.clog 2 ((D p).κ + 1)) :=
    (hb.add (c 16)).add ((c 4).mul ((hκp.add (c 1)).le (fun _ _ ↦ clog_le_self _)))
  have hshB : Named D "shB" := by
    simp only [Named, oenv_shB]
    exact (c 3).mul (hu.mul hlog)
  have hbxB : Named D "bxB" := by
    simp only [Named, oenv_bxB]
    exact (c 4).mul (hu.mul hlog)
  have hC2 : Named D "C2" := by
    simp only [Named, oenv_C2]
    exact (c 2).mul hK
  have hM4 : Named D "M4" := by
    simp only [Named, oenv_M4]
    exact (c 4).mul hK
  have hG4 : Named D "G4" := by
    simp only [Named, oenv_G4]
    exact ((c 4).mul hK).mul hK
  have hAD : Named D "AD" := by
    simp only [Named, oenv_AD]
    exact (((c 16).mul hK).mul hK).mul hK
  have hCD : Named D "CD" := by
    simp only [Named, oenv_CD]
    exact (((c 8).mul hK).mul hK).mul hK
  have hJ2 : Named D "J2" := by
    simp only [Named, oenv_J2]
    exact (c 2).mul hb
  have hBC : Named D "BC" := by
    simp only [Named, oenv_BC]
    exact hmb.add hK
  have hoH : Named D "oH" := by
    simp only [Named, oenv_oH]
    exact (c 2).mul hBC
  have hoa : Named D "oa" := by
    simp only [Named, oenv_oa]
    exact hoH.add (hJ2.mul hM4)
  have hoA0 : Named D "oA0" := by
    simp only [Named, oenv_oA0]
    exact hoa.add (hκp.mul hC2)
  have hoAin : Named D "oAin" := by
    simp only [Named, oenv_oAin]
    exact hoA0.add hM4
  have hoAaut : Named D "oAaut" := by
    simp only [Named, oenv_oAaut]
    exact hoAin.add (hκp.mul hAD)
  have hod : Named D "od" := by
    simp only [Named, oenv_od]
    exact hoAaut.add (hb.mul hAD)
  have hP : Named D "P" := by
    simp only [Named, oenv_P]
    exact hod.add (c 2)
  have hch : Named D "ch" := by
    simp only [Named, oenv_ch]
    exact hBC
  have hcca : Named D "cca" := by
    simp only [Named, oenv_cca]
    exact hch.add (hJ2.mul hC2)
  have hccb : Named D "ccb" := by
    simp only [Named, oenv_ccb]
    exact hcca.add (hb.mul hCD)
  have hcci : Named D "cci" := by
    simp only [Named, oenv_cci]
    exact hccb.add (hκp.mul hC2)
  have hcc0 : Named D "cc0" := by
    simp only [Named, oenv_cc0]
    exact hcci.add (hκp.mul hCD)
  have hccm : Named D "ccm" := by
    simp only [Named, oenv_ccm]
    exact hcc0.add hC2
  have hCc : Named D "Cc" := by
    simp only [Named, oenv_Cc]
    exact hccm.add (c 1)
  have hkE : Named D "kE" := by
    simp only [Named, oenv_kE]
    exact hW.mul hBC
  have hkL : Named D "kL" := by
    simp only [Named, oenv_kL]
    exact hkE.add ((hW.mul hJ2).mul hC2)
  have hKC : Named D "KC" := by
    simp only [Named, oenv_KC]
    exact hkL.add hC2
  have hRB : Named D "RB" := by
    simp only [Named, oenv_RB]
    exact hN.mul hK
  have hLmpk : Named D "Lmpk" := by
    simp only [Named, oenv_Lmpk]
    exact hP.mul hRB
  have hLct : Named D "Lct" := by
    simp only [Named, oenv_Lct]
    exact hCc.mul hRB
  have hLsk : Named D "Lsk" := by
    simp only [Named, oenv_Lsk]
    exact hLmpk.add (hKC.mul hRB)
  have hLans : Named D "Lans" := by
    simp only [Named, oenv_Lans]
    exact hLsk.add hLct
  have hoR0 : Named D "oR0" := by
    simp only [Named, oenv_oR0]
    exact hκp.mul hC2
  have hoIn : Named D "oIn" := by
    simp only [Named, oenv_oIn]
    exact hoR0.add hC2
  have hoAu : Named D "oAu" := by
    simp only [Named, oenv_oAu]
    exact hoIn.add (hκp.mul hCD)
  have hnP : Named D "nP" := by
    simp only [Named, oenv_nP]
    exact hoAu.add (hb.mul hCD)
  have hnL : Named D "nL" := by
    simp only [Named, oenv_nL]
    exact (hW.mul hmb).add ((hW.mul hJ2).mul hC2)
  have hnLp : Named D "nLp" := by
    simp only [Named, oenv_nLp]
    exact hnL.add hC2
  have hnR : Named D "nR" := by
    simp only [Named, oenv_nR]
    exact hnL.mul hC2
  have hnV : Named D "nV" := by
    simp only [Named, oenv_nV]
    exact hnLp.mul hC2
  rw [fixedNames_eq]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨hS0, hNx, hkk, hb, hW, hu, he, hN, hK, hmb, hfl, hshB, hbxB, hC2, hM4, hG4, hAD, hCD,
    hJ2, hBC, hoH, hoa, hoA0, hoAin, hoAaut, hod, hP, hch, hcca, hccb, hcci, hcc0, hccm, hCc,
    hkE, hkL, hKC, hRB, hLmpk, hLct, hLsk, hLans, hoR0, hoIn, hoAu, hnP, hnL, hnLp, hnR, hnV⟩

include hS hk in
theorem base_poly : Poly 0 (fun p ↦ base (D p)) ∧ Poly 0 (fun p ↦ (D p).Lans) := by
  have he := named_poly S D hS hk
  have hs := Est.sum (a := plane) (k := 0) fixedNames (fun x p ↦ (D p).oenv x) he
  have hW : Poly 0 (fun p ↦ (D p).oenv "W") := he "W" (by rw [fixedNames_eq]; decide)
  exact ⟨(hs.add hW).add (c 1), he "Lans" (by rw [fixedNames_eq]; decide)⟩

end Fixed

/-! ### Actual constants and buffer bounds -/

def preConsts (S : ℕ) (p : Point) : Consts := ⟨S, p.1, p.2 + 1, 0⟩

def atCost (S : ℕ) (p : Point) : Consts :=
  let C := preConsts S p
  { C with W := C.L + C.Lans + C.Nx + C.inpLen + 8 * p.1 + 8 }

theorem input_poly (D : Point → Consts) (hk : ∀ p, (D p).κ = p.1) :
    Poly 0 (fun p ↦ (D p).inpLen) := by
  refine ((c 3).mul (((c 2).mul Est.x).add (c 1))).le fun p _ ↦ ?_
  have := input_le (D p)
  rw [hk] at this
  exact this

theorem width_poly (S : ℕ) : Poly 1 (fun p ↦ (atCost S p).W) := by
  have hL : Poly 1 (fun p ↦ (preConsts S p).L) := Est.y.add (.const 1)
  have ha := (base_poly S (preConsts S) (fun _ ↦ rfl) (fun _ ↦ rfl)).2
  have hn := (dims_poly S (preConsts S) (fun _ ↦ rfl) (fun _ ↦ rfl)).2.2
  have hi := input_poly (preConsts S) (fun _ ↦ rfl)
  exact ((((hL.add (ha.mono (by decide))).add (hn.mono (by decide))).add
    (hi.mono (by decide))).add (((c 8).mul Est.x).mono (by decide))).add (.const 8)

theorem initial_poly (S : ℕ) : Poly 1 (fun p ↦ initial (atCost S p)) := by
  obtain ⟨hx, ha⟩ := base_poly S (atCost S) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hi := input_poly (atCost S) (fun _ ↦ rfl)
  have hL : Poly 1 (fun p ↦ (atCost S p).L) := Est.y.add (.const 1)
  exact (((((hx.mono (by decide)).add hL).add (width_poly S)).add
    (hi.mono (by decide))).add (ha.mono (by decide))).add (.const 16)

def sizes (S : ℕ) : Axes Point :=
  ⟨fun p ↦ base (atCost S p), fun p ↦ initial (atCost S p), fun _ ↦ True⟩

theorem buffer_eval (S : ℕ) (e : Size) (he : atMost global 1 e = true) :
    Poly 1 fun p ↦ e.eval (atCost S p).κ (atCost S p).oenv := by
  unfold atMost at he
  split at he
  · contradiction
  · rename_i j hj
    have hb : Est (sizes S) 1 (fun p ↦ e.eval 0 (atCost S p).oenv) :=
      Est.of_Bd ((dg_sound global 0 e j hj).mono (of_decide_eq_true he))
        (fun p ↦ (atCost S p).oenv) (fun p _ ↦ Nat.le_add_left 1 _)
        (fun p _ ↦ global_good _ le_rfl)
    obtain ⟨F, hF, hu⟩ := hb.witness
    have hx := (base_poly S (atCost S) (fun _ ↦ rfl) (fun _ ↦ rfl)).1
    refine (hF.compose hx (initial_poly S)).le fun p _ ↦ ?_
    exact (dg_congr global _ 0 _ _ (fun _ _ ↦ rfl) e j hj).le.trans (hu p trivial)

theorem limits_poly (S : ℕ) :
    Poly 0 (fun p ↦ base (atCost S p)) ∧ Poly 1 (fun p ↦ limit (atCost S p)) := by
  have hx := (base_poly S (atCost S) (fun _ ↦ rfl) (fun _ ↦ rfl)).1
  have hbuf : Poly 1 fun p ↦ (ownRaw.buffers.map (bufCharge (atCost S p))).sum := by
    refine Est.sum ownRaw.buffers (fun b p ↦ bufCharge (atCost S p) b) fun b hb ↦ ?_
    have ht := Bool.and_eq_true_iff.mp (List.all_eq_true.mp buffers_checked b hb)
    exact ((Est.const (rp ++ b.name).length).add (buffer_eval S _ ht.1)).add
      (buffer_eval S _ ht.2)
  exact ⟨hx, ((initial_poly S).add hbuf).add (.const _)⟩

end AdvancedCryptography.ExpLUT.Red.Cost
