import PE.ExpLUT.RunDecRoundsNodes
import PE.ExpLUT.RunDecShort

noncomputable section

/-!
# The rounds of an evaluation step

`roundsSpec : RoundsSpec S κ`. One iteration `(t, j)` of `roundsLoop` (`rounds_body`) writes
block `2^t + j` of `Ar` and `cr` as `Aut_{g_t}` of block `j` (`rounds_body_spec`), keeping the
other blocks; the loop over `j < 2^t` turns the blocks of round `t` into those of round `t + 1`,
and the loop over `t < b` gives `roundsPK`, `roundsCT` after `b` rounds (`rounds_loop_spec`).
The proofs are generic in the environment (`rounds_Env`, `rounds_EnvI`) and instantiated at the
circuit's sizes at the end.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Matrix Dim
open AdvancedCryptography.PE.BranchingProgram

/-- The body of the loop over `j` in `roundsLoop`. -/
def rounds_body : Node :=
    .seq [
      .seq [
        .call ⟨Aut, Aut.tm⟩ ["M4", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "Ar", idx := { base := (.mul (.mul "j" "M4") "N"), terms := [] } }] [{ buf := "Ak", idx := { base := 0, terms := [] } }],
        .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Ak", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
        shortRows "M4" ⟨"mpk", ⟨(.mul (.add "oAaut" (.mul "t" "AD")) "N"), [("row", (.mul "G4" "N")), ("col", "N")]⟩⟩ "Mid",
        .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Mid", idx := { base := 0, terms := [] } }] [{ buf := "VM", idx := { base := 0, terms := [] } }],
        pkRows "mpk" "VM" "Ar" (.mul (.add "oH" (.mul (.mul 2 "t") "M4")) "N") (.mul (.mul (.add (.pow2 "t") "j") "M4") "N")],
      .seq [
        ctRows "VM" ⟨"ct", ⟨(.mul (.add "ch" (.mul (.mul 2 "t") "C2")) "N"), [("col", "N")]⟩⟩ "x1",
        .call ⟨Aut, Aut.tm⟩ ["M4", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "mpk", idx := { base := (.mul (.add "oH" (.mul (.add (.mul 2 "t") 1) "M4")) "N"), terms := [] } }] [{ buf := "Gc", idx := { base := 0, terms := [] } }],
        .call ⟨Aut, Aut.tm⟩ ["C2", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "ct", idx := { base := (.mul (.add "ch" (.mul (.add (.mul 2 "t") 1) "C2")) "N"), terms := [] } }] [{ buf := "g2", idx := { base := 0, terms := [] } }],
        .call ⟨RSub, RSub.tm⟩ ["C2", "N", "K"] [{ buf := "Gc", idx := { base := (.mul "C2" "N"), terms := [] } }, { buf := "g2", idx := { base := 0, terms := [] } }] [{ buf := "Gc", idx := { base := (.mul "C2" "N"), terms := [] } }],
        .call ⟨Aut, Aut.tm⟩ ["C2", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "cr", idx := { base := (.mul (.mul "j" "C2") "N"), terms := [] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
        shortRows "C2" ⟨"ct", ⟨(.mul (.add "cca" (.mul "t" "CD")) "N"), [("row", (.mul "G4" "N")), ("col", "N")]⟩⟩ "x2",
        .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Gc", idx := { base := 0, terms := [] } }] [{ buf := "VC", idx := { base := 0, terms := [] } }],
        ctRows "VC" ⟨"ck", ⟨0, [("col", "N")]⟩⟩ "x3",
        .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "x2", idx := { base := 0, terms := [] } }, { buf := "x3", idx := { base := 0, terms := [] } }] [{ buf := "x2", idx := { base := 0, terms := [] } }],
        .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "x1", idx := { base := 0, terms := [] } }, { buf := "x2", idx := { base := 0, terms := [] } }] [{ buf := "cr", idx := { base := (.mul (.mul (.add (.pow2 "t") "j") "C2") "N"), terms := [] } }]]]

theorem rounds_loop_eq : roundsLoop = .loop "t" "b" (.loop "j" (.pow2 "t") rounds_body) := rfl

/-- The sizes read by `rounds_body` at iteration `(t, j)`. -/
structure rounds_Env (D : Dims) (κ t j : ℕ) (env : String → ℕ) : Prop where
  N : env "N" = D.N
  K : env "K" = D.K
  C2 : env "C2" = nC2 D
  M4 : env "M4" = nM4 D
  G4 : env "G4" = nC2 D * nC2 D
  W : env "W" = 2 ^ D.b
  t : env "t" = t
  j : env "j" = j
  oAaut : env "oAaut" = oAaut D κ
  AD : env "AD" = nAD D
  oH : env "oH" = oH D
  ch : env "ch" = ch D
  cca : env "cca" = cca D
  CD : env "CD" = nCD D

/-- Evaluate the parameters and indices of a node of `rounds_body`. -/
macro "rounds_ev " h:term : tactic => `(tactic| (simp only [List.map_cons, List.map_nil, Size.eval,
  size_eval_lit, Index.eval, List.sum_nil, add_zero, zero_mul, ($h).N, ($h).K, ($h).C2, ($h).M4, ($h).G4,
  ($h).W, ($h).t, ($h).j, ($h).oAaut, ($h).AD, ($h).oH, ($h).ch, ($h).cca, ($h).CD]))

/-! ### The algebra of one iteration -/

section Alg

variable {D : Dims}

theorem rounds_mulCT_eq (A C : Matrix (Fin 2) (Col D.K) (Rg D)) (cd : Dig D.K → Col D.K → Rg D)
    (c : Col D.K → Rg D) :
    mulCT (setting D) A C cd c =
      (fun j => ∑ ri : Col D.K, (cd (ri.1, j, ri.2) ᵥ* (setting D).ginv A) ri) +
        (c ᵥ* (setting D).ginv C : Col D.K → Rg D) := by
  funext j
  simp only [mulCT, Pi.add_apply, Finset.sum_add_distrib]
  congr 1
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun ri _ => ?_
  rw [mul_comm]
  exact congrArg (c ri * ·) (ginv_eq_binaryDigit D C ri.1 ri.2 j).symm

theorem rounds_autCT_eq (k : ℕ) (Hk' : Matrix (Fin 2) (Col D.K) (Rg D))
    (Aaut : Dig D.K → Matrix (Fin 2) (Col D.K) (Rg D)) (A : Matrix (Fin 2) (Col D.K) (Rg D))
    (hk hk' : Col D.K → Rg D) (cd : Dig D.K → Col D.K → Rg D) (c : Col D.K → Rg D) :
    autCT (setting D) k Hk' Aaut A hk hk' cd c =
      (hk ᵥ* (setting D).ginv (mulPK (setting D) (autMat (setting D) k A) Aaut) : Col D.K → Rg D) +
        ((fun j => ∑ ri : Col D.K, (cd (ri.1, j, ri.2) ᵥ* (setting D).ginv (autMat (setting D) k A)) ri) +
          (autRow (setting D) k c ᵥ* (setting D).ginv (gcAut (setting D) k Hk' hk') : Col D.K → Rg D)) := by
  unfold autCT autMid
  congr 1
  exact rounds_mulCT_eq _ _ _ _

end Alg

/-! ### One iteration -/

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))
variable {D : Dims}

theorem rounds_writes_body : writes rounds_body =
    ["Ak", "VA", "Ak", "Ak", "Ak", "Mid", "VM", "Ar", "Ak", "Ar", "x1", "Ak", "x1", "Gc", "g2", "Gc", "ck", "Ak", "Ak", "Ak", "x2", "VC", "x3", "Ak", "x3", "x2", "cr"] := rfl

include hc in
/-- **One iteration `(t, j)`**: block `2^t + j` of `Ar` and `cr` is `Aut_{g_t}` of block `j`. -/
theorem rounds_body_spec {env : String → ℕ} {t j : ℕ} (he : rounds_Env D κ t j env) {s : Store}
    (hsafe : Safe impl κ rounds_body env) (hs : Fits impl κ env s)
    {A Hf Hi : Matrix (Fin 2) (Col D.K) (Rg D)} {Aa : Dig D.K → Matrix (Fin 2) (Col D.K) (Rg D)}
    {cv hf hi : Col D.K → Rg D} {ca : Dig D.K → Col D.K → Rg D}
    (hA : MatAt D s "Ar" (j * nM4 D) A) (hcv : ColAt D s "cr" (j * nC2 D) cv)
    (hAa : rounds_AdAt D s "mpk" (oAaut D κ + t * nAD D) Aa)
    (hHf : MatAt D s "mpk" (oH D + 2 * t * nM4 D) Hf)
    (hHi : MatAt D s "mpk" (oH D + (2 * t + 1) * nM4 D) Hi)
    (hhf : ColAt D s "ct" (ch D + 2 * t * nC2 D) hf)
    (hhi : ColAt D s "ct" (ch D + (2 * t + 1) * nC2 D) hi)
    (hca : rounds_CdAt D s "ct" (cca D + t * nCD D) ca) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ b, b ∉ writes rounds_body → s'.lookup b = s.lookup b) ∧
      MatAt D s' "Ar" ((2 ^ t + j) * nM4 D) (autPK (setting D) ((setting D).kf t) Hf Aa A) ∧
      ColAt D s' "cr" ((2 ^ t + j) * nC2 D)
        (autCT (setting D) ((setting D).kf t) Hi Aa A hf hi ca cv) ∧
      (∀ p, (p + 1 ≤ (2 ^ t + j) * nM4 D ∨ (2 ^ t + j) * nM4 D + nM4 D ≤ p) →
        rv D.N D.K s' "Ar" p = rv D.N D.K s "Ar" p) ∧
      (∀ p, (p + 1 ≤ (2 ^ t + j) * nC2 D ∨ (2 ^ t + j) * nC2 D + nC2 D ≤ p) →
        rv D.N D.K s' "cr" p = rv D.N D.K s "cr" p))
      (Node.run impl κ H rounds_body env s) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, -⟩, ⟨h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, -⟩, -⟩ := hsafe
  simp only [rounds_body, Node.run_seq, Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq,
    bind_pure, bind_assoc]
  refine good_bind NF (rounds_autMat impl κ H NF hc (t := t) h1 hs (by rounds_ev he) (by rounds_ev he)
    (by rounds_ev he) hA) fun s1 ⟨hs1, k1, hAk⟩ => ?_
  refine good_bind NF (rounds_ginv impl κ H NF hc h2 hs1 (by rounds_ev he) (by rounds_ev he)
    (by rounds_ev he) hAk) fun s2 ⟨hs2, k2, hVA⟩ => ?_
  refine good_bind NF (rounds_mulPKs impl κ H NF hc h3 hs2 he.N he.K he.M4 he.G4
    (by constructor <;> decide)
    (by intro r c ci cj; simp [ShortRow.wordAt, Index.eval, Size.eval, bindVar, he.oAaut, he.cca,
      he.t, he.AD, he.CD, he.G4, he.N]; ring)
    (rounds_adAt_congr ((k2 "mpk" (by decide)).trans (k1 "mpk" (by decide))) hAa) hVA) fun s3 ⟨hs3, k3, hMid⟩ => ?_
  refine good_bind NF (rounds_ginv impl κ H NF hc h4 hs3 (by rounds_ev he) (by rounds_ev he)
    (by rounds_ev he) hMid) fun s4 ⟨hs4, k4, hVM⟩ => ?_
  refine good_bind NF (rounds_pkRows impl κ H NF hc (oz := (2 ^ t + j) * nM4 D)
    (ox := oH D + 2 * t * nM4 D) h5 hs4 he.N he.K he.C2 (by constructor <;> decide)
    (by constructor <;> intros <;> simp [Size.eval, bindVar, he.oH, he.t, he.j, he.M4, he.N])
    (rounds_matAt_congr ((k4 "mpk" (by decide)).trans ((k3 "mpk" (by decide)).trans ((k2 "mpk" (by decide)).trans (k1 "mpk" (by decide))))) hHf) hVM) fun s5 ⟨hs5, k5, hAr, hArF⟩ => ?_
  refine good_bind NF (rounds_vecG_rows impl κ H NF hc h6 hs5 he.N he.K he.C2
    (oy := ch D + 2 * t * nC2 D) (by decide) (by decide) (by decide)
    (by intro r c; simp [Index.eval, Size.eval, bindVar, he.ch, he.t, he.C2, he.N]; ring)
    (rounds_ginvAt_congr (k5 "VM" (by decide)) hVM) (rounds_colAt_congr ((k5 "ct" (by decide)).trans ((k4 "ct" (by decide)).trans ((k3 "ct" (by decide)).trans ((k2 "ct" (by decide)).trans (k1 "ct" (by decide)))))) hhf))
    fun s6 ⟨hs6, k6, hx1⟩ => ?_
  refine good_bind NF (rounds_autMat impl κ H NF hc (t := t) h7 hs6 (by rounds_ev he) (by rounds_ev he)
    (by rounds_ev he) (rounds_matAt_congr ((k6 "mpk" (by decide)).trans ((k5 "mpk" (by decide)).trans ((k4 "mpk" (by decide)).trans ((k3 "mpk" (by decide)).trans ((k2 "mpk" (by decide)).trans (k1 "mpk" (by decide))))))) hHi)) fun s7 ⟨hs7, k7, hGc⟩ => ?_
  refine good_bind NF (rounds_autRow impl κ H NF hc (t := t) h8 hs7 (by rounds_ev he) (by rounds_ev he)
    (by rounds_ev he) (rounds_colAt_congr ((k7 "ct" (by decide)).trans ((k6 "ct" (by decide)).trans ((k5 "ct" (by decide)).trans ((k4 "ct" (by decide)).trans ((k3 "ct" (by decide)).trans ((k2 "ct" (by decide)).trans (k1 "ct" (by decide)))))))) hhi)) fun s8 ⟨hs8, k8, hg2⟩ => ?_
  refine good_bind NF (rounds_gcAut impl κ H NF hc h9 hs8 (by rounds_ev he) rfl (by rounds_ev he)
    (by rounds_ev he) (by rounds_ev he) (rounds_matAt_congr (k8 "Gc" (by decide)) hGc) hg2) fun s9 ⟨hs9, k9, hGc'⟩ => ?_
  refine good_bind NF (rounds_autRow impl κ H NF hc (t := t) h10 hs9 (by rounds_ev he) (by rounds_ev he)
    (by rounds_ev he) (rounds_colAt_congr ((k9 "cr" (by decide)).trans ((k8 "cr" (by decide)).trans ((k7 "cr" (by decide)).trans ((k6 "cr" (by decide)).trans ((k5 "cr" (by decide)).trans ((k4 "cr" (by decide)).trans ((k3 "cr" (by decide)).trans ((k2 "cr" (by decide)).trans (k1 "cr" (by decide)))))))))) hcv)) fun s10 ⟨hs10, k10, hck⟩ => ?_
  refine good_bind NF (rounds_mulCds impl κ H NF hc h11 hs10 he.N he.K he.C2 he.G4
    (by constructor <;> decide)
    (by intro r c ci cj; simp [ShortRow.wordAt, Index.eval, Size.eval, bindVar, he.oAaut, he.cca,
      he.t, he.AD, he.CD, he.G4, he.N]; ring)
    (rounds_cdAt_congr ((k10 "ct" (by decide)).trans ((k9 "ct" (by decide)).trans ((k8 "ct" (by decide)).trans ((k7 "ct" (by decide)).trans ((k6 "ct" (by decide)).trans ((k5 "ct" (by decide)).trans ((k4 "ct" (by decide)).trans ((k3 "ct" (by decide)).trans ((k2 "ct" (by decide)).trans (k1 "ct" (by decide))))))))))) hca) (rounds_ginvAt_congr ((k10 "VA" (by decide)).trans ((k9 "VA" (by decide)).trans ((k8 "VA" (by decide)).trans ((k7 "VA" (by decide)).trans ((k6 "VA" (by decide)).trans ((k5 "VA" (by decide)).trans ((k4 "VA" (by decide)).trans (k3 "VA" (by decide))))))))) hVA))
    fun s11 ⟨hs11, k11, hx2⟩ => ?_
  refine good_bind NF (rounds_ginv impl κ H NF hc h12 hs11 (by rounds_ev he) (by rounds_ev he)
    (by rounds_ev he) (rounds_matAt_congr ((k11 "Gc" (by decide)).trans (k10 "Gc" (by decide))) hGc')) fun s12 ⟨hs12, k12, hVC⟩ => ?_
  refine good_bind NF (rounds_vecG_rows impl κ H NF hc h13 hs12 he.N he.K he.C2
    (oy := 0) (by decide) (by decide) (by decide)
    (by intro r c; simp [Index.eval, Size.eval, bindVar, he.N, Nat.mul_comm])
    hVC (rounds_colAt_congr ((k12 "ck" (by decide)).trans (k11 "ck" (by decide))) hck))
    fun s13 ⟨hs13, k13, hx3⟩ => ?_
  refine good_bind NF (rounds_radd impl κ H NF hc (oz := 0) h14 hs13 (by rounds_ev he) (by rounds_ev he)
    (by rounds_ev he) (by rounds_ev he) (rounds_colAt_congr ((k13 "x2" (by decide)).trans (k12 "x2" (by decide))) hx2) hx3)
    fun s14 ⟨hs14, k14, hx2', _⟩ => ?_
  refine good_mono NF ?_ (rounds_radd impl κ H NF hc (oz := (2 ^ t + j) * nC2 D) h15 hs14 (by rounds_ev he)
    (by rounds_ev he) (by rounds_ev he) (by rounds_ev he) (rounds_colAt_congr ((k14 "x1" (by decide)).trans ((k13 "x1" (by decide)).trans ((k12 "x1" (by decide)).trans ((k11 "x1" (by decide)).trans ((k10 "x1" (by decide)).trans ((k9 "x1" (by decide)).trans ((k8 "x1" (by decide)).trans (k7 "x1" (by decide))))))))) hx1) hx2')
  rintro s15 ⟨hs15, k15, hcr, hcrF⟩
  refine ⟨hs15, fun b hb => ?_, ?_, ?_, fun p hp => ?_, fun p hp => ?_⟩
  · change b ∉ ["Ak", "VA", "Ak", "Ak", "Ak", "Mid", "VM", "Ar", "Ak", "Ar", "x1", "Ak", "x1", "Gc", "g2", "Gc", "ck", "Ak", "Ak", "Ak", "x2", "VC", "x3", "Ak", "x3", "x2", "cr"] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
    obtain ⟨n1, n2, _, _, _, n3, n4, n5, _, _, n6, _, _, n7, n8, n9, n10, _, _, _, n11, n12, n13, _, _, n14, n15⟩ := hb
    exact ((k15 b n15).trans ((k14 b n14).trans ((k13 b (by simp [n13, n1])).trans ((k12 b n12).trans ((k11 b (by simp [n11, n1])).trans ((k10 b n10).trans ((k9 b n9).trans ((k8 b n8).trans ((k7 b n7).trans ((k6 b (by simp [n6, n1])).trans ((k5 b (by simp [n5, n1])).trans ((k4 b n4).trans ((k3 b (by simp [n3, n1])).trans ((k2 b n2).trans (k1 b n1)))))))))))))))
  · exact rounds_matAt_congr ((k15 "Ar" (by decide)).trans ((k14 "Ar" (by decide)).trans ((k13 "Ar" (by decide)).trans ((k12 "Ar" (by decide)).trans ((k11 "Ar" (by decide)).trans ((k10 "Ar" (by decide)).trans ((k9 "Ar" (by decide)).trans ((k8 "Ar" (by decide)).trans ((k7 "Ar" (by decide)).trans (k6 "Ar" (by decide))))))))))) hAr
  · rw [rounds_autCT_eq]
    exact hcr
  · exact (rv_congr ((k15 "Ar" (by decide)).trans ((k14 "Ar" (by decide)).trans ((k13 "Ar" (by decide)).trans ((k12 "Ar" (by decide)).trans ((k11 "Ar" (by decide)).trans ((k10 "Ar" (by decide)).trans ((k9 "Ar" (by decide)).trans ((k8 "Ar" (by decide)).trans ((k7 "Ar" (by decide)).trans (k6 "Ar" (by decide))))))))))) p).trans ((hArF p hp).trans (rv_congr ((k4 "Ar" (by decide)).trans ((k3 "Ar" (by decide)).trans ((k2 "Ar" (by decide)).trans (k1 "Ar" (by decide))))) p))
  · exact (hcrF p hp).trans (rv_congr ((k14 "cr" (by decide)).trans ((k13 "cr" (by decide)).trans ((k12 "cr" (by decide)).trans ((k11 "cr" (by decide)).trans ((k10 "cr" (by decide)).trans ((k9 "cr" (by decide)).trans ((k8 "cr" (by decide)).trans ((k7 "cr" (by decide)).trans ((k6 "cr" (by decide)).trans ((k5 "cr" (by decide)).trans ((k4 "cr" (by decide)).trans ((k3 "cr" (by decide)).trans ((k2 "cr" (by decide)).trans (k1 "cr" (by decide))))))))))))))) p)

end Run

/-! ### The rounds as functions of the round -/

section RoundsAlg

variable {R : Type*} [CommRing R] {S : Setting R} (P : AutPub S) (A : Matrix (Fin 2) (Col S.τ) R)
  (h : AutData S) (c : Col S.τ → R)

theorem rounds_PK_lt {t j : ℕ} (hj : j < 2 ^ t) : roundsPK P A (t + 1) j = roundsPK P A t j := by
  rw [roundsPK, if_pos hj]

theorem rounds_PK_hi (t j : ℕ) :
    roundsPK P A (t + 1) (2 ^ t + j) = autPK S (S.kf t) (P.Hf t) (P.Aaut t) (roundsPK P A t j) := by
  rw [roundsPK, if_neg (by omega), Nat.add_sub_cancel_left]

theorem rounds_CT_lt {t j : ℕ} (hj : j < 2 ^ t) : roundsCT P A h c (t + 1) j = roundsCT P A h c t j := by
  rw [roundsCT, if_pos hj]

theorem rounds_CT_hi (t j : ℕ) :
    roundsCT P A h c (t + 1) (2 ^ t + j) = autCT S (S.kf t) (P.Hi t) (P.Aaut t) (roundsPK P A t j)
      (h.hf t) (h.hi t) (h.caut t) (roundsCT P A h c t j) := by
  rw [roundsCT, if_neg (by omega), Nat.add_sub_cancel_left]

end RoundsAlg

/-! ### Blocks -/

section Blocks

variable {D : Dims}

theorem rounds_matAt_frame {s s' : Store} {b : String} {J j' : ℕ} {M : Matrix (Fin 2) (Col D.K) (Rg D)}
    (hF : ∀ p, (p + 1 ≤ J * nM4 D ∨ J * nM4 D + nM4 D ≤ p) → rv D.N D.K s' b p = rv D.N D.K s b p)
    (hne : j' ≠ J) (hM : MatAt D s b (j' * nM4 D) M) : MatAt D s' b (j' * nM4 D) M := by
  intro a c
  refine (hF _ ?_).trans (hM a c)
  have hl := rounds_entry_lt a c
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := Nat.mul_le_mul_right (nM4 D) (show j' + 1 ≤ J by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    left; omega
  · have := Nat.mul_le_mul_right (nM4 D) (show J + 1 ≤ j' by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    right; omega

theorem rounds_colAt_frame {s s' : Store} {b : String} {J j' : ℕ} {v : Col D.K → Rg D}
    (hF : ∀ p, (p + 1 ≤ J * nC2 D ∨ J * nC2 D + nC2 D ≤ p) → rv D.N D.K s' b p = rv D.N D.K s b p)
    (hne : j' ≠ J) (hv : ColAt D s b (j' * nC2 D) v) : ColAt D s' b (j' * nC2 D) v := by
  intro c
  refine (hF _ ?_).trans (hv c)
  have hl := colIdx_lt c
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := Nat.mul_le_mul_right (nC2 D) (show j' + 1 ≤ J by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    left; omega
  · have := Nat.mul_le_mul_right (nC2 D) (show J + 1 ≤ j' by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    right; omega

end Blocks

/-! ### The loops -/

/-- The sizes read by `roundsLoop`. -/
structure rounds_EnvI (D : Dims) (κ : ℕ) (env : String → ℕ) : Prop where
  N : env "N" = D.N
  K : env "K" = D.K
  C2 : env "C2" = nC2 D
  M4 : env "M4" = nM4 D
  G4 : env "G4" = nC2 D * nC2 D
  W : env "W" = 2 ^ D.b
  b : env "b" = D.b
  oAaut : env "oAaut" = oAaut D κ
  AD : env "AD" = nAD D
  oH : env "oH" = oH D
  ch : env "ch" = ch D
  cca : env "cca" = cca D
  CD : env "CD" = nCD D

theorem rounds_bv (e : String → ℕ) {x y : String} (h : x ≠ y) (k : ℕ) : bindVar e y k x = e x :=
  if_neg h

theorem rounds_bv2 (e : String → ℕ) {x : String} (h1 : x ≠ "j") (h2 : x ≠ "t") (t j : ℕ) :
    bindVar (bindVar e "t" t) "j" j x = e x := by
  rw [rounds_bv _ h1, rounds_bv _ h2]

theorem rounds_env_of {D : Dims} {κ : ℕ} {e : String → ℕ} (hI : rounds_EnvI D κ e) (t j : ℕ) :
    rounds_Env D κ t j (bindVar (bindVar e "t" t) "j" j) where
  N := (rounds_bv2 e (by decide) (by decide) t j).trans hI.N
  K := (rounds_bv2 e (by decide) (by decide) t j).trans hI.K
  C2 := (rounds_bv2 e (by decide) (by decide) t j).trans hI.C2
  M4 := (rounds_bv2 e (by decide) (by decide) t j).trans hI.M4
  G4 := (rounds_bv2 e (by decide) (by decide) t j).trans hI.G4
  W := (rounds_bv2 e (by decide) (by decide) t j).trans hI.W
  t := by rw [rounds_bv _ (by decide)]; exact if_pos rfl
  j := if_pos rfl
  oAaut := (rounds_bv2 e (by decide) (by decide) t j).trans hI.oAaut
  AD := (rounds_bv2 e (by decide) (by decide) t j).trans hI.AD
  oH := (rounds_bv2 e (by decide) (by decide) t j).trans hI.oH
  ch := (rounds_bv2 e (by decide) (by decide) t j).trans hI.ch
  cca := (rounds_bv2 e (by decide) (by decide) t j).trans hI.cca
  CD := (rounds_bv2 e (by decide) (by decide) t j).trans hI.CD

section Loops

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))
variable {D : Dims}

/-- `good_foldlM` over `List.range n` with an invariant depending on the index. -/
theorem rounds_good_range {α : Type} (Q : ℕ → α → Prop) (f : α → ℕ → m α) :
    ∀ (n : ℕ) (a : α), Q 0 a → (∀ k < n, ∀ a, Q k a → Good NF (Q (k + 1)) (f a k)) →
      Good NF (Q n) ((List.range n).foldlM f a)
  | 0, a, ha, _ => by simpa using good_pure NF ha
  | n + 1, a, ha, hf => by
    rw [List.range_succ, List.foldlM_append]
    refine good_bind NF (rounds_good_range Q f n a ha fun k hk => hf k (by omega)) fun a' ha' => ?_
    simpa using hf n (by omega) a' ha'

theorem rounds_mpk_nw : "mpk" ∉ writes rounds_body := by rw [rounds_writes_body]; decide
theorem rounds_ct_nw : "ct" ∉ writes rounds_body := by rw [rounds_writes_body]; decide

/-- The helper data of the rounds in the store, for every round `t < b`. -/
def rounds_Helpers (s : Store) (P : AutPub (setting D)) (h : AutData (setting D)) : Prop :=
  ∀ t < D.b, rounds_AdAt D s "mpk" (oAaut D κ + t * nAD D) (P.Aaut t) ∧
    MatAt D s "mpk" (oH D + 2 * t * nM4 D) (P.Hf t) ∧
    MatAt D s "mpk" (oH D + (2 * t + 1) * nM4 D) (P.Hi t) ∧
    ColAt D s "ct" (ch D + 2 * t * nC2 D) (h.hf t) ∧
    ColAt D s "ct" (ch D + (2 * t + 1) * nC2 D) (h.hi t) ∧
    rounds_CdAt D s "ct" (cca D + t * nCD D) (h.caut t)

include hc in
/-- **The rounds**, generic in the environment. -/
theorem rounds_loop_spec {e : String → ℕ} (hI : rounds_EnvI D κ e) {s : Store}
    (hsafe : Safe impl κ roundsLoop e) (hs : Fits impl κ e s) (P : AutPub (setting D))
    (h : AutData (setting D)) {A : Matrix (Fin 2) (Col D.K) (Rg D)} {cv : Col D.K → Rg D}
    (hA : MatAt D s "Ar" 0 A) (hcv : ColAt D s "cr" 0 cv) (hW : rounds_Helpers κ s P h) :
    Good NF (fun s' => Fits impl κ e s' ∧ (∀ b, b ∉ writes roundsLoop → s'.lookup b = s.lookup b) ∧
      ∀ j < 2 ^ D.b, MatAt D s' "Ar" (j * nM4 D) (roundsPK P A D.b j) ∧
        ColAt D s' "cr" (j * nC2 D) (roundsCT P A h cv D.b j))
      (Node.run impl κ H roundsLoop e s) := by
  rw [rounds_loop_eq] at hsafe ⊢
  obtain ⟨hNt, hT⟩ := hsafe
  rw [Node.run_loop, show Size.eval κ e (.var "b") = D.b from hI.b]
  refine rounds_good_range NF (fun t s' => Fits impl κ e s' ∧
      (∀ b, b ∉ writes rounds_body → s'.lookup b = s.lookup b) ∧
      ∀ j < 2 ^ t, MatAt D s' "Ar" (j * nM4 D) (roundsPK P A t j) ∧
        ColAt D s' "cr" (j * nC2 D) (roundsCT P A h cv t j)) _ D.b s
    ⟨hs, fun _ _ => rfl, fun j hj => ?_⟩ (fun t ht s1 ⟨hs1, hk1, hb1⟩ => ?_)
  · obtain rfl : j = 0 := by omega
    rw [Nat.zero_mul, Nat.zero_mul]
    exact ⟨hA, hcv⟩
  obtain ⟨hNj, hJ⟩ := hT t (show t < Size.eval κ e (.var "b") by rw [show Size.eval κ e (.var "b") = D.b from hI.b]; exact ht)
  have hev : Size.eval κ (bindVar e "t" t) (Size.pow2 (.var "t")) = 2 ^ t := by
    simp only [Size.eval, bindVar, if_pos]
  rw [Node.run_loop, hev]
  refine good_mono NF (fun s2 h2 => ⟨h2.1, h2.2.1, fun j hj => h2.2.2 j (by rw [pow_succ] at hj; omega)⟩)
    (rounds_good_range NF (fun j s' => Fits impl κ e s' ∧
      (∀ b, b ∉ writes rounds_body → s'.lookup b = s.lookup b) ∧
      ∀ j' < 2 ^ t + j, MatAt D s' "Ar" (j' * nM4 D) (roundsPK P A (t + 1) j') ∧
        ColAt D s' "cr" (j' * nC2 D) (roundsCT P A h cv (t + 1) j')) _ (2 ^ t) s1
      ⟨hs1, hk1, fun j' hj' => ?_⟩ (fun j hj s2 ⟨hs2, hk2, hb2⟩ => ?_))
  · rw [rounds_PK_lt P A (by omega), rounds_CT_lt P A h cv (by omega)]
    exact hb1 j' (by omega)
  have hblk := hb2 j (by omega)
  rw [rounds_PK_lt P A hj, rounds_CT_lt P A h cv hj] at hblk
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hW t ht
  have hm : s2.lookup "mpk" = s.lookup "mpk" := hk2 _ rounds_mpk_nw
  have hct : s2.lookup "ct" = s.lookup "ct" := hk2 _ rounds_ct_nw
  have hs2' : Fits impl κ (bindVar (bindVar e "t" t) "j" j) s2 :=
    (fits_bindVar impl κ j hNj s2).mpr ((fits_bindVar impl κ t hNt s2).mpr hs2)
  refine good_mono NF ?_ (rounds_body_spec impl κ H NF hc (rounds_env_of hI t j)
    (hJ j (by rw [hev]; exact hj)) hs2' hblk.1 hblk.2 (rounds_adAt_congr hm w1)
    (rounds_matAt_congr hm w2) (rounds_matAt_congr hm w3) (rounds_colAt_congr hct w4)
    (rounds_colAt_congr hct w5) (rounds_cdAt_congr hct w6))
  rintro s3 ⟨hf3, hk3, hAr3, hcr3, hArF, hcrF⟩
  refine ⟨(fits_bindVar impl κ t hNt s3).mp ((fits_bindVar impl κ j hNj s3).mp hf3),
    fun b hb => (hk3 b hb).trans (hk2 b hb), fun j' hj' => ?_⟩
  by_cases hjj : j' = 2 ^ t + j
  · subst hjj
    have e1 := rounds_PK_hi P A t j
    have e2 := rounds_CT_hi P A h cv t j
    exact ⟨fun a c => (hAr3 a c).trans (congrFun (congrFun e1 a) c).symm,
      fun c => (hcr3 c).trans (congrFun e2 c).symm⟩
  · obtain ⟨h1, h2⟩ := hb2 j' (by omega)
    exact ⟨rounds_matAt_frame hArF hjj h1, rounds_colAt_frame hcrF hjj h2⟩

end Loops

/-! ### The helper data in the words -/

section Words

variable {D : Dims} {κ : ℕ}

theorem rounds_nMPK_eq1 : nMPK D κ = oAaut D κ + D.b * nAD D + 2 := by
  unfold nMPK oAaut oAin oA0 oa oH nBC nJ2 nM4 nC2 nAD; ring

theorem rounds_nMPK_eq2 : nMPK D κ =
    oH D + 2 * D.b * nM4 D + (κ * nC2 D + nM4 D + κ * nAD D + D.b * nAD D + 2) := by
  unfold nMPK oH nBC nM4 nC2 nAD; ring

theorem rounds_nCT_eq1 : nCT D κ = cca D + D.b * nCD D + (κ * nC2 D + κ * nCD D + nC2 D + 1) := by
  unfold nCT cca ch nBC nJ2 nC2 nCD; ring

theorem rounds_nCT_eq2 : nCT D κ =
    ch D + 2 * D.b * nC2 D + (D.b * nCD D + κ * nC2 D + κ * nCD D + nC2 D + 1) := by
  unfold nCT ch nBC nC2 nCD; ring

/-- **The helper data of the rounds** are in the words of the store. -/
theorem rounds_helpers_of_words (mpk : MPKt D κ) (k : Keyt D) (ct : CTt D κ) {s : Store}
    (hW : WordsAt D κ mpk k ct s) :
    rounds_Helpers κ s (evalPub (helperMap D) mpk).aut (evalData (helperMap D) mpk ct).aut := by
  obtain ⟨hm, -, hct⟩ := hW
  intro t ht
  have h2 : 2 * t * nM4 D + 2 * nM4 D ≤ 2 * D.b * nM4 D := by nlinarith
  have h2' : 2 * t * nC2 D + 2 * nC2 D ≤ 2 * D.b * nC2 D := by nlinarith
  refine ⟨fun a j ri c => ?_, fun a c => ?_, fun a c => ?_, fun c => ?_, fun c => ?_,
    fun j ri c => ?_⟩
  · have hl := adIdx_lt a j ri c
    have h1 := Nat.mul_le_mul_right (nAD D) (show t + 1 ≤ D.b by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [hm _ (by rw [rounds_nMPK_eq1]; omega)]
    have e : (evalPub (helperMap D) mpk).aut.Aaut t = mpk.Aaut ⟨t, ht⟩ := dif_pos ht
    rw [e]
    exact getD_mpkList_Aaut mpk ⟨t, ht⟩ a j ri c
  · have hl := rounds_entry_lt a c
    rw [hm _ (by rw [rounds_nMPK_eq2]; omega)]
    have e : (evalPub (helperMap D) mpk).aut.Hf t = mpk.H (⟨t, ht⟩, 0) := dif_pos ht
    rw [e, show oH D + 2 * t * nM4 D + ((a : ℕ) * nC2 D + colIdx c) =
      oH D + jIdx ((⟨t, ht⟩, 0) : Jh D) * nM4 D + (a : ℕ) * nC2 D + colIdx c by
        simp only [jIdx, Fin.val_zero]; ring]
    exact getD_mpkList_H mpk _ a c
  · have hl := rounds_entry_lt a c
    rw [hm _ (by rw [rounds_nMPK_eq2, Nat.add_mul, Nat.one_mul]; omega)]
    have e : (evalPub (helperMap D) mpk).aut.Hi t = mpk.H (⟨t, ht⟩, 1) := dif_pos ht
    rw [e, show oH D + (2 * t + 1) * nM4 D + ((a : ℕ) * nC2 D + colIdx c) =
      oH D + jIdx ((⟨t, ht⟩, 1) : Jh D) * nM4 D + (a : ℕ) * nC2 D + colIdx c by
        simp only [jIdx, Fin.val_one]; ring]
    exact getD_mpkList_H mpk _ a c
  · have hl := colIdx_lt c
    rw [hct _ (by rw [rounds_nCT_eq2]; omega)]
    have e : (evalData (helperMap D) mpk ct).aut.hf t = ct.h (⟨t, ht⟩, 0) := dif_pos ht
    rw [e, show ch D + 2 * t * nC2 D + colIdx c =
      ch D + jIdx ((⟨t, ht⟩, 0) : Jh D) * nC2 D + colIdx c by simp only [jIdx, Fin.val_zero]; ring]
    exact getD_ctList_h ct _ c
  · have hl := colIdx_lt c
    rw [hct _ (by rw [rounds_nCT_eq2, Nat.add_mul, Nat.one_mul]; omega)]
    have e : (evalData (helperMap D) mpk ct).aut.hi t = ct.h (⟨t, ht⟩, 1) := dif_pos ht
    rw [e, show ch D + (2 * t + 1) * nC2 D + colIdx c =
      ch D + jIdx ((⟨t, ht⟩, 1) : Jh D) * nC2 D + colIdx c by simp only [jIdx, Fin.val_one]; ring]
    exact getD_ctList_h ct _ c
  · have hl := cdIdx_lt j ri c
    have h1 := Nat.mul_le_mul_right (nCD D) (show t + 1 ≤ D.b by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [hct _ (by rw [rounds_nCT_eq1]; omega)]
    have e : (evalData (helperMap D) mpk ct).aut.caut t = ct.caut ⟨t, ht⟩ := dif_pos ht
    rw [e]
    exact getD_ctList_caut ct ⟨t, ht⟩ j ri c

end Words

/-! ### The circuit's sizes and safety -/

theorem rounds_safeAll_append (impl : Implementation) (κ : ℕ) (env : String → ℕ) :
    ∀ (l1 l2 : List Node), SafeAll impl κ (l1 ++ l2) env → SafeAll impl κ l2 env
  | [], _, h => h
  | _ :: l1, l2, h => rounds_safeAll_append impl κ env l1 l2 h.2

/-- `roundsLoop` is safe at every step `i < κ`. -/
theorem rounds_safe (S κ i : ℕ) (hi : i < κ) :
    Safe (explutCircuit S) κ roundsLoop (bindVar (envG S κ) "i" i) := by
  have h0 := safe_decMid S κ
  rw [decMid_eq] at h0
  obtain ⟨-, h1⟩ := h0
  obtain ⟨hloop, -⟩ := rounds_safeAll_append _ _ _ decConsts _ h1
  obtain ⟨-, hI⟩ := hloop
  have hb : Safe (explutCircuit S) κ evalBody (bindVar (envG S κ) "i" i) := hI i hi
  exact (rounds_safeAll_append _ _ _ evalPre _ hb).1

/-- The sizes of the circuit inside step `i`. -/
theorem rounds_envI (S κ i : ℕ) : rounds_EnvI (dims S κ) κ (bindVar (envG S κ) "i" i) where
  N := (rounds_bv _ (by decide) i).trans (envD_N S κ)
  K := (rounds_bv _ (by decide) i).trans (envD_K S κ)
  C2 := (rounds_bv _ (by decide) i).trans (by rw [env_C2, envD_K]; rfl)
  M4 := (rounds_bv _ (by decide) i).trans (by rw [env_M4, envD_K]; rfl)
  G4 := (rounds_bv _ (by decide) i).trans (by rw [env_G4, envD_K]; unfold nC2; ring)
  W := (rounds_bv _ (by decide) i).trans (envD_W S κ)
  b := (rounds_bv _ (by decide) i).trans (envD_b S κ)
  oAaut := (rounds_bv _ (by decide) i).trans (by
    rw [env_oAaut, env_oAin, env_oA0, env_oa, env_oH, env_BC, env_J2, env_M4, env_C2, env_AD,
      envD_mb, envD_K, envD_b]
    unfold oAaut oAin oA0 oa oH nBC nJ2 nM4 nC2 nAD; ring)
  AD := (rounds_bv _ (by decide) i).trans (by rw [env_AD, envD_K]; unfold nAD; ring)
  oH := (rounds_bv _ (by decide) i).trans (by
    rw [env_oH, env_BC, envD_mb, envD_K]; unfold oH nBC; ring)
  ch := (rounds_bv _ (by decide) i).trans (by
    rw [env_ch, env_BC, envD_mb, envD_K]; unfold ch nBC; ring)
  cca := (rounds_bv _ (by decide) i).trans (by
    rw [env_cca, env_ch, env_BC, env_J2, env_C2, envD_mb, envD_K, envD_b]
    unfold cca ch nBC nJ2 nC2; ring)
  CD := (rounds_bv _ (by decide) i).trans (by rw [env_CD, envD_K]; unfold nCD; ring)

/-! ### The rounds -/

/-- **The rounds of step `i`** (`RoundsSpec`). -/
theorem roundsSpec (S κ : ℕ) : RoundsSpec S κ := by
  intro m _ _ _ _ H NF hc i hi mpk k ct s A cv hs hW hA hcv
  have hs' := (fits_bindVar (explutCircuit S) κ i (noBufVar_i S) s).mpr hs
  refine good_mono NF ?_ (rounds_loop_spec (explutCircuit S) κ H NF hc (rounds_envI S κ i)
    (rounds_safe S κ i hi) hs' _ _ hA hcv (rounds_helpers_of_words mpk k ct hW))
  rintro s' ⟨hf, hk, hb⟩
  exact ⟨(fits_bindVar _ κ i (noBufVar_i S) s').mp hf, hk, hb⟩

end AdvancedCryptography.ExpLUT.Arch
