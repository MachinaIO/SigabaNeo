import PE.ExpLUT.Impl.RedShapes
import PE.ExpLUT.Impl.RedDecodeAttrComponent

/-!
# `DecodeAttr` on column primitives: running time and implementation

The machine of `DecodeAttr⟨k, L, W⟩` (`DecodeAttrTM.prog`): `1^k` and `1^(8k)` (`unaryB`),
`k` rounds of eight positions and eight shifts, the verdict and the outputs. Every round sweeps
all words, among them `q` (`L` bits), `ql` (`W` bits) and `1^(8k)`, so the time is
`Θ((8 k + 1) (L + W + 8 k + 1))`.
-/

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Words SigabaNeo.ComponentMachines.Shift
open AdvancedCryptography.ExpLUT.Arch

namespace DecodeAttrTM

theorem f1_rest : F1 rest := rfl
theorem f1_outP : F1 outP := rfl
theorem coinFree_pre : pre.CoinFree := rfl
theorem loopFree_pre : pre.LoopFree := by simp [pre, seqs, Prog.LoopFree]
theorem pcount_pre : pre.pcount = 20 := rfl

theorem canon_eq (k L W : ℕ) :
    canon DecodeAttr 24 [k, L, W] =
      ofList (l0 (Component.bitsBE (Nat.size k) k) (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W)
        (natsToBits (List.replicate L 0)) (Component.bitsBE W 0)) := by
  rw [canon, show DecodeAttr.zeroInputs [k, L, W] = [List.replicate L 0, [0]] by
    simp [Component.zeroInputs, DecodeAttr, pt, Component.env, Size.eval, List.lookup], inputStore_eq,
    Ops.flatMap_bitsBE_one (by simp)]

theorem cntU_posStep (M : ℕ) : cntU M posStep ≤ 30 * M + 100 := by
  simp only [cntU, posStep, seqs, condPush, push, sin, Prim.pad]
  omega

theorem cntU_flushStep (M : ℕ) : cntU M flushStep ≤ 10 * M + 30 := by
  simp only [cntU, flushStep, push, sin, Prim.pad]
  omega

theorem cntU_body (M : ℕ) : cntU M body ≤ 400 * M + 1100 := by
  have h1 := cntU_posStep M
  have h2 := cntU_flushStep M
  simp only [body, cntU, cntU_repS]
  omega

theorem cntU_mid (M : ℕ) : cntU M mid ≤ 10 * M + 30 := by
  simp only [cntU, mid, seqs, Prim.pad]
  omega

theorem cntU_fin (M : ℕ) : cntU M fin ≤ 20 * M + 60 := by
  simp only [cntU, fin, seqs, Prim.pad]
  omega

theorem cntU_outP (M : ℕ) : cntU M outP ≤ 60 * M + 100 := by
  simp only [cntU, outP, seqs, Prim.pad]
  omega

section
variable (a0 a1 a2 Q Lb : List Bool)

/-- The loop's store. -/
def sL : Tape.Store 24 :=
  Function.update (G (c0 a0 a1 a2 Q Lb) (m0 a0 Q Lb)) 18 (List.replicate (bitsVal a0) true)

theorem run_mid' : run mid (ofList (l3 a0 a1 a2 Q Lb) : Tape.Store 24) = sL a0 a1 a2 Q Lb :=
  run_mid a0 a1 a2 Q Lb

theorem exactTime_split :
    exactTime prog (ofList (l0 a0 a1 a2 Q Lb) : Tape.Store 24) =
      exactTime pre (ofList (l0 a0 a1 a2 Q Lb)) +
        (exactTime una1 (ofList (l1 a0 a1 a2 Q Lb)) +
          (exactTime una2 (ofList (l2 a0 a1 a2 Q Lb)) +
            (exactTime mid (ofList (l3 a0 a1 a2 Q Lb)) +
              (exactTime (.loop 18 body) (sL a0 a1 a2 Q Lb) +
                exactTime fin (run (.loop 18 body) (sL a0 a1 a2 Q Lb)))))) +
        exactTime outP (run rest (ofList (l3 a0 a1 a2 Q Lb))) := by
  simp only [prog, main, rest, seqs, exactTime_seq, run_seq, run_pre, run_una1', run_una2',
    run_mid']

theorem cnt_rest (M : ℕ) :
    cnt M rest (ofList (l3 a0 a1 a2 Q Lb)) ≤
      (10 * M + 30) + (2 + bitsVal a0 * (2 * M + 4 + (400 * M + 1100))) + (20 * M + 60) := by
  simp only [rest, seqs, cnt.eq_3, run_mid']
  have e1 := (cnt_le_cntU M mid rfl (ofList (l3 a0 a1 a2 Q Lb))).trans (cntU_mid M)
  have e2 := cnt_loop_le M 18 body (sL a0 a1 a2 Q Lb) (R := 400 * M + 1100)
    fun j _ => (cnt_le_cntU M body rfl _).trans (cntU_body M)
  have e3 := (cnt_le_cntU M fin rfl (run (.loop 18 body) (sL a0 a1 a2 Q Lb))).trans (cntU_fin M)
  have l18 : (sL a0 a1 a2 Q Lb 18).length = bitsVal a0 := by simp [sL]
  rw [l18] at e2
  omega

theorem time_le (M : ℕ) (hM : 12 ≤ M)
    (h0 : ∀ x ∈ l0 a0 a1 a2 Q Lb, x.length ≤ M) (h1 : ∀ x ∈ l1 a0 a1 a2 Q Lb, x.length ≤ M)
    (h2 : ∀ x ∈ l2 a0 a1 a2 Q Lb, x.length ≤ M) (h3 : ∀ x ∈ l3 a0 a1 a2 Q Lb, x.length ≤ M)
    (hv : bitsVal (a0 ++ [false, false, false]) ≤ M) :
    exactTime prog (ofList (l0 a0 a1 a2 Q Lb) : Tape.Store 24) ≤
      20 * (2 * (M + 20) + 5) + 20 * (a0.length + bitsVal a0 + 1) * (M + 1) +
        20 * ((a0 ++ [false, false, false]).length + bitsVal (a0 ++ [false, false, false]) + 1) *
          (M + 1) +
        ((10 * M + 30) + (2 + bitsVal a0 * (2 * M + 4 + (400 * M + 1100))) + (20 * M + 60)) +
        (60 * M + 100) := by
  have hs0 := maxLen_ofList_le (k := 24) h0
  have hs1 := maxLen_ofList_le (k := 24) h1
  have hs2 := maxLen_ofList_le (k := 24) h2
  have hs3 := maxLen_ofList_le (k := 24) h3
  have hv0 : bitsVal a0 ≤ M := by
    rw [bitsVal_k8] at hv; omega
  have ep := (exactTime_le_timeBound pre coinFree_pre M _ hs0).trans
    ((timeBound_le_pcount pre loopFree_pre M).trans (by rw [pcount_pre]))
  have eu1 := exactTime_unaryB_le (src := (0 : Fin 24)) (rem := 20) (cnt' := 21) (dst := 17)
    (tmp := 22) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (ofList (l1 a0 a1 a2 Q Lb)) rfl rfl rfl rfl
    hs1 hv0
  have eu2 := exactTime_unaryB_le (src := (19 : Fin 24)) (rem := 20) (cnt' := 21) (dst := 23)
    (tmp := 22) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (ofList (l2 a0 a1 a2 Q Lb)) rfl rfl rfl rfl
    hs2 hv
  have er := (exactTime_le_cnt rest _ (maxLe_of_f1 (by omega) rest f1_rest _ hs3)).trans
    (cnt_rest a0 a1 a2 Q Lb M)
  have hro := maxLen_run_f1 (by omega) rest f1_rest _ hs3
  have eo := (exactTime_le_cnt outP _ (maxLe_of_f1 (by omega) outP f1_outP _ hro)).trans
    ((cnt_le_cntU M outP rfl _).trans (cntU_outP M))
  have ers : exactTime rest (ofList (l3 a0 a1 a2 Q Lb)) =
      exactTime mid (ofList (l3 a0 a1 a2 Q Lb)) +
        (exactTime (.loop 18 body) (sL a0 a1 a2 Q Lb) +
          exactTime fin (run (.loop 18 body) (sL a0 a1 a2 Q Lb))) := by
    simp only [rest, seqs, exactTime_seq, run_mid']
  have e1 : (ofList (l1 a0 a1 a2 Q Lb) : Tape.Store 24) 0 = a0 := rfl
  have e2 : (ofList (l2 a0 a1 a2 Q Lb) : Tape.Store 24) 19 = a0 ++ [false, false, false] := rfl
  rw [e1] at eu1
  rw [e2] at eu2
  change exactTime una1 _ ≤ _ at eu1
  change exactTime una2 _ ≤ _ at eu2
  rw [exactTime_split]
  omega

theorem time_ge_loop (t : Fin 24) (hp : (Prog.loop 18 body).Preserves t) :
    bitsVal a0 * (2 * (sL a0 a1 a2 Q Lb t).length + 4) ≤
      exactTime prog (ofList (l0 a0 a1 a2 Q Lb) : Tape.Store 24) := by
  have h := loop_ge 18 body t hp rfl (sL a0 a1 a2 Q Lb)
  have l18 : (sL a0 a1 a2 Q Lb 18).length = bitsVal a0 := by simp [sL]
  rw [l18] at h
  rw [exactTime_split]
  omega

end

/-- The bound on every word. -/
def B (k L W : ℕ) : ℕ := L + W + 8 * k + Nat.size k + Nat.size L + Nat.size W + 12

set_option maxHeartbeats 1000000 in
theorem steps_bounds (k L W : ℕ) :
    exactTime prog (canon DecodeAttr 24 [k, L, W]) ≤ 5000 * ((k + 1) * (B k L W + 1)) ∧
      (8 * k + 1) * (L + W + 8 * k + 1) ≤ 20 * exactTime prog (canon DecodeAttr 24 [k, L, W]) := by
  rw [canon_eq]
  have hks := size_le_self k
  have hLs := size_le_self L
  have hWs := size_le_self W
  have hk := bitsVal_bitsBE_size k
  have hQ : (natsToBits (List.replicate L 0)).length = L := by simp [natsToBits]
  set a0 := Component.bitsBE (Nat.size k) k
  set a1 := Component.bitsBE (Nat.size L) L
  set a2 := Component.bitsBE (Nat.size W) W
  set Q := natsToBits (List.replicate L 0)
  set Lb := Component.bitsBE W 0
  have l0' : a0.length = Nat.size k := Component.length_bitsBE _ _
  have l1' : a1.length = Nat.size L := Component.length_bitsBE _ _
  have l2' : a2.length = Nat.size W := Component.length_bitsBE _ _
  have lb' : Lb.length = W := Component.length_bitsBE _ _
  have hk8 : bitsVal (a0 ++ [false, false, false]) = 8 * k := by rw [bitsVal_k8, hk]
  set b := B k L W with hb
  simp only [B] at hb
  have hup := time_le a0 a1 a2 Q Lb b (by omega)
    (by simp [l0, l0', l1', l2', lb', hQ]; omega)
    (by simp [l1, l0', l1', l2', lb', hQ]; omega)
    (by simp [l2, l1, l0', l1', l2', lb', hQ, hk]; omega)
    (by simp [l3, l2, l1, l0', l1', l2', lb', hQ, hk, hk8]; omega)
    (by omega)
  rw [hk, hk8] at hup
  simp only [List.length_append, l0', List.length_cons, List.length_nil] at hup
  refine ⟨?_, ?_⟩
  · generalize exactTime prog (ofList (l0 a0 a1 a2 Q Lb) : Tape.Store 24) = T at hup ⊢
    have hb1 : 12 ≤ b := by omega
    have e1 : 20 * (Nat.size k + k + 1) * (b + 1) ≤ 40 * ((k + 1) * (b + 1)) := by nlinarith
    have e2 : 20 * (Nat.size k + (0 + 1 + 1 + 1) + 8 * k + 1) * (b + 1) ≤
        400 * ((k + 1) * (b + 1)) := by nlinarith
    have e3 : k * (2 * b + 4 + (400 * b + 1100)) ≤ 1600 * ((k + 1) * (b + 1)) := by nlinarith
    have e4 : 20 * (2 * (b + 20) + 5) + (10 * b + 30) + 2 + (20 * b + 60) + (60 * b + 100) ≤
        1000 * ((k + 1) * (b + 1)) := by nlinarith
    omega
  -- lower bound
  have g0 := maxLen_le_exactTime prog charges (ofList (l0 a0 a1 a2 Q Lb) : Tape.Store 24)
  have m3 : Q.length ≤ maxLen (ofList (l0 a0 a1 a2 Q Lb) : Tape.Store 24) :=
    le_maxLen_ofList (k := 24) (l0 a0 a1 a2 Q Lb) 3
  have m4 : Lb.length ≤ maxLen (ofList (l0 a0 a1 a2 Q Lb) : Tape.Store 24) :=
    le_maxLen_ofList (k := 24) (l0 a0 a1 a2 Q Lb) 4
  have p3 := time_ge_loop a0 a1 a2 Q Lb 3 (preserves_of_preservesB rfl)
  have p4 := time_ge_loop a0 a1 a2 Q Lb 4 (preserves_of_preservesB rfl)
  have p23 := time_ge_loop a0 a1 a2 Q Lb 23 (preserves_of_preservesB rfl)
  have s3 : (sL a0 a1 a2 Q Lb 3).length = L := by simp [sL, G, Gl, c0, hQ]
  have s4 : (sL a0 a1 a2 Q Lb 4).length = W := by simp [sL, G, Gl, c0, lb']
  have s23 : (sL a0 a1 a2 Q Lb 23).length = 8 * k := by simp [sL, G, Gl, c0, hk8]
  rw [s3, hk] at p3
  rw [s4, hk] at p4
  rw [s23, hk] at p23
  rw [hQ] at m3
  rw [lb'] at m4
  generalize exactTime prog (ofList (l0 a0 a1 a2 Q Lb) : Tape.Store 24) = T at *
  generalize maxLen (ofList (l0 a0 a1 a2 Q Lb) : Tape.Store 24) = mx at *
  have e : (8 * k + 1) * (L + W + 8 * k + 1) =
      8 * (k * L) + 8 * (k * W) + 64 * (k * k) + 16 * k + L + W + 1 := by ring
  nlinarith

/-- The cost: `(8 k + 1) (L + W + 8 k + 1)`. -/
def cost : Size := .mul (.add (.mul 8 "k") 1) (.add (.add (.add "L" "W") (.mul 8 "k")) 1)

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = DecodeAttr.params.length →
    exactTime prog (canon DecodeAttr 24 ps) ≤ C * (cost.eval 0 (DecodeAttr.env ps) + 1) ∧
      cost.eval 0 (DecodeAttr.env ps) ≤ C * exactTime prog (canon DecodeAttr 24 ps) := by
  refine ⟨100000, by norm_num, fun ps hps => ?_⟩
  match ps, hps with
  | [k, L, W], _ =>
    obtain ⟨h1, h2⟩ := steps_bounds k L W
    have ev : cost.eval 0 (DecodeAttr.env [k, L, W]) = (8 * k + 1) * (L + W + 8 * k + 1) := rfl
    rw [ev]
    generalize exactTime prog (canon DecodeAttr 24 [k, L, W]) = T at h1 h2 ⊢
    have hks := size_le_self k
    have hLs := size_le_self L
    have hWs := size_le_self W
    simp only [B] at h1
    have u : (k + 1) * (L + W + 8 * k + Nat.size k + Nat.size L + Nat.size W + 12 + 1) ≤
        13 * ((8 * k + 1) * (L + W + 8 * k + 1)) := by nlinarith
    constructor <;> omega

end DecodeAttrTM

/-- **`DecodeAttr` on column primitives**: `k` rounds of eight positions of the query word and
eight shifts of the byte, `Θ((8 k + 1) (L + W + 8 k + 1))` steps. -/
def DecodeAttr.tm : Impl DecodeAttr :=
  progImpl DecodeAttr DecodeAttr.shaped DecodeAttrTM.prog DecodeAttrTM.cost DecodeAttrTM.implements
    DecodeAttrTM.charges DecodeAttrTM.tight

end AdvancedCryptography.ExpLUT.Red
