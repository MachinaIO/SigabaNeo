import PE.ExpLUT.ReductionKeySimWords

/-!
# Programming blocks of the simulation matrices

The two loops adding a digit contribution and the one adding the scaled fresh programming
matrix share their inner `w` loop. Its writes are disjoint, as are those of the initial copy
of the programming matrix of `A₀`.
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

theorem bv_eq (env : String → ℕ) (x : String) (k : ℕ) : bindVar env x k x = k := by
  simp [bindVar]

theorem bv_keep (env : String → ℕ) {x y : String} (k : ℕ) (h : x ≠ y) :
    bindVar env y k x = env x := by simp [bindVar, h]

theorem select_beta (c : Column D) (w : Wb D) (p : Wb D × Column D) :
    ((True ∧ colIdx p.2 = colIdx c) ∧ p.1.val = w.val) ↔ p = (w, c) := by
  constructor
  · rintro ⟨⟨_, h⟩, hw⟩
    exact Prod.ext (Fin.ext hw) (colIdx_injective (D := D) h)
  · rintro rfl
    exact ⟨⟨trivial, rfl⟩, rfl⟩

theorem eval_pair (C : Consts) (q : Size) (env : String → ℕ) (u v : String) (k : ℕ) :
    (pairIdx C q u v).eval k env =
      q.eval k env + (env u * C2 C.D + env v) * C.D.N := by
  simp only [pairIdx, Index.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    z, Size.eval, oe_N, oe_C2]
  ring

theorem beta_bound {off : ℕ} (ho : off + nR D ≤ 2 ^ D.b * nR D)
    (i : RowId D) (p : Wb D × Column D) :
    beta off i p + 1 ≤ 2 ^ D.b * nR D :=
  (pos_lt off (.inl (i, p.1)) p.2).trans_le ho

/-- The loop that adds a column `sv` of a programming block. -/
theorem runAddSV {q : Size} {off : ℕ} {i : RowId C.D} {Z : BMat C.D} (c : Column C.D)
    (ho : off + nR C.D ≤ KB.Rr.len C.D C.κ)
    (hc : env "c" = colIdx c)
    (hq : ∀ k w, q.eval k (bindVar env "w" w) = (off + i * C.D.mb * C2 C.D) * C.D.N)
    (hsv : ∀ w : Wb C.D, σ .sv w = Z w c) :
    Run C F₀ env (addSV C q) σ (Batch [.Rr] .Rr (beta off i) (fun p v ↦ v + Z p.1 p.2)
      (fun p ↦ True ∧ colIdx p.2 = colIdx c) σ) := by
  unfold addSV
  refine Batch.loop (fun p ↦ p.1.val) (beta_inj off i) (m := C.D.mb) (fun p ↦ p.1.isLt)
    (by intro; simIx) ?_
  intro w hw τ hτ
  let u : Wb C.D := ⟨w, hw⟩
  refine Step.then_run (stepAccum (x := .Rr) (y := .sv) (n := 1) (ox := beta off i (u, c))
    (oy := w) (by intro; rfl) ?_ (beta_bound ho i (u, c)) ?_ hw) ?_
  · intro k
    rw [eval_pair, hq, bv_eq, bv_keep env (x := "c") w (by decide), hc]
    simp only [beta, pos, lIdx, u]
    ring
  · intro k
    simp only [Index.eval, Size.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bv_eq, z, oe_N]
    ring
  · refine Batch.single (j := (u, c)) (by decide) (select_beta c u) rfl ?_
    simp only [Nat.add_zero, hτ .sv (by decide)]
    exact congrArg _ (hsv u)

theorem vecAt (D : Dims) (cs : List Bool) (f g : ℕ → Rg D) (o : ℕ) :
    VecMat.meaning [G4 D, D.mb, D.N, D.K]
      [rlist D.N D.K (G4 D) f, rlist D.N D.K (G4 D * D.mb) fun r ↦ g (o + r)] cs =
        [rlist D.N D.K D.mb (vecMatF D g (G4 D) D.mb f o)] :=
  meaning_VecMat D.K_pos cs (G4 D) D.mb f (fun r ↦ g (o + r))

/-- One `VecMat` computing a column of the matrix encoded by the digit rows. -/
theorem stepSV {src v : String} {o c : ℕ}
    (hc : env "c" = c) (hs : C.oenv src + env v * CD C.D = o)
    (ho : o + CD C.D ≤ nP C.D C.κ) (hlt : c < C2 C.D) :
    Step C F₀ env
      (.call ⟨VecMat, VecMat.tm⟩ [z C "G4", z C "mb", z C "N", z C "K"]
        [refK .VA, refK .Zm
          ⟨.mul (.mul (.add (z C src) (.mul (.var v) (z C "CD"))) (z C "mb")) (z C "N"),
            [("c", .mul (.mul (z C "G4") (z C "mb")) (z C "N"))]⟩] [refK .sv]) σ
      (write σ .sv 0 C.D.mb
        (vecMatF C.D (σ .Zm) (G4 C.D) C.D.mb (σ .VA) ((o + c * G4 C.D) * C.D.mb))) := by
  have hofs : (o + c * G4 C.D) * C.D.mb + G4 C.D * C.D.mb ≤ nP C.D C.κ * C.D.mb := by
    rw [← Nat.add_mul, Nat.add_assoc]
    have h := mul_add_le_mul (n := G4 C.D) hlt
    rw [c2G4] at h
    exact Nat.mul_le_mul_right _ ((Nat.add_le_add_left h o).trans ho)
  apply Step.of_out
  intro A k a s F hr _
  let ps := [z C "G4", z C "mb", z C "N", z C "K"]
  have hps : ps.map (·.eval k env) = [G4 C.D, C.D.mb, C.D.N, C.D.K] := by
    unfold ps
    simIx
  refine k_call2 (op := ⟨VecMat, VecMat.tm⟩) (ps := ps) (b0 := .VA) (b1 := .Zm) (bo := .sv)
    (i0 := origin) (io := origin) (o0 := 0) (o1 := (o + c * G4 C.D) * C.D.mb) (oo := 0)
    (c0 := G4 C.D) (c1 := G4 C.D * C.D.mb) (n := C.D.mb) hr rfl rfl
    (by rw [hps]; rfl) (by rw [hps]; rfl) (by rw [hps]; rfl) (by rw [hps]; rfl)
    (fun _ ↦ rfl) (by rw [hps]; rfl) ?_ (by simIx) (by rw [zero_add]; exact le_rfl)
    ?_ hofs (by simIx) (by rw [zero_add]; exact le_rfl)
  · intro cs
    rw [hps]
    simp only [Nat.zero_add]
    exact vecAt C.D cs (σ .VA) (σ .Zm) ((o + c * G4 C.D) * C.D.mb)
  · simp only [Index.eval, z, Size.eval, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, oe_N, oe_G4, oe_mb, oe_CD, hc, hs]
    ring

/-- The column loop adding `simS`, for both the fresh and the automorphism tensors. -/
theorem runAddDigits {src v : String} {o off : ℕ} {q : Size} {i : RowId C.D}
    {A : Mat C.D} {Z : ZMat C.D} (hv : v ≠ "c")
    (hs : C.oenv src + env v * CD C.D = o) (ho : o + CD C.D ≤ nP C.D C.κ)
    (hbound : off + nR C.D ≤ KB.Rr.len C.D C.κ)
    (hq : ∀ k c w, q.eval k (bindVar (bindVar env "c" c) "w" w) =
      (off + i * C.D.mb * C2 C.D) * C.D.N)
    (hZ : ZdAt C.D (σ .Zm) o Z) (hVA : GAt C.D (σ .VA) A) :
    Run C F₀ env (addDigits C src v q) σ
      (Beta [.sv, .Rr] .Rr off i (columnSum A Z) σ) := by
  unfold addDigits Beta
  refine Batch.loop (fun p ↦ colIdx p.2) (beta_inj off i) (m := C2 C.D) (fun p ↦ c_lt p.2)
    (by intro; simIx) ?_
  intro j hj τ hτ
  obtain ⟨c, rfl⟩ := col_of_lt hj
  refine Seq.step (stepSV (c := colIdx c) (o := o) (bv_eq _ _ _)
    (by rw [bv_keep _ _ hv]; exact hs) ho hj) ?_
  refine Seq.cons (runAddSV (Z := columnSum A Z) c hbound (bv_eq _ _ _) (fun k w ↦ hq k _ w) ?_)
    (fun ρ hρ ↦ Seq.nil ?_)
  · intro w
    rw [write_eq, upd_all _ _ _ w.isLt, hτ .Zm (by decide), hτ .VA (by decide)]
    exact digit_vec hZ hVA c w
  · exact Batch.before hρ (us := [.sv]) (Frame.refl.put (by decide)) (write_ne (by decide))
      (fun _ hb ↦ List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hb)))
      (fun b hb ↦ List.mem_cons_of_mem _ hb)

/-- The scalar product used to add the fresh `Z_i` contribution. -/
theorem scaledZ {f u : ℕ → Rg D} {μ : Rg D} {Z : BMat D} {i : ℕ}
    (hZ : ZAt D f i Z) (hu : u 0 = μ) (w : Wb D) (c : Column D) :
    mmF D 1 1 (fun r ↦ f ((i + colIdx c) * D.mb + r)) (fun r ↦ u (0 + r)) w =
      (μ • Z) w c := by
  simp only [mmF, Finset.sum_range_one, Nat.div_one, Nat.mod_one, Nat.zero_add, Nat.add_zero,
    Nat.mul_one, hu, Matrix.smul_apply, smul_eq_mul]
  exact (mul_comm _ _).trans (congrArg _ (hZ w c))

theorem runAddZ {i : ℕ} {μ : Rg C.D} {Z : BMat C.D}
    (hi : env "i" = i) (hik : i < C.κ)
    (hZ : ZAt C.D (σ .Zm) (i * C2 C.D) Z) (hμ : σ .mu 0 = μ) :
    Run C F₀ env (addZ C) σ
      (Beta [.sv, .Rr] .Rr 0 (setting C.D).row0 (μ • Z) σ) := by
  unfold addZ Beta
  refine Batch.loop (fun p ↦ colIdx p.2) (beta_inj 0 (setting C.D).row0)
    (m := C2 C.D) (fun p ↦ c_lt p.2) (by intro; simIx) ?_
  intro j hj τ hτ
  obtain ⟨c, rfl⟩ := col_of_lt hj
  have hlt := mul_add_lt_mul hik hj
  have hzm : (i * C2 C.D + colIdx c) * C.D.mb + C.D.mb * 1 ≤ KB.Zm.len C.D C.κ := by
    rw [Nat.mul_one]
    apply mul_add_le_mul
    show _ < nP C.D C.κ
    unfold nP oAu oIn oR0
    omega
  refine Seq.step (stepMM (m := C.D.mb) (n := 1) (p := 1) (x := .Zm) (y := .mu) (dst := .sv)
    (ox := (i * C2 C.D + colIdx c) * C.D.mb) (oy := 0) (oo := 0)
    (by intro; simIx) (by intro; rfl) (by intro; rfl) ?_ hzm (by intro; simIx)
    (show 0 + 1 * 1 ≤ 1 by decide) (by intro; simIx) (by rw [zero_add, mul_one]; exact le_rfl)) ?_
  · intro k
    simp only [Index.eval, z, Size.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      oe_N, oe_mb, oe_C2, bv_eq, bv_keep env (x := "i") _ (by decide : "i" ≠ "c"), hi]
    ring
  have hbound : 0 + nR C.D ≤ KB.Rr.len C.D C.κ := by
    rw [zero_add]
    exact Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ C.D.b)
  refine Seq.cons (runAddSV (Z := μ • Z) (i := (setting C.D).row0) c hbound (bv_eq _ _ _)
    (by intro k w; simp [Size.eval, Setting.row0]) ?_) (fun ρ hρ ↦ Seq.nil ?_)
  · intro w
    rw [write_eq, Nat.mul_one, upd_all _ _ _ w.isLt, hτ .Zm (by decide), hτ .mu (by decide)]
    exact scaledZ hZ hμ w c
  · exact Batch.before hρ (us := [.sv]) (Frame.refl.put (by decide)) (write_ne (by decide))
      (fun _ hb ↦ List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hb)))
      (fun _ hb ↦ List.mem_cons_of_mem _ hb)

/-- The initial copy of the programming rows of `A₀`. -/
def initLoop (C : Consts) : Node :=
  .loop "c" (z C "C2") (.loop "w" (z C "mb")
    (.copy (refK .R (pairIdx C (.const 0) "w" "c"))
      (refK .Zm ⟨.mul (.mul (z C "oR0") (z C "mb")) (z C "N"),
        [("c", .mul (z C "mb") (z C "N")), ("w", z C "N")]⟩) (z C "N")))

theorem runInitLoop {Z : BMat C.D} (hZ : ZAt C.D (σ .Zm) (oR0 C.D C.κ) Z) :
    Run C F₀ env (initLoop C) σ
      (Batch [.R] .R (beta 0 (setting C.D).row0) (fun p _ ↦ Z p.1 p.2) (fun _ ↦ True) σ) := by
  unfold initLoop
  refine Batch.loop (fun p ↦ colIdx p.2) (beta_inj 0 (setting C.D).row0) (m := C2 C.D)
    (fun p ↦ c_lt p.2) (by intro; simIx) ?_
  intro j hj τ hτ
  obtain ⟨c, rfl⟩ := col_of_lt hj
  refine Batch.loop (fun p ↦ p.1.val) (beta_inj 0 (setting C.D).row0) (m := C.D.mb)
    (fun p ↦ p.1.isLt) (by intro; simIx) ?_
  intro w hw ρ hρ
  let u : Wb C.D := ⟨w, hw⟩
  have hread : (oR0 C.D C.κ + colIdx c) * C.D.mb + w + 1 ≤ KB.Zm.len C.D C.κ :=
    mul_add_lt_mul (show oR0 C.D C.κ + colIdx c < nP C.D C.κ by unfold nP oAu oIn; omega) hw
  have hwrite : beta 0 (setting C.D).row0 (u, c) + 1 ≤ KB.R.len C.D C.κ := by
    have h := pos_lt 0 (.inl ((setting C.D).row0, u)) c
    rw [Nat.zero_add] at h
    exact h
  refine Step.then_run (stepCopy (x := .Zm) (dst := .R) (n := 1)
    (ox := (oR0 C.D C.κ + colIdx c) * C.D.mb + w) (oo := beta 0 (setting C.D).row0 (u, c))
    (by intro; simIx) ?_ hread ?_ hwrite) ?_
  · intro k
    simp only [Index.eval, z, Size.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      oe_N, oe_mb, oe_oR0, bv_keep _ _ (by decide : "c" ≠ "w"), bv_eq]
    ring
  · intro k
    rw [eval_pair, bv_eq, bv_keep _ _ (by decide : "c" ≠ "w"), bv_eq]
    simp [Size.eval, beta, pos, lIdx, Setting.row0, u]
  · refine Batch.single (j := (u, c)) (by decide) (select_beta c u) rfl ?_
    rw [Nat.add_zero, hρ .Zm (by decide), hτ .Zm (by decide)]
    exact hZ u c

theorem runInitial {m : MPKt C.D C.κ} {Z : BMat C.D} (hm : ListAt C.D (σ .mpk) (mpkList m))
    (hZ : ZAt C.D (σ .Zm) (oR0 C.D C.κ) Z) (h0 : ZeroAt C.D (σ .R) (nR C.D)) :
    Seq C F₀ env (initial C) σ (fun τ ↦ Frame σ τ simW ∧ MatAtK C.D (τ .Acur) 0 m.A0 ∧
      SimAt C.D (τ .R) 0 (jβ (setting C.D).row0 Z)) := by
  let σ₁ := write σ .Acur 0 (M4 C.D) fun q ↦ σ .mpk (Arch.oA0 C.D C.κ + q)
  have hi : initial C = [.copy (refK .Acur) (refK .mpk (addr C (z C "oA0")))
      (.mul (z C "M4") (z C "N")), initLoop C] := rfl
  rw [hi]
  refine Seq.step (τ := σ₁) (stepCopy (x := .mpk) (dst := .Acur) (n := M4 C.D)
    (ox := Arch.oA0 C.D C.κ) (oo := 0) (by intro; simIx) (by intro; simIx) ?_
    (by intro; simIx) (by rw [zero_add]; exact le_rfl)) ?_
  · show _ ≤ EncRun.P C.D C.κ
    unfold EncRun.P Arch.od Arch.oAaut Arch.oAin
    omega
  have hZ₁ : ZAt C.D (σ₁ .Zm) (oR0 C.D C.κ) Z := by
    unfold σ₁
    rw [write_ne (by decide)]
    exact hZ
  refine Seq.cons (runInitLoop hZ₁) (fun τ hτ ↦ Seq.nil ?_)
  have hzero : ∀ (l : Row C.D) (c : Column C.D), σ₁ .R (pos 0 l c) = 0 := by
    intro l c
    have h := pos_lt 0 l c
    rw [zero_add] at h
    unfold σ₁
    rw [write_ne (by decide)]
    exact h0 _ h
  have hb : Beta [.R] .R 0 (setting C.D).row0 Z σ₁ τ := by
    refine ⟨hτ.1, ?_, hτ.2.2⟩
    intro p hp
    rw [hτ.2.1 p hp, beta, hzero]
    dsimp only
    rw [zero_add]
  refine ⟨(Frame.refl.put (b := .Acur) (by decide)).trans
    (hτ.1.weaken (by intro b hb; rw [List.mem_singleton.mp hb]; decide)), ?_, ?_⟩
  · rw [hτ.1 .Acur (by decide)]
    intro a c
    unfold σ₁
    rw [write_eq, upd_in _ _ (colEntry_lt a c)]
    exact read_A0 hm a c
  · have hR : SimAt C.D (σ₁ .R) 0 0 := fun l c ↦ hzero l c
    have h := Beta.matrix hb hR
    rw [zero_add] at h
    exact h

end AdvancedCryptography.ExpLUT.Red.Key.Sim

end
