import PE.Impl.ExpLUT.Asymptotic.KeyPublicRowCost
import PE.Impl.ExpLUT.Asymptotic.KeyCorrectionCost

/-! Compiled public-row traversal, gadget digits, corrections, and final key assembly. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.Candidate
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime
variable {D : Dims} {M I : ℕ}
noncomputable def pubStepTime (D : Dims) (M I : ℕ) := rowClock D M I + appendAllowance M

theorem pubStep (ctx : Room D M I) (q : Fin (setting D).E.W) (b : Fin 64 → ℕ)
    (h : RingInputs M D.N D.K (layout M D.N D.K b))
    (hb : b rB1 = 1) (hz : b rZ ≤ D.N * D.K) (hw : Caps M b)
    (hs : b 15 + D.N * D.K ≤ M) :
    Cert (MVM.compile (.seq (publicRowC D q) (.app 15 rIa)))
      (layout M D.N D.K b)
      (layout M D.N D.K (Function.update b 15 (b 15 + D.N * D.K)))
      (pubStepTime D M I) := by
  let c := Function.update b rIa (D.N * D.K)
  have hi := h.update_layout rIa (D.N * D.K) h.ring
  have ho : c 15 = b 15 := by simp [c]
  have ha : c rIa = D.N * D.K := by simp [c]
  have p0 := publicRow ctx q b h hw hb hz
  have p1 := layout_append_uniform M D.N D.K c hi.top 15 rIa
    (by rw [ho, ha]; exact hs)
  have hl : c ≤ b := cap_update_le b rIa _ (by rw [hw rIa (by decide)]; exact h.ring)
  apply (p0.seq p1).mono le_rfl _ le_rfl
  apply layout_mono
  intro r
  by_cases hr : r = 15
  · subst r; simp only [Function.update_self, ho, ha]; exact le_rfl
  · simp only [Function.update_of_ne hr]; exact hl r

theorem pubAppend (ctx : Room D M I) (qs : List (Fin (setting D).E.W)) (b : Fin 64 → ℕ)
    (h : RingInputs M D.N D.K (layout M D.N D.K b))
    (hb : b rB1 = 1) (hz : b rZ ≤ D.N * D.K)
    (hw : ∀ r ∈ publicScratch, b r = M)
    (hs : b 15 + qs.length * (D.N * D.K) ≤ M) :
    Cert (MVM.compile (publicRowsAppendC D qs)) (layout M D.N D.K b)
      (layout M D.N D.K
        (Function.update b 15 (b 15 + qs.length * (D.N * D.K))))
      (qs.length * (pubStepTime D M I) + (2 * M + 5)) := by
  induction qs generalizing b with
  | nil =>
    simpa [publicRowsAppendC] using (compile_nop (layout M D.N D.K b)
      M h.top).mono le_rfl le_rfl (show 2 * (M + 1) + 3 ≤ 2 * M + 5 by omega)
  | cons q qs ih =>
    have hs0 : b 15 + D.N * D.K ≤ M := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hs; omega
    have p0 := pubStep ctx q b h hb hz hw hs0
    let c := Function.update b 15 (b 15 + D.N * D.K)
    have hc := h.update_layout 15 _ hs0
    have p1 := ih c hc (by simpa [c] using hb) (by simpa [c] using hz)
      (by intro r hr
          have hn : r ≠ 15 := by intro he; subst r; norm_num [publicScratch] at hr
          simpa [c, Function.update_of_ne hn] using hw r hr)
      (by simp only [c, Function.update_self, List.length_cons, Nat.add_mul, Nat.one_mul] at *
          omega)
    have he : Function.update c 15 (c 15 + qs.length * (D.N * D.K)) =
        Function.update b 15 (b 15 + (q :: qs).length * (D.N * D.K)) := by
      simp only [c, Function.update_self, cap_reset, List.length_cons, Nat.add_mul, Nat.one_mul]
      congr 1; omega
    rw [he] at p1
    exact (p0.seq p1).seq_assoc.mono le_rfl le_rfl
      (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)

/-- Initial clear and the entire enumeration of public-map rows. -/
theorem pubClear (ctx : Room D M I) (qs : List (Fin (setting D).E.W)) (b : Fin 64 → ℕ)
    (h : RingInputs M D.N D.K (layout M D.N D.K b))
    (hb : b rB1 = 1) (hz : b rZ ≤ D.N * D.K)
    (hs : qs.length * (D.N * D.K) ≤ M) :
    Cert (MVM.compile (.seq (.clr 15) (publicRowsAppendC D qs))) (layout M D.N D.K b)
      (layout M D.N D.K (Function.update (publicBase M b) 15
        (qs.length * (D.N * D.K))))
      ((2 * M + 5) + (qs.length * (pubStepTime D M I) + (2 * M + 5))) := by
  let c := publicBase M b
  have hc := publicBase_inputs M D.N D.K b h
  have p0 := layout_clear_update M D.N D.K c hc.top 15
  have p1 := pubAppend ctx qs (Function.update c 15 0)
    (hc.update_layout 15 0 (by omega))
    (by simpa [c, publicBase, publicScratch] using hb)
    (by simpa [c, publicBase, publicScratch] using hz)
    (by intro r hr
        have hn : r ≠ 15 := by intro he; subst r; norm_num [publicScratch] at hr
        simp [Function.update_of_ne hn, c, publicBase, hr])
    (by simpa using hs)
  simp only [Function.update_self, zero_add, cap_reset] at p1
  exact (p0.seq p1).mono (layout_mono _ _ _ (le_publicBase _ _ _ b h)) le_rfl le_rfl

noncomputable def rows (D : Dims) (M : ℕ) (b : Fin 64 → ℕ) :=
  Function.update (publicBase M b) 15 ((setting D).E.W*(D.N*D.K))
noncomputable def digits (D : Dims) (M : ℕ) (b : Fin 64 → ℕ) := digitsTailResult D M (rows D M b)
noncomputable def digitClock (D : Dims) (M I : ℕ) :=
  ((2*M+5)+((setting D).E.W*pubStepTime D M I+(2*M+5)))+digitsTailTime D M

theorem digitProgram (ctx : Room D M I) (b : Fin 64 → ℕ)
    (h : RingInputs M D.N D.K (layout M D.N D.K b)) (hb : b rB1 = 1) (hz : b rZ ≤ D.N*D.K) :
    Cert (MVM.compile (keyDigitsC D)) (layout M D.N D.K b) (layout M D.N D.K (digits D M b)) (digitClock D M I) ∧
    RingInputs M D.N D.K (layout M D.N D.K (digits D M b)) := by
  have hrows := pubClear ctx (Enum.list (α := Fin (setting D).E.W)) b h hb hz (by simpa only [len_fin] using ctx.publicRows)
  simp only [len_fin] at hrows
  have hi : RingInputs M D.N D.K (layout M D.N D.K (rows D M b)) :=
    (publicBase_inputs _ _ _ b h).update_layout 15 _ ctx.publicRows
  have ho : mpkDOffset D ≤ M := (Nat.sub_le (codecSize (mpkEnc D)) _).trans ctx.mpk
  have hk : D.K*(D.N*D.K) ≤ M := by have := ctx.negative; omega
  have hq : (setting D).E.W*(D.K*(D.N*D.K)) ≤ M := by have := ctx.source; omega
  have p := compile_digitsTailC D M (rows D M b) hi hb hz ho ctx.target ctx.width hk hq
  exact ⟨hrows.seq p, digitsTailResult_inputs D M _ hi ho ctx.target ctx.width hq⟩

noncomputable def proposalClock (D : Dims) (M I : ℕ) :=
  (digitClock D M I + ((2*M+5) + corrTime D M I)) + assembleTime D M I

theorem proposal (ctx : Room D M I) (b : Fin 64 → ℕ)
    (h : RingInputs M D.N D.K (layout M D.N D.K b)) (hb : b rB1 = 1) (hz : b rZ ≤ D.N*D.K) :
    ∃ c : Fin 64 → ℕ, Cert (MVM.compile (proposalKeyC D)) (layout M D.N D.K b)
      (layout M D.N D.K c) (proposalClock D M I) ∧ RingInputs M D.N D.K (layout M D.N D.K c) ∧ c rB1 = 1 ∧ c rZ ≤ D.N*D.K := by
  let d := digits D M b
  obtain ⟨p,hi⟩ := digitProgram ctx b h hb hz
  have fields := digitsTailResult_fields D M (rows D M b)
  let ready := Function.update d 17 (d rDq)
  have hready : RingInputs M D.N D.K (layout M D.N D.K ready) :=
    hi.update_layout 17 _ (by simpa using hi.top (tR rDq))
  have p1 := layout_copy_update M D.N D.K d hi.top 17 rDq
  have hbit : ready rB1 = 1 := fields.2.1.trans hb
  have hzero : ready rZ ≤ D.N*D.K := fields.2.2.1.le.trans hz
  have hx : D.N*D.K ≤ ready rQx := h.ring.trans fields.2.2.2.1.ge
  have hy : D.N*D.K ≤ ready rQy := h.ring.trans fields.2.2.2.2.1.ge
  have p2 := correction ctx ready hready hbit hzero hx hy
  let c := Function.update (correctionBase M ready) 18 (nPI D*(D.N*D.K))
  have hlen : nPI D*(D.N*D.K) ≤ M := (Nat.mul_le_mul_right _ ctx.sizes.candidate).trans ctx.offsets
  have hc : RingInputs M D.N D.K (layout M D.N D.K c) := (correctionBase_inputs _ _ _ _ hready).update_layout 18 _ hlen
  have hs : c 18 + c 17 ≤ M := by
    change nPI D*(D.N*D.K)+ d rDq ≤ M
    change nPI D*(D.N*D.K)+ digitsTailResult D M (rows D M b) rDq ≤ M
    rw [fields.1]
    apply le_trans _ ctx.source
    gcongr
    exact ctx.sizes.candidate
  obtain ⟨p3,h3⟩ := assemble ctx c hc hbit hzero hs
  exact ⟨_,(p.seq (p1.seq p2)).seq p3,h3,hbit,hzero⟩

end AdvancedEncryption.ExpLUT.Asymptotic.Candidate
