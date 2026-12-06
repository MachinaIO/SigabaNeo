import PE.Impl.ExpLUT.Asymptotic.EncLoadedClock
import PE.Impl.ExpLUT.Asymptotic.EncTailClock
import PE.Impl.ExpLUT.Asymptotic.EncFieldDegrees
import PE.Impl.ExpLUT.Asymptotic.EncRun
import PE.Impl.ExpLUT.Asymptotic.FamilyPolynomial
import PE.Impl.ExpLUT.Prog.EncNormalizeTime
import SigabaNeoStd.Machines.Prog.FrameFamilyCost

/-! Parameterized clocks for the literal loader and deterministic encryption core. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.XProg Cslib
open Prog Prog.EncW

private def atomTime (M : ℕ) := 2*(M+1)+3

private theorem stable_map {k j} (p : Tape.Prog k) (hp : p.NoGrow) (u : Fin k → Fin j) (M : ℕ) :
    UBP (map u p) M (p.tbC * (M+1)^p.tbD) M := by
  intro ℓ hℓ
  have ht := time_noGrow_le (map u p) (hp.map u) hℓ
  rw [tbC_map, tbD_map] at ht
  exact ⟨ht,Sym.lenBoundT_le_const _ (hp.map _) hℓ⟩

private theorem put {k} (i : Fin k) (w : List Bool) (M : ℕ) (hw : w.length ≤ M) :
    UBP (putW i w) M ((M+1)*(2*(M+(M+1))+5)) M := by
  intro ℓ hℓ
  have ht := timeBoundT_le_pcount _ (loopFree_putW i w) ℓ hℓ
  rw [pcount_putW] at ht
  refine ⟨ht.trans (Nat.mul_le_mul (by omega) (by omega)),?_⟩
  rw [lenBoundT_putW]
  intro j
  by_cases h : j = i <;> simp [Function.update, h, hw, hℓ]

private def literalTime (M : ℕ) := (M+1)*(2*(M+(M+1))+5)
private def moveTime (M : ℕ) := mvP.tbC * (M+1)^mvP.tbD
private def loadTime (M : ℕ) := literalTime M + atomTime M + moveTime M + atomTime M

private theorem initializerOp (o : InitOp) (M : ℕ) (h : o.cost ≤ M) :
    UBP o.program M (loadTime M) M := by
  cases o with
  | word dst w =>
    simp only [InitOp.cost] at h
    exact (put _ w M (by omega)).mono (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right ..))) le_rfl
  | copy dst src =>
    exact (ubp_prim0 (.copy (coreTape dst) (coreTape src)) rfl M).mono
      (by unfold loadTime atomTime; omega) le_rfl
  | read src dst n =>
    simp only [InitOp.cost] at h
    have a := put (323 : Fin 326) (List.replicate n false) M (by simp; omega)
    have b := ubp_prim0 (.copy (coreTape dst) 323) rfl M
    have c := stable_map mvP (by rfl) (readMap src dst) M
    have d := ubp_prim0 (.clear (323 : Fin 326)) rfl M
    exact (a.seq (b.seq (c.seq d))).mono (by unfold loadTime literalTime moveTime atomTime; omega) le_rfl

private theorem initializer (ops : List InitOp) (M : ℕ) (h : ∀ o ∈ ops, o.cost ≤ M) :
    UBP (initProgram ops) M (ops.length*loadTime M+atomTime M) M := by
  induction ops with
  | nil => simpa only [List.length_nil, zero_mul, zero_add, initProgram, atomTime] using ubp_prim0 (.copy (0 : Fin 326) 0) rfl M
  | cons o os ih =>
    apply ((initializerOp o M (h _ (by simp))).seq (ih (fun o ho => h o (by simp [ho])))).mono _ le_rfl
    simp [Nat.succ_mul]; omega

noncomputable def polynomial_initializer {D : ℕ → Dims}
    (hi : PolynomiallyBounded (fun n => ((encInitOps (D n)).map InitOp.cost).sum)) :
    FamilyRun (fun n => .prog (encInitP (D n))) := by
  intro m hm
  let M n := max (m n) (((encInitOps (D n)).map InitOp.cost).sum)
  have hM : PolynomiallyBounded M := hm.max hi
  refine ⟨fun n => 82*loadTime (M n)+atomTime (M n),M,?_,hM,?_⟩
  · unfold loadTime literalTime moveTime atomTime; exp_poly
  · intro n ℓ hℓ
    have h := initializer (encInitOps (D n)) (M n) (fun o ho => (initOp_cost_le_sum o _ ho).trans (le_max_right ..))
    rw [length_encInitOps] at h
    exact h ℓ (fun i => (hℓ i).trans (le_max_left ..))

/-- The literals in every one of the 22 rounds fit the same register budget. -/
private def roundTime {k} (p : Tape.Prog k) (M : ℕ) :=
  literalTime M + (literalTime M + (p.tbC * (M+1)^p.tbD + (atomTime M + atomTime M)))

private theorem round_bound {k l} (u : Fin k → Fin l) (a b : Fin k) (p : Tape.Prog k)
    (hp : p.NoGrow) (j M : ℕ) (hj : j ≤ 22) (hM : 2^22 ≤ M) :
    UBP (map u (.seq (putW a (List.replicate (2^j) false))
      (.seq (putW b (List.replicate (2^22-2^j) false)) (.seq p (.seq (clr a) (clr b)))))) M
      (roundTime p M) M := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  simp only [map_seq_enc, map_putW_enc]
  exact (put (u a) _ M (by simpa using h.trans hM)).seq
    ((put (u b) _ M (by simpa using (Nat.sub_le _ _).trans hM)).seq
    ((stable_map p hp u M).seq ((ubp_prim0 (.clear (u a)) rfl M).seq (ubp_prim0 (.clear (u b)) rfl M))))

private theorem helpers {k} (u : Fin 69 → Fin k) (n j r M : ℕ) (hj : j+r ≤ 22)
    (hM : 2^22 ≤ M) : UBP (map u (helperPairsP (dims n) j r)) M
      (r*roundTime hBlkP M + atomTime M) M := by
  induction r generalizing j with
  | zero =>
    simp only [helperPairsP, zero_mul, zero_add]
    exact ubp_prim0 (.copy (u 0) (u 0)) rfl M
  | succ r ih =>
    simp only [helperPairsP,map_seq_enc]
    have h := (round_bound u 5 6 hBlkP noGrow_hBlkP j M (by omega) hM).seq (ih (j+1) (by omega))
    rw [Nat.succ_mul, Nat.add_comm (r*_) _, Nat.add_assoc]
    exact h

private theorem autos {k} (u : Fin 85 → Fin k) (n j r M : ℕ) (hj : j+r ≤ 22)
    (hM : 2^22 ≤ M) : UBP (map u (autBlocksP (dims n) j r)) M
      (r*roundTime autBlkP M + atomTime M) M := by
  induction r generalizing j with
  | zero =>
    simp only [autBlocksP, zero_mul, zero_add]
    exact ubp_prim0 (.copy (u 0) (u 0)) rfl M
  | succ r ih =>
    simp only [autBlocksP,map_seq_enc]
    have h := (round_bound u 7 8 autBlkP noGrow_autBlkP j M (by omega) hM).seq (ih (j+1) (by omega))
    rw [Nat.succ_mul, Nat.add_comm (r*_) _, Nat.add_assoc]
    exact h

set_option maxRecDepth 60000
set_option maxHeartbeats 2000000
attribute [local irreducible] PolyCost

private theorem atom_degree {m : ℕ → ℕ} (h : PolyCost m 6) :
    PolyCost (fun n => atomTime (m n)) 6 :=
  ((PolyCost.const 2).mul (h.add (.const 1))).add (.const 3)

theorem initializer_degrees {D : ℕ → Dims}
    (hi : PolynomiallyBounded (fun n => ((encInitOps (D n)).map InitOp.cost).sum))
    (hsize : PolyCost (fun n => ((encInitOps (D n)).map InitOp.cost).sum) 6) :
    (polynomial_initializer hi).Degrees 6 12 6 := by
  intro m h hm
  let M n := max (m n) (((encInitOps (D n)).map InitOp.cost).sum)
  have hM : PolyCost M 6 := h.max hsize
  have cap := hM.add (PolyCost.const 1)
  have step := ((PolyCost.const 2).mul (hM.add cap)).add (.const 5)
  have lit : PolyCost (fun n => literalTime (M n)) 12 := cap.mul step
  have move : PolyCost (fun n => moveTime (M n)) 12 :=
    (PolyCost.const mvP.tbC).mul (cap.pow 2)
  have atom := atom_degree hM
  have load := ((lit.add atom).add move).add atom
  exact ⟨((PolyCost.const 82).mul load).add atom,hM⟩


private def loadedClock (M : ℕ) :=
  mrowP.tbC*(M+1)^mrowP.tbD + ((22*roundTime hBlkP M + atomTime M) +
    ((22*roundTime autBlkP M + atomTime M) + tailClock M))

private theorem fourPhases {k : ℕ} (p q r s : Tape.Prog k) (c : Fin k)
    {M A B C D : ℕ} (hp : UBP p M A M) (hq : UBP q M B M) (hr : UBP r M C M)
    (hpc : p.Preserves c) (hqc : q.Preserves c) (hrc : r.Preserves c)
    (hs : ∀ l, (∀ i, l i ≤ M) → l c ≤ 16 → Tape.Prog.timeBoundT s l ≤ D ∧ ∀ i, Tape.Prog.lenBoundT s l i ≤ M)
    (l : Fin k → ℕ) (hl : ∀ i, l i ≤ M) (hc : l c ≤ 16) :
    Tape.Prog.timeBoundT (.seq p (.seq q (.seq r s))) l ≤ A+(B+(C+D)) ∧
      ∀ i, Tape.Prog.lenBoundT (.seq p (.seq q (.seq r s))) l i ≤ M := by
  have a := hp l hl
  have b := hq _ a.2
  have d := hr _ b.2
  have hc' : Tape.Prog.lenBoundT r (Tape.Prog.lenBoundT q (Tape.Prog.lenBoundT p l)) c ≤ 16 := by
    rw [lenBoundT_of_preserves _ _ hrc,lenBoundT_of_preserves _ _ hqc,lenBoundT_of_preserves _ _ hpc]
    exact hc
  have e := hs _ d.2 hc'
  exact ⟨Nat.add_le_add a.1 (Nat.add_le_add b.1 (Nat.add_le_add d.1 e.1)),e.2⟩

private theorem loadedCoreBound (n M : ℕ) (hm : 2^22 ≤ M) (ℓ : Fin 326 → ℕ)
    (hℓ : ∀ i, ℓ i ≤ M) (hc : ℓ (coreTape (tailSlot 35)) ≤ 16) :
    Tape.Prog.timeBoundT (map coreTape (encCoreP (dims n))) ℓ ≤ loadedClock M ∧
      ∀ i, Tape.Prog.lenBoundT (map coreTape (encCoreP (dims n))) ℓ i ≤ M := by
  let p := map (coreTape ∘ bSlot) mrowP
  let q := map (coreTape ∘ helperSlot) (helperPairsP (dims n) 0 22)
  let r := map (coreTape ∘ autSlot) (autBlocksP (dims n) 0 22)
  let s := map (coreTape ∘ tailSlot) tailP
  let c := coreTape (tailSlot 35)
  have pc : p.Preserves c := preserves_map_of_not_mem (fun i he =>
    phaseSlot_separate (by decide) (by decide) (by decide) i (35 : Fin 104) (by decide) (coreTape_inj he)) _
  have qc : q.Preserves c := preserves_map_of_not_mem (fun i he =>
    phaseSlot_separate (by decide) (by decide) (by decide) i (35 : Fin 104) (by decide) (coreTape_inj he)) _
  have rc : r.Preserves c := preserves_map_of_not_mem (fun i he =>
    phaseSlot_separate (by decide) (by decide) (by decide) i (35 : Fin 104) (by decide) (coreTape_inj he)) _
  have aux := fourPhases p q r s c (stable_map mrowP noGrow_mrowP (coreTape ∘ bSlot) M)
    (helpers (coreTape ∘ helperSlot) n 0 22 M (by decide) hm)
    (autos (coreTape ∘ autSlot) n 0 22 M (by decide) hm)
    pc qc rc (D := tailClock M) (fun l hl hcnt =>
      ⟨tail_clock (coreTape ∘ tailSlot) (coreTape_inj.comp tailSlot_inj) hl hcnt,
        Sym.lenBoundT_le_const s (noGrow_tailP.map _) hl⟩) ℓ hℓ hc
  simpa only [p,q,r,s,loadedClock,encCoreP,map_seq_enc,map_map_enc,show (dims n).b = 22 from rfl] using aux

private theorem loadedClock_poly {m : ℕ → ℕ} (hm : PolynomiallyBounded m) :
    PolynomiallyBounded (fun n => loadedClock (m n)) := by
  have ht := tailClock_polynomial hm
  unfold loadedClock roundTime atomTime literalTime
  exp_poly

/-- Compose a loader with a phase whose numerical certificate uses the loader's exact counter. -/
private noncomputable def loadedRun {k} (p q : ℕ → Tape.Prog k)
    (ini : FamilyRun (fun n => .prog (p n))) (c : Fin k) (hcnt : ∀ n ℓ, Tape.Prog.lenBoundT (p n) ℓ c = 16)
    (hs : ∀ n M, 2^22 ≤ M → ∀ l, (∀ i, l i ≤ M) → l c ≤ 16 →
      Tape.Prog.timeBoundT (q n) l ≤ loadedClock M ∧ ∀ i, Tape.Prog.lenBoundT (q n) l i ≤ M) :
    FamilyRun (fun n => .prog (.seq (p n) (q n))) := by
  intro m hm
  let a := ini m hm
  let M n := max (a.output n) (2^22)
  have hM : PolynomiallyBounded M := a.output_poly.max (.const _)
  refine ⟨fun n => a.time n + loadedClock (M n),M,a.time_poly.add (loadedClock_poly hM),hM,?_⟩
  intro n l hl
  obtain ⟨i,j⟩ := a.sound n l hl
  have hh := hs n (M n) (le_max_right ..) (Tape.Prog.lenBoundT (p n) l)
    (fun t => (j t).trans (le_max_left ..)) (hcnt n l).le
  exact ⟨Nat.add_le_add i hh.1,hh.2⟩

private noncomputable def uniform_core :
    FamilyRun (fun n => .prog (.seq (encInitP (dims n)) (map coreTape (encCoreP (dims n))))) :=
  loadedRun (fun n => encInitP (dims n)) (fun n => map coreTape (encCoreP (dims n)))
    (polynomial_initializer polynomial_enc_init) (coreTape (tailSlot 35))
    (fun n => lenBoundT_encInitP_count (dims n)) loadedCoreBound

private noncomputable def loadedProgram (n : ℕ) :=
  Tape.Prog.seq (encInitP (dims n)) (map coreTape (encCoreP (dims n)))

/-- Charge the clock on the actual initialized registers; the uniform estimate bounds its growth. -/
noncomputable def initialized_core : FamilyRun (fun n => .prog (loadedProgram n)) := by
  intro m hm
  let old := uniform_core m hm
  let time n := Tape.Prog.timeBoundT (loadedProgram n) (fun _ => m n)
  refine ⟨time,old.output,old.time_poly.mono_of_le (fun n => (old.sound n _ le_rfl).1),
    old.output_poly,fun n l hl => ⟨Tape.Prog.timeBoundT_mono _ hl,(old.sound n l hl).2⟩⟩

theorem initialized_core_degrees : initialized_core.Degrees 6 18 6 := by
  intro m h hm
  obtain ⟨ht,hl⟩ := initializer_degrees polynomial_enc_init initializer_length_degree h hm
  let ini := polynomial_initializer polynomial_enc_init m hm
  let M n := max (ini.output n) (2^22)
  have bound : PolyCost M 6 := hl.max (.const _)
  let l (n : ℕ) : Fin 326 → ℕ := fun _ => m n
  have core := EncDegree.loaded_clock h l (fun _ _ => le_rfl)
  refine ⟨(ht.add core).mono (fun n => ?_),bound⟩
  exact Nat.add_le_add (ini.sound n (l n) le_rfl).1 le_rfl

end AdvancedEncryption.ExpLUT.Asymptotic
