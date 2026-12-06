import PE.Impl.ExpLUT.Asymptotic.DecTemplateDegree
import PE.Impl.ExpLUT.Prog.DecTightFront

/-! Register-specific tape lengths at entry to the compiled decryption code. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.DecDegree
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Tape.RingVM
open Prog Prog.DecM Prog.DecT Prog.DecConf Prog.DecTight

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def parseFrontTime (L : ℕ) := Tape.Prog.unfrT L + (Tape.Prog.unfrT (2*L) +
  (Tape.Prog.unfrT (2*(2*L)) + (Tape.Prog.unfrT (2*(2*(2*L))) + (2*(2*(2*(2*(2*L)))+1)+3))))
def testFrontTime (M : ℕ) := (12*predLen+6*M+120)*(2*M+5)
def templateTime (M : ℕ) := 70*(2*M+1)*(4*M+12) + (2*(M+1)+3)
def constantsTime (M c : ℕ) := ((2*(M+1)+3)+(c*(4*M+9)+2))+((2*(M+1)+3)+(2*(M+2)+3))

theorem parse_bounds (L : ℕ) : VB parseX (dtPsh L) (parseFrontTime L) (dtPsh (16*L)) := by
  rw [show 16*L = 2*(2*(2*(2*L))) by ring]
  exact (fu_unfrX 253 _ (by decide) _).seq ((fu_unfrX 123 _ (by decide) _).seq
    ((fu_unfrX 120 _ (by decide) _).seq ((fu_unfrX 124 _ (by decide) _).seq (fu_clr _))))

theorem test_bounds (M : ℕ) (hp : predLen ≤ M) (hm : 1 ≤ M) :
    VB lenX (dtPsh M) (testFrontTime M) (dtPsh M) :=
  vbU_frame _ (fun l h => Tape.Prog.lenEqP_bounds predLen hp hm l h)
    (fun _ => dtPsh_le ..)
    (fun j => by
      apply (dtPsh_tape _ _ ?_).ge
      fin_cases j <;> simp [lenMap])
    le_rfl

def registers (C n : ℕ) (r : Fin 200) := C*(n+1)^registerDegree r

theorem regs_le (C n : ℕ) (r : Fin 200) : registers C n r ≤ C*(n+1)^6 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (max_register_degree r))

private theorem data_grade (r : Fin 200) (h : r.val = 73 ∨ r.val = 76 ∨ r.val = 77) :
    registerDegree r = 6 := by
  exact (show ∀ i : Fin 200, i.val = 73 ∨ i.val = 76 ∨ i.val = 77 → registerDegree i = 6 by decide +kernel) r h

private theorem parsed_regs (C n : ℕ) : dtRp (C*(n+1)^6) ≤ registers C n := by
  intro r
  unfold dtRp registers
  split_ifs with h
  · rw [data_grade r h]
  · exact Nat.zero_le _

def front (M N K d : ℕ) (R : Fin 200 → ℕ) := dtFv 0 M K N (N*K) d R

theorem templates (D : Dims) (C n : ℕ) (M : ℕ)
    (hm : M = C*(n+1)^6) (hk : D.K ≤ M) (hn : D.N ≤ M) (hw : D.N*D.K ≤ M)
    (ht : ∀ p ∈ tmplList D, p.2 ≤ C*(n+1)^physicalDegree p.1) :
    VB (tmplsP 250 (tmplList D)) (dtPsh M) (templateTime M)
      (front M D.N D.K 0 (registers C n)) := by
  let L := front M D.N D.K 0 (registers C n)
  have hL : ∀ t, L t ≤ M := dtFv_le (Nat.zero_le _) le_rfl hk hn hw (Nat.zero_le _) (fun i => hm ▸ regs_le C n i)
  have hr : dtPsh M ≤ L := dtFv_mono le_rfl le_rfl (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) le_rfl (hm ▸ parsed_regs C n)
  have hbound : ∀ p ∈ tmplList D, p.1 ≠ 250 ∧ p.2 ≤ L p.1 := by
    rw [tmplList_eq]
    simp only [List.forall_mem_cons]
    refine ⟨⟨by decide,le_rfl⟩,⟨by decide,le_rfl⟩,⟨by decide,le_rfl⟩,?_⟩
    intro p hp
    have hmem : p.1 ∈ tmplTapes.drop 3 := by
      rw [← tmplList_fst D, ← List.map_drop]; exact List.mem_map_of_mem hp
    have ⟨h47,h250⟩ := tmplTapes_drop _ hmem
    have hrange : p.1.val < 247 := by
      have all : ∀ t ∈ tmplTapes, t.val < 247 := by decide +kernel
      exact all _ (List.mem_of_mem_drop hmem)
    refine ⟨h250,?_⟩
    let r : Fin 200 := ⟨p.1.val-47,by omega⟩
    have e : p.1 = tR r := Fin.ext (show p.1.val = 47+(p.1.val-47) by omega)
    have hb := ht _ (List.mem_of_mem_drop hp)
    change p.2 ≤ dtFv _ _ _ _ _ _ _ p.1
    rw [e,dtFv_reg]
    simpa only [e,reg_degree,registers] using hb
  have h := vb_tmplsT M hL (dtFv_high 250 (by decide)) (tmplList D) _ hr hbound
  apply h.mono le_rfl _ le_rfl
  have bnd (l : List (Fin 256 × ℕ)) : (l.map (fun p => 2*L p.1+1)).sum ≤ l.length*(2*M+1) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.succ_mul l.length (2*M+1)]
      simpa only [Nat.add_comm (l.length * _) _] using Nat.add_le_add
        (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (hL a.1))) ih
  unfold templateTime
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  simpa only [length_tmplList] using bnd (tmplList D)


/-- The fixed prologue writes the all-ones word and appends one cell to two registers. -/
theorem constants (M N K : ℕ) (R : Fin 200 → ℕ) (hk : K ≤ M) (hn : N ≤ M)
    (hw : N*K ≤ M) (hr : ∀ i, R i ≤ M) :
    VB (.prog DecM.constP) (front M N K 0 R) (constantsTime M (N*K))
      (front M N K (N*K) (fun i => R i + 2)) := by
  let a := front M N K 0 R
  let b := front M N K (N*K) R
  have ha : ∀ t, a t ≤ M := dtFv_le (by omega) le_rfl hk hn hw (by omega) hr
  have hb : ∀ t, b t ≤ M := dtFv_le (by omega) le_rfl hk hn hw hw hr
  have h1 : VB (.prog (Tape.Prog.forN 250 42 (.prim (.snoc 43 true)))) a
      ((2*(M+1)+3)+(N*K*(4*M+9)+2)) b := by
    apply vb_forN43T a b M (N*K) ha dtFv42.le dtFv43 hw
    · intro i _ _
      exact dtFv_mono le_rfl le_rfl le_rfl le_rfl le_rfl (Nat.zero_le _) le_rfl i
    · exact dtFv43.ge
    · exact hw.trans_eq (dtFv_high 250 (by decide)).symm
  let c := front M N K (N*K) (fun i => R i+1)
  have h2 : VB (.prog (.prim (.cons (tR 3) true))) b (2*(M+1)+3) c :=
    vbU_prim _ hb fun t => by
      simp only [Prim.lenT,Function.update_apply]
      split_ifs with h
      · subst t; simp [b,c,front,dtFv_reg]
      · exact dtFv_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (fun i => Nat.le_succ _) t
  have hc : ∀ t, c t ≤ M+1 := dtFv_le (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (fun i => Nat.succ_le_succ (hr i))
  have h3 : VB (.prog (.prim (.snoc (tR 75) true))) c (2*(M+2)+3)
      (front M N K (N*K) (fun i => R i+2)) :=
    vbU_prim _ hc fun t => by
      simp only [Prim.lenT,Function.update_apply]
      split_ifs with h
      · subst t; simp [c,front,dtFv_reg]
      · exact dtFv_mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (fun i => Nat.le_succ _) t
  exact vb_progSeqT h1 (vb_progSeqT h2 h3)


noncomputable def layoutClock (n C N K : ℕ) :=
  let U := (C+2)*(n+1)^6
  let R := registers (C+2) n
  copyClock U N K R decCode R

theorem vm_bounds (n C N K : ℕ) (hw : N*K ≤ (C+2)*(n+1)^3)
    (hk : K ≤ (C+2)*(n+1)^6) (hn : N ≤ (C+2)*(n+1)^6) :
    VB (.frame vmE (compile decCode))
      (front (C*(n+1)^6) N K (N*K) (fun i => registers C n i+2))
      (layoutClock n C N K) (fun _ => (C+2)*(n+1)^6) := by
  let U := (C+2)*(n+1)^6
  let R := registers (C+2) n
  have hNK : N*K ≤ U := hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 6)))
  have hr (i : Fin 200) : registers C n i+2 ≤ R i := by
    dsimp [R,registers]; rw [Nat.add_mul]
    have hp := Nat.one_le_pow (registerDegree i) (n+1) (by omega)
    omega
  have entry := dtFv_mono (Z := 0) (M := C*(n+1)^6) (a := K) (b := N) (c := N*K)
    (d := N*K) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hr
  have times := compile_time U N K R hNK hk hn decCode (dec_closed n (C+2) N K hw)
  have vb : VB (compile decCode) (encB U N K R) (layoutClock n C N K) (encB U N K R) :=
    fun l hl => ⟨copyClock_sound U N K R hNK hk hn decCode (dec_closed n (C+2) N K hw) R l hl
      (fun i => by simpa only [encB_tWd] using hl (tWd i)), ((XProg.lenBoundT_mono _ hl).trans times.2)⟩
  let before := front (C*(n+1)^6) N K (N*K) (fun i => registers C n i+2)
  have allR := regs_le (C+2) n
  have e : (fun j => before (vmE j)) ≤ encB U N K R := fun j =>
    (entry (vmE j)).trans (dtFv_vmE_le _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) le_rfl le_rfl le_rfl le_rfl j)
  have hM : C*(n+1)^6 ≤ U := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have old : ∀ t, before t ≤ U := dtFv_le (Nat.zero_le _) hM hk hn hNK hNK (fun i => (hr i).trans (allR i))
  apply (VB.frame vmE (vb.mono e le_rfl le_rfl)).mono le_rfl le_rfl
  intro t
  rcases embedF_cases vmE before (encB U N K R) t with ⟨_,e⟩ | ⟨j,_,e⟩
  · exact e.trans_le (old t)
  · exact e.trans_le ((le_supB _ j).trans ((Flow.supB_encB_le U N K R U hNK hk hn allR).trans (max_self _).le))


def outTime (U : ℕ) := (2*(U+1)+3)+((2*(U+1)+3)+(2*(U+1+1)+3))
def rejectTime (M : ℕ) := (2*(M+1)+3)+((2*(M+1+1)+3)+(2*(M+1+1+1)+3))
def chargedClock (L M U W V : ℕ) :=
  (2*L+2)+(parseFrontTime L+(testFrontTime M+
    (max (templateTime M+(constantsTime M W+(V+outTime U))) (rejectTime M)+1)))+(2*(U+3)+2)

theorem charged_le (n C : ℕ) (D : Dims) (L : ℕ) (hL : L = decInputLength D predLen)
    (M U : ℕ) (hm : M = C*(n+1)^6) (hu : U = (C+2)*(n+1)^6)
    (hparse : 16*L ≤ M) (hpred : predLen ≤ M) (hpos : 1 ≤ M)
    (hk : D.K ≤ M) (hn : D.N ≤ M) (hw : D.N*D.K ≤ C*(n+1)^3)
    (ht : ∀ p ∈ tmplList D, p.2 ≤ C*(n+1)^physicalDegree p.1) :
    (decMP D predLen).time ≤ chargedClock L M U (D.N*D.K) (layoutClock n C D.N D.K) := by
  have mm : M ≤ U := by rw [hm,hu]; exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have hwM : D.N*D.K ≤ M := by
    rw [hm]; exact hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 6)))
  have vm := vm_bounds n C D.N D.K (hw.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))
    (hu ▸ hk.trans mm) (hu ▸ hn.trans mm)
  rw [← hm,← hu] at vm
  have tm := templates D C n M hm hk hn hwM ht
  have cst := constants M D.N D.K (registers C n) hk hn hwM (hm ▸ regs_le C n)
  have out : VB (.prog DecM.outP) (fun _ => U) (outTime U) (fun _ => U+3) := fun l hl => by
    have h := ((Tape.Prog.ubp_prim0 (.copy (0 : Fin 256) (tR 179)) rfl U).seq
      ((Tape.Prog.ubp_prim (.cons 0 true) U).seq (Tape.Prog.ubp_prim (.snoc 0 false) (U+1)))) l hl
    exact ⟨h.1,fun i => (h.2 i).trans (show U+1+1 ≤ U+3 by omega)⟩
  have inv : VB (.prog invP) (dtPsh M) (rejectTime M) (fun _ => U+3) := fun l hl => by
    have h := ((Tape.Prog.ubp_prim (.snoc (0 : Fin 256) true) M).seq
      ((Tape.Prog.ubp_prim (.snoc 0 false) (M+1)).seq (Tape.Prog.ubp_prim (.snoc 0 false) (M+2)))) l
        (fun i => (hl i).trans (dtPsh_le M i))
    exact ⟨h.1,fun i => (h.2 i).trans (show M+1+1+1 ≤ U+3 by omega)⟩
  have parsed := (parse_bounds L).mono le_rfl le_rfl (dtPsh_mono hparse)
  have v := tm.seq (cst.seq (vm.seq out))
  have whole := parsed.seq ((test_bounds M hpred hpos).seq (vb_ifBitD (i := 249) v inv))
  have hb := whole (Tape.Prog.inputBound 255 L) (by
    intro t
    by_cases he : t = 255
    · subst t; simp [Tape.Prog.inputBound,dtPsh,dtFv]
    · simp [Tape.Prog.inputBound,Function.update_of_ne he])
  rw [time_decMP, ← hL]
  unfold XProg.totalTimeT chargedClock
  exact Nat.add_le_add (Nat.add_le_add_left hb.1 _) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hb.2 0)) 2)

end AdvancedEncryption.ExpLUT.Asymptotic.DecDegree
