import SigabaNeoStd.Machines.Prog.TableCost
import SigabaNeoStd.Machines.Prog.PolynomialWitness
import PE.Impl.ExpLUT.Asymptotic.FamilyPolynomial
import PE.Impl.ExpLUT.Asymptotic.DecFrontLayout
import PE.Impl.ExpLUT.Prog.DecTimeConf

/-! # Tape, state and clock bounds of decryption along the ExpLUT family -/

namespace AdvancedEncryption.ExpLUT.Asymptotic

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Tape.RingVM Cslib
open Prog Prog.DecM Prog.DecT Prog.DecConf

private def templateCap (D : Dims) :=
  2^31 * (D.b+1) * (D.N+1) * (D.K+1) * ((D.mb+1) + (D.K+1)^3)

private theorem template_le (D : Dims) : ∀ t ∈ tmplList D, t.2 ≤ templateCap D := by
  have hκ (t) : κD D t ≤ 2*D.N := (Nat.mod_lt _ (Nat.mul_pos (by decide) D.N_pos)).le
  have hρ (t) : ρD D.N t ≤ 2*D.N := Nat.sub_le _ _
  have hN : 2*D.N ≤ templateCap D := by unfold templateCap; ring_nf; omega
  simp only [tmplList, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
    List.mem_range, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨⟨?_, fun t _ => (hκ t).trans hN⟩, fun t _ => (hρ t).trans hN⟩
  simp only [dmBC_eq, dmJ_eq, dmJC_eq, dmlen_col, dmDig_eq, dmPos_eq, dmB_eq, len_fin2, famMLen]
  unfold templateCap
  generalize D.N = N
  generalize D.K = K
  generalize D.mb = mb
  generalize D.b = b
  ring_nf
  repeat' constructor <;> omega

@[fun_prop] private theorem poly_template : PolynomiallyBounded (fun n => templateCap (dims n)) := by
  unfold templateCap
  simp_rw [show ∀ n, (dims n).b = 22 from fun _ => rfl]
  exp_poly

private def decFields (N K mb b : ℕ) : ℕ :=
  (2*pwW.length+1) + (2*(
    (2*((mb+K)*(N*K)) + ((b*2)*(2*((2*K)*(N*K))) +
    (16*((2*K)*(N*K)) + (2*((2*K)*(N*K)) +
    (16*((2*(2*K)*K)*(2*((2*K)*(N*K)))) +
    (b*((2*(2*K)*K)*(2*((2*K)*(N*K)))) + 2*(N*K))))))) +
    (2^b*(mb+K) + (2^b*(b*2*(2*K))+2*K))*(N*K))+1) +
    (2*predLen+1) + (2*((mb+K)*(N*K) + ((b*2)*((2*K)*(N*K)) +
    (b*((2*(2*K)*K)*((2*K)*(N*K))) + (16*((2*K)*(N*K)) +
    (16*((2*(2*K)*K)*((2*K)*(N*K))) + ((2*K)*(N*K) + N*K))))))+1)

private theorem input_eq (D : Dims) :
    decInputLength D predLen = decFields D.N D.K D.mb D.b := by
  unfold decInputLength decFields
  rw [dtSk_len D, dtCt_len D, dtKcol_len D]
  simp only [dmBC_eq, dmJ_eq, dmlen_col, dmDig_eq, dmPos_eq, dmB_eq, len_fin2]

private theorem poly_input : PolynomiallyBounded (fun n => decInputLength (dims n) predLen) := by
  simp_rw [input_eq]
  unfold decFields
  simp_rw [show ∀ n, (dims n).b = 22 from fun _ => rfl]
  exp_poly

private def tapeCap (D : Dims) := 16 * (decInputLength D predLen + predLen + templateCap D + D.N * D.K + D.N + D.K + 1)

@[fun_prop] private theorem poly_tape : PolynomiallyBounded (fun n => tapeCap (dims n)) := by
  unfold tapeCap
  have ht := poly_template
  have hi := poly_input
  exp_poly

private theorem templateRest (D : Dims) (M : ℕ) (hM : templateCap D ≤ M) :
    ∀ p ∈ (tmplList D).drop 3, 47 ≤ p.1.val ∧ p.1 ≠ 250 ∧ p.2 ≤ M := by
  intro p hp
  have ht : p.1 ∈ tmplTapes.drop 3 := by
    rw [← tmplList_fst D, ← List.map_drop]; exact List.mem_map_of_mem hp
  exact ⟨(tmplTapes_drop _ ht).1, (tmplTapes_drop _ ht).2, (template_le D _ (List.mem_of_mem_drop hp)).trans hM⟩
private theorem dtv_templates (D : Dims) (M : ℕ) (hM : templateCap D ≤ M)
    (hM16 : D.K ≤ M) (hM24 : D.N ≤ M) (hM40 : D.N * D.K ≤ M) :
    VB (tmplsP 250 (tmplList D)) (dtv M 0 0 0 0) (70 * ((2 * M + 1) * (4 * M + 12)) + 2 * M + 5)
      (dtv M D.K D.N (D.N * D.K) 0) := by
  rw [tmplList_eq]
  have hlen : ((tmplList D).drop 3).length = 67 := by
    rw [List.length_drop, length_tmplList]
  have hr := dtv_tmpls hM16 hM24 hM40 (Nat.zero_le M) _ (templateRest D M hM)
  rw [hlen] at hr
  have n40 := (VB.natP (t := (40 : Fin 256)) (c := (250 : Fin 256)) (by decide) D.K
    (dtv_le (M := M) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)) hM16).mono
    le_rfl le_rfl (natB_dtv 40 D.K M 0 0 0 0 D.K 0 0 0 hM16
      (fun i h1 _ => by simp only [dtv]; split_ifs <;> simp_all [Fin.ext_iff])
      (by simp [dtv]) (by simp [dtv]) (by decide))
  have n41 := (VB.natP (t := (41 : Fin 256)) (c := (250 : Fin 256)) (by decide) D.N
    (dtv_le (M := M) hM16 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)) hM24).mono
    le_rfl le_rfl (natB_dtv 41 D.N M D.K 0 0 0 D.K D.N 0 0 hM24
      (fun i h1 _ => by simp only [dtv]; split_ifs <;> simp_all [Fin.ext_iff])
      (by simp [dtv]) (by simp [dtv]) (by decide))
  have n42 := (VB.natP (t := (42 : Fin 256)) (c := (250 : Fin 256)) (by decide) (D.N * D.K)
    (dtv_le (M := M) hM16 hM24 (Nat.zero_le _) (Nat.zero_le _)) hM40).mono
    le_rfl le_rfl (natB_dtv 42 (D.N * D.K) M D.K D.N 0 0 D.K D.N
      (D.N * D.K) 0 hM40
      (fun i h1 _ => by simp only [dtv]; split_ifs <;> simp_all [Fin.ext_iff])
      (by simp [dtv]) (by simp [dtv]) (by decide))
  refine (n40.seq (n41.seq (n42.seq hr))).mono le_rfl ?_ le_rfl
  have a1 : (2 * D.K + 1) * (4 * M + 12) ≤ (2 * M + 1) * (4 * M + 12) :=
    Nat.mul_le_mul_right _ (by omega)
  have a2 : (2 * D.N + 1) * (4 * M + 12) ≤ (2 * M + 1) * (4 * M + 12) :=
    Nat.mul_le_mul_right _ (by omega)
  have a3 : (2 * (D.N * D.K) + 1) * (4 * M + 12) ≤ (2 * M + 1) * (4 * M + 12) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

private theorem dtv_vmE_gen (M N K : ℕ) (j : Fin 247) :
    dtv M K N (N*K) (N*K) (vmE j) =
      encB M N K (fun _ => M) j := by
  have := j.isLt
  unfold dtv encB
  rw [show (vmE j).val = j.val from rfl]
  rcases (show j.val < 40 ∨ j.val = 40 ∨ j.val = 41 ∨ j.val = 42 ∨ j.val = 43 ∨
    (44 ≤ j.val ∧ j.val ≤ 46) ∨ 47 ≤ j.val by omega) with h | h | h | h | h | h | h <;>
  simp (disch := omega) only [_root_.if_pos, _root_.if_neg, _root_.dif_pos, _root_.dif_neg]

private theorem decVM (M N K : ℕ) (hNK : N*K ≤ M) (hK : K ≤ M) (hN : N ≤ M) :
 VB (.frame vmE (compile decCode))
    (dtv M K N (N*K) (N*K)) (vmTime M N K (fun _ => M) (instrTime M N K (fun _ => M)) decCode)
    (dtv M K N (N*K) (N*K)) := by
  have times := compile_time M N K (fun _ => M) hNK hK hN decCode (duClosed M N K M hNK le_rfl decCode)
  have hE : (fun j => dtv M K N (N*K) (N*K) (vmE j)) ≤
      encB M N K (fun _ => M) := fun j => (dtv_vmE_gen M N K j).le
  have hv : VB (compile decCode) (encB M N K (fun _ => M)) (vmTime M N K (fun _ => M) (instrTime M N K (fun _ => M)) decCode)
      (encB M N K (fun _ => M)) := fun ℓ hℓ =>
    ⟨((XProg.timeBoundT_mono _) hℓ).trans times.1,
      ((XProg.lenBoundT_mono _) hℓ).trans times.2⟩
  refine (VB.frame vmE (hv.mono hE le_rfl le_rfl)).mono le_rfl le_rfl fun t => ?_
  rcases embedF_cases vmE (dtv M K N (N*K) (N*K))
    (encB M N K (fun _ => M)) t with ⟨-, h1⟩ | ⟨i, rfl, h1⟩
  · rw [h1]
  · rw [h1]; exact (dtv_vmE_gen M N K i).ge


private def parseTime (L : ℕ) := Tape.Prog.unfrT L + (Tape.Prog.unfrT (2*L) + (Tape.Prog.unfrT (4*L) +
  (Tape.Prog.unfrT (8*L) + (2*(16*L+1)+3))))

private def testTime (M : ℕ) := (12*predLen+6*M+120) * (2*M+5)
private def invalidTime (M : ℕ) := (2*(M+1)+3) + ((2*(M+1+1)+3)+(2*(M+1+1+1)+3))
private def validTime (M NK V : ℕ) :=
  (70*((2*M+1)*(4*M+12))+2*M+5) +
    (((2*(M+1)+3) + (NK*(4*M+9)+2) + ((2*(M+1)+3)+(2*(M+1+1)+3))) +
      (V + ((2*(M+2+1)+3) + ((2*(M+2+1)+3)+(2*(M+2+1+1)+3)))))

private noncomputable def vmClock (D : Dims) :=
  vmTime (tapeCap D+2) D.N D.K (fun _ => tapeCap D+2)
    (instrTime (tapeCap D+2) D.N D.K (fun _ => tapeCap D+2)) decCode

private def totalClock (L M NK V : ℕ) :=
  (2*L+2) + (parseTime L + (testTime M + (max (validTime M NK V) (invalidTime M) + 1))) +
    (2*(M+4)+2)

private theorem clock_le (D : Dims) :
    (decMP D predLen).time ≤ totalClock (decInputLength D predLen) (tapeCap D) (D.N*D.K) (vmClock D) := by
  let L := decInputLength D predLen
  let M := tapeCap D
  have hL : 16*L ≤ M := by dsimp [L,M,tapeCap]; omega
  have ht : templateCap D ≤ M := by dsimp [M,tapeCap]; omega
  have hK : D.K ≤ M := by dsimp [M,tapeCap]; omega
  have hN : D.N ≤ M := by dsimp [M,tapeCap]; omega
  have hNK : D.N*D.K ≤ M := by dsimp [M,tapeCap]; omega
  have hp : VB parseX (dtv L 0 0 0 0) (parseTime L) (dtv M 0 0 0 0) := by
    apply (dtv_parseX L).mono le_rfl _ (dtv_mono (by omega) le_rfl le_rfl le_rfl le_rfl)
    unfold parseTime
    simp only [← Nat.mul_assoc]
    exact le_rfl
  have hl := dtv_lenX M (by dsimp [M,tapeCap]; omega) (by dsimp [M,tapeCap]; omega)
  have tm := dtv_templates D M ht hK hN hNK
  have cst := dtv_constP M D.K D.N (D.N*D.K) hNK hK hN
  have vm := decVM (M+2) D.N D.K (by omega) (by omega) (by omega)
  have out := dtv_outP (M+2) D.K D.N (D.N*D.K) (D.N*D.K) (by omega) (by omega) (by omega) (by omega)
  have hvalid : VB (validP D) (dtv M 0 0 0 0) (validTime M (D.N*D.K) (vmClock D))
      (dtv (M+4) D.K D.N (D.N*D.K) (D.N*D.K)) := tm.seq (cst.seq (vm.seq out))
  have hinv := (dtv_invP M).mono le_rfl le_rfl
    (dtv_mono (M' := M+4) (a' := D.K) (b' := D.N) (c' := D.N*D.K) (d' := D.N*D.K)
      (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
  have hc : VB (decProgram D) (dtv L 0 0 0 0)
      (parseTime L + (testTime M + (max (validTime M (D.N*D.K) (vmClock D)) (invalidTime M)+1)))
      (dtv (M+4) D.K D.N (D.N*D.K) (D.N*D.K)) := hp.seq (hl.seq (vb_ifBitD hvalid hinv))
  have hb := hc (Tape.Prog.inputBound (255 : Fin 256) L) (by
    intro t
    by_cases h : t = 255
    · subst t; simp [Tape.Prog.inputBound, dtv]
    · simp [Tape.Prog.inputBound, Function.update_of_ne h])
  have h₀ := hb.2 0
  change lenBoundT (decProgram D) (Tape.Prog.inputBound 255 L) 0 ≤ M+4 at h₀
  rw [time_decMP]
  change _ ≤ totalClock L M (D.N*D.K) (vmClock D)
  unfold XProg.totalTimeT totalClock
  exact Nat.add_le_add (Nat.add_le_add_left hb.1 _) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h₀) 2)

private theorem dims_le (n : ℕ) : (dims n).N * (dims n).K ≤ tapeCap (dims n)+2 ∧
    (dims n).K ≤ tapeCap (dims n)+2 ∧ (dims n).N ≤ tapeCap (dims n)+2 := by unfold tapeCap; omega

@[fun_prop] private theorem poly_vm : PolynomiallyBounded (fun n => vmClock (dims n)) :=
  polynomial_ring_vm polynomial_degree polynomial_modulusBits (poly_tape.add (.const 2))
    (fun n => (dims_le n).1) (fun n => (dims_le n).2.2) (fun n => (dims_le n).2.1) decCode

theorem polynomial_decryption_time : PolynomiallyBounded (fun n => (decMP (dims n) predLen).time) := by
  apply PolynomiallyBounded.mono_of_le _ (fun n => clock_le (dims n))
  unfold totalClock validTime invalidTime testTime parseTime Tape.Prog.unfrT
  have ht := poly_tape
  have hi := poly_input
  have hv := poly_vm
  exp_poly

private theorem polynomial_dec_size : PolynomiallyBounded (fun n => (decProgram (dims n)).size + 4) := by
  let c := (4*Tape.Prog.unfrP.size+(Tape.Prog.clr (253 : Fin 256)).size) +
    ((Tape.Prog.lenEqP predLen).size + (DecM.constP.size + (compile decCode).size + DecM.outP.size + DecM.invP.size)) + 5
  apply PolynomiallyBounded.mono_of_le (g := fun n => c + 70*(195*templateCap (dims n)+36)+36)
  · have ht := poly_template
    exp_poly
  · intro n
    have ht := size_tmplsP 250 (templateCap (dims n)) (tmplList (dims n)) fun p hp =>
      (template_le _ p hp).trans_lt Nat.lt_two_pow_self
    rw [length_tmplList] at ht
    change (decProgram (dims n)).size + 4 ≤ c + 70 * (195 * templateCap (dims n) + 36) + 36
    rw [size_decProgram_eq (dims n)]
    dsimp only [c]
    omega

theorem polynomial_decryption_cost : PolynomiallyBounded (fun n => (decMP (dims n) predLen).cost) := by
  apply polynomial_decryption_time.add
  apply PolynomiallyBounded.mono_of_le (g := fun n => let b := (decProgram (dims n)).size+4
    6*b*3^256*(4+4*256+b))
  · dsimp only
    have hs := polynomial_dec_size
    exp_poly
  · intro n
    dsimp only
    rw [descLen_decMP_eq (dims n) predLen]
    exact descLen_arith le_rfl

private theorem ring_degree : PolyCost (fun n => (dims n).N) 2 := ⟨2^24,ring_degree_upper⟩
private theorem width_degree : PolyCost (fun n => (dims n).K) 1 :=
  ⟨65536,fun n => by change 65536*(n+1) ≤ _; simp⟩

set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

private theorem columns_degree : PolyCost (fun n => (dims n).mb) 3 := by
  have u : PolyCost (fun n : ℕ => n+1) 1 := ⟨1,by simp⟩
  exact ((PolyCost.const 3).mul (ring_degree.mul width_degree)).add ((PolyCost.const 408).mul u)

attribute [local irreducible] PolyCost

local macro "dec_arith" : tactic => `(tactic| repeat' first
  | with_reducible assumption
  | with_reducible exact PolyCost.const _
  | with_reducible apply PolyCost.add
  | with_reducible apply PolyCost.mul
  | with_reducible apply PolyCost.max
  | with_reducible apply PolyCost.pow)

private theorem fields_degree {N K mb : ℕ → ℕ} (hN : PolyCost N 2) (hK : PolyCost K 1)
    (hm : PolyCost mb 3) : PolyCost (fun n => decFields (N n) (K n) (mb n) 22) 6 := by
  unfold decFields
  apply PolyCost.weaken
  · dec_arith
  · decide

private theorem input_degree : PolyCost (fun n => decInputLength (dims n) predLen) 6 := by
  simp_rw [input_eq]
  exact fields_degree ring_degree width_degree columns_degree

private theorem tape_degree : PolyCost (fun n => tapeCap (dims n)) 6 := by
  have hi := input_degree
  have hN := ring_degree
  have hK := width_degree
  have hm := columns_degree
  unfold tapeCap templateCap
  simp_rw [show ∀ n, (dims n).b = 22 from fun _ => rfl]
  apply PolyCost.weaken
  · dec_arith
  · decide

private theorem monomial (C d : ℕ) : PolyCost (fun n => C*(n+1)^d) d := by
  unfold PolyCost
  exact ⟨C,fun _ => le_rfl⟩

private theorem layout_time_degree : PolyCost (fun n => (decMP (dims n) predLen).time) 17 := by
  obtain ⟨A,hA⟩ := DecDegree.template_coefficient
  have bt := tape_degree
  unfold PolyCost at bt
  obtain ⟨B,hB⟩ := bt
  have wt := ring_degree.mul width_degree
  unfold PolyCost at wt
  obtain ⟨W,hW⟩ := wt
  let C := A+B+W+1
  let M n := C*(n+1)^6
  let U n := (C+2)*(n+1)^6
  let R n := DecDegree.registers (C+2) n
  have hcap n : tapeCap (dims n) ≤ M n :=
    (hB n).trans (Nat.mul_le_mul_right _ (by dsimp [C]; omega))
  have hNK n : (dims n).N*(dims n).K ≤ C*(n+1)^3 :=
    (hW n).trans (Nat.mul_le_mul_right _ (by dsimp [C]; omega))
  have size_bounds n : 16*decInputLength (dims n) predLen ≤ M n ∧ predLen ≤ M n ∧
      1 ≤ M n ∧ (dims n).K ≤ M n ∧ (dims n).N ≤ M n ∧ (dims n).N*(dims n).K ≤ M n := by
    have h := hcap n
    unfold tapeCap at h
    omega
  have hMU n : M n ≤ U n := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have hu := monomial (C+2) 6
  have hs : PolyCost (fun n => supB (encB (U n) (dims n).N (dims n).K (R n))) 6 := by
    apply hu.mono
    intro n
    obtain ⟨_,_,_,hk,hn,hw⟩ := size_bounds n
    exact (Flow.supB_encB_le _ _ _ _ _ (hw.trans (hMU n)) (hk.trans (hMU n)) (hn.trans (hMU n))
      (DecDegree.regs_le _ _)).trans (max_self _).le
  have hv : PolyCost (fun n => DecDegree.layoutClock n C (dims n).N (dims n).K) 17 :=
    (DecDegree.copyClock_degree (M := U) (R := R) (g := DecDegree.registerDegree) hu ring_degree width_degree
      (fun i => monomial _ _) DecDegree.max_register_degree hs decCode R DecDegree.registerDegree (fun i => monomial _ _)).weaken DecDegree.register_clock_grade
  apply PolyCost.mono (g := fun n => DecDegree.chargedClock (decInputLength (dims n) predLen)
    (M n) (U n) ((dims n).N*(dims n).K) (DecDegree.layoutClock n C (dims n).N (dims n).K)) _
  · intro n
    obtain ⟨hp,hl,hm,hk,hn,_⟩ := size_bounds n
    exact DecDegree.charged_le n C (dims n) _ rfl _ _ rfl rfl hp hl hm hk hn (hNK n)
      (fun p h => (hA n p h).trans (Nat.mul_le_mul_right _ (by dsimp [C]; omega)))
  · have hm : PolyCost M 6 := monomial C 6
    have hu' : PolyCost U 6 := hu
    have hi := input_degree
    have hnk := ring_degree.mul width_degree
    unfold DecDegree.chargedClock DecDegree.outTime DecDegree.rejectTime DecDegree.templateTime
      DecDegree.constantsTime DecDegree.parseFrontTime DecDegree.testFrontTime Tape.Prog.unfrT
    apply PolyCost.weaken
    · dec_arith
    · decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 5000000 in
/-- Explicit upper degree for the compiled decryption machine. -/
theorem decryption_cost_degree :
    PolyCost (fun n => (decMP (dims n) predLen).cost) 17 := by
  have hs : PolyCost (fun n => (decProgram (dims n)).size+4) 10 := by
    extract_poly_cost polynomial_dec_size
  have states : PolyCost (fun n => (decMP (dims n) predLen).states) 10 := by
    simpa only [decMP,XProg.states_toMachineT,XProg.card_state] using hs
  exact Machine.polyCost_bitLength (k := 256) (fun _ => rfl) layout_time_degree states

end AdvancedEncryption.ExpLUT.Asymptotic
