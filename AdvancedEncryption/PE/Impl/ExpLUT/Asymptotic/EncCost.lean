import PE.Impl.ExpLUT.Asymptotic.EncRun
import SigabaNeoStd.Machines.Prog.PolynomialWitness
import PE.Impl.ExpLUT.Asymptotic.SamplerSpace
import PE.Impl.ExpLUT.Asymptotic.EncStates
import PE.Impl.ExpLUT.Asymptotic.EncStages
import PE.Impl.ExpLUT.Prog.EncOutputTime
import SigabaNeoStd.Machines.Prog.TableCost

/-! Honest encryption, including framing, the input loader and its transition table. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.XProg Cslib
open Prog Prog.EncW

private noncomputable def plainSeq {k} {p q : ℕ → Tape.Prog k}
    (hp : FamilyRun (fun n => .prog (p n))) (hq : FamilyRun (fun n => .prog (q n))) :
    FamilyRun (fun n => .prog (.seq (p n) (q n))) := fun m hm =>
  let a := (hp.seq hq) m hm
  ⟨a.time,a.output,a.time_poly,a.output_poly,a.sound⟩

private noncomputable def unframe {k} (u : Fin 4 → Fin k) : FamilyRun (fun _ => .prog (map u unfrP)) := by
  intro m hm
  refine ⟨fun n => unfrT (m n),fun n => 2*m n,?_,(PolynomiallyBounded.const 2).mul hm,?_⟩
  · unfold unfrT; exp_poly
  · exact fun n => ubp_unfr_mapped u (m n)

private noncomputable def parse : FamilyRun (fun _ => .prog EncIO.parse) :=
  plainSeq (unframe _) (plainSeq (unframe _) (plainSeq (unframe _) (plainSeq (unframe _)
    (FamilyRun.stable (.prim (.clear 4)) rfl))))

private noncomputable def loop_free {k} {p : ℕ → Tape.Prog k} (h : ∀ n, (p n).LoopFree)
    (hd : PolynomiallyBounded (fun n => (p n).pcount)) : FamilyRun (fun n => .prog (p n)) := by
  intro m hm
  refine ⟨_,_,hd.mul (((PolynomiallyBounded.const 2).mul (hm.add hd)).add (.const 5)),hm.add hd,?_⟩
  exact fun n ℓ hℓ => ⟨timeBoundT_le_pcount _ (h n) ℓ hℓ,lenBoundT_le_pcount _ (h n) ℓ hℓ⟩

private theorem normalize_count : PolynomiallyBounded (fun n => (normalizeInputsP (dims n)).pcount) := by
  have hp := polynomial_enc_public
  have hc := polynomial_enc_coins
  simp only [normalizeInputsP, pcount, pcount_trimP, pcount_eraseP,publicLength]
  exp_poly

private noncomputable def normalize : FamilyRun (fun n => .prog (normalizeInputsP (dims n))) :=
  loop_free (p := fun n => normalizeInputsP (dims n)) (fun n =>
    ⟨loopFree_trimP _ _ _,loopFree_trimP _ _ _,loopFree_eraseP _⟩) normalize_count

private noncomputable def frame_output : FamilyRun (fun _ => frameCiphertextP) := by
  intro m hm
  let time M := (2*(M+1)+3 + (2*(M+1)+3)) +
    ((2*(M+1)+3 + ((2*(M+1)+3 + (M*(2*(M+2*M)+3+10*(M+2*M+3)+1)+2)) +
      (2*(M+2*M+1)+3+(2*(M+2*M+1+1)+3)))) + (2*(M+2*M+1+1)+3))
  refine ⟨fun n => time (m n),fun n => m n+2*m n+1,?_,?_,?_⟩
  · unfold time; exp_poly
  · exp_poly
  · intro n ℓ hℓ
    let M := m n
    have a := (ubp_prim0 (.copy (1 : Fin 326) 0) rfl M).seq (ubp_prim0 (.clear 0) rfl M)
    have b := ubp_prim0 (.copy (2 : Fin 326) 1) rfl M
    have c := ubp_prim0 (.copy (3 : Fin 326) 1) rfl M
    have d := ubp_loop (3 : Fin 326) outFrameBody 2 _ ubp_outFrameBody M
    have e := (ubp_prim (.snoc (0 : Fin 326) false) (M+2*M)).seq (ubp_prim0 (.clear 2) rfl (M+2*M+1))
    have f := ubp_prim0 (.clear (1 : Fin 326)) rfl (M+2*M+1)
    exact (a.seq ((b.seq ((c.seq d).seq e)).seq f)) ℓ hℓ

private noncomputable def prefixRun :=
  (parse.seq (polynomial_encryption_sampler.frame EncIO.sampleFrame)).frame prepareFrame

private noncomputable def coreRun :=
  let clean := plainSeq initialized_core
    (loop_free (p := fun _ => eraseNonoutput) (fun _ => loopFree_eraseP _) (.const _))
  plainSeq (FamilyRun.stable relocateP rfl) (plainSeq normalize clean)

private noncomputable def suffixRun := coreRun.seq frame_output

noncomputable def polynomial_enc_program : FamilyRun (fun n => encProgram (dims n) 16 6 (floodBits n)) :=
  (prefixRun.seq coreRun).seq frame_output

private theorem bounded_input {m : ℕ → ℕ} {d : ℕ} (h : PolyCost m d) : PolynomiallyBounded m :=
  Cslib.polynomiallyBounded_iff_le.mpr ⟨Classical.choose h,d,Classical.choose_spec h⟩

private noncomputable def prefixEstimate := prefixRun _ polynomial_enc_input
private noncomputable def suffixEstimate := suffixRun _ prefixEstimate.output_poly

private noncomputable def clockBound (n : ℕ) :=
  (2*encInputLength (dims n)+2) + (prefixEstimate.time n + suffixEstimate.time n) +
    (2*suffixEstimate.output n+2)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem input_degree : PolyCost (fun n => encInputLength (dims n)) 6 := by
  let h := (PolyCost.const (2*pwW.length+1)).add
    (((PolyCost.const 2).mul public_key_length_degree).add (.const 1))
  exact (h.add (.const 257)).add (.const 3)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prefix_time {m : ℕ → ℕ} (h : PolyCost m 6) :
    PolyCost (prefixRun m (bounded_input h)).time 12 := by
  extract_poly_cost (prefixRun m (bounded_input h)).time_poly

private theorem prefix_space {m : ℕ → ℕ} (h : PolyCost m 6) (hm : PolynomiallyBounded m) :
    PolyCost (prefixRun m hm).output 6 := by
  have double {f : ℕ → ℕ} (hf : PolyCost f 6) :
      PolyCost (fun n => 2*f n) 6 := (PolyCost.const 2).mul hf
  have parsed : PolyCost (parse m hm).output 6 := double (double (double (double h)))
  have sampled := sampler_output_degree parsed (parse m hm).output_poly
  exact h.max (parsed.max sampled)

set_option maxRecDepth 60000
set_option maxHeartbeats 8000000

attribute [local irreducible] PolyCost in
private theorem loop_degrees {k} {p : ℕ → Tape.Prog k} (hl : ∀ n, (p n).LoopFree)
    (hp : PolynomiallyBounded (fun n => (p n).pcount)) (hs : PolyCost (fun n => (p n).pcount) 6) :
    (loop_free hl hp).Degrees 6 12 6 := by
  intro m h hm
  have capacity := h.add hs
  have unit := ((PolyCost.const 2).mul capacity).add (.const 5)
  exact ⟨hs.mul unit,capacity⟩

private theorem normalize_degree : normalize.Degrees 6 12 6 := by
  apply loop_degrees
  simp only [normalizeInputsP, pcount, pcount_trimP, pcount_eraseP,publicLength]
  exact (coin_length_degree.add (.const 4)).add
    (((public_key_length_degree.add (.const 129)).add (.const 4)).add (.const _))

attribute [local irreducible] PolyCost in
private theorem erase_degree :
    (loop_free (p := fun _ => eraseNonoutput) (fun _ => loopFree_eraseP _) (.const _)).Degrees 6 12 6 :=
  loop_degrees _ _ ((PolyCost.const eraseNonoutput.pcount).weaken (Nat.zero_le 6))

attribute [local irreducible] PolyCost in
private theorem relocate_degree : (FamilyRun.stable relocateP rfl).Degrees 6 6 6 := by
  intro m h hm
  have cap := h.add (.const 1)
  exact ⟨(PolyCost.const relocateP.tbC).mul (cap.pow 1),h⟩

private theorem frame_degree : frame_output.Degrees 6 16 6 := by
  intro m h hm
  constructor
  · change PolyCost (fun n => (2*(m n+1)+3 + (2*(m n+1)+3)) +
        ((2*(m n+1)+3 + ((2*(m n+1)+3 + (m n*(2*(m n+2*m n)+3+10*(m n+2*m n+3)+1)+2)) +
        (2*(m n+2*m n+1)+3+(2*(m n+2*m n+1+1)+3)))) + (2*(m n+2*m n+1+1)+3))) 16
    apply PolyCost.weaken
    · repeat' first
        | with_reducible exact h
        | with_reducible exact PolyCost.const _
        | with_reducible apply PolyCost.add
        | with_reducible apply PolyCost.mul
    · decide
  · exact (h.add ((PolyCost.const 2).mul h)).add (.const 1)

attribute [local irreducible] PolyCost in
private theorem suffix_grade : suffixRun.Degrees 6 18 6 := by
  intro m h hm
  let r := FamilyRun.stable relocateP rfl m hm
  let nrm := normalize r.output r.output_poly
  let core := initialized_core nrm.output nrm.output_poly
  let er := loop_free (p := fun _ => eraseNonoutput) (fun _ => loopFree_eraseP _) (.const _)
    core.output core.output_poly
  obtain ⟨rt,rl⟩ := relocate_degree (m := m) h hm
  obtain ⟨nt,nl⟩ := normalize_degree (m := r.output) rl r.output_poly
  obtain ⟨ct,cl⟩ := initialized_core_degrees (m := nrm.output) nl nrm.output_poly
  obtain ⟨et,el⟩ := erase_degree (m := core.output) cl core.output_poly
  obtain ⟨ft,fl⟩ := frame_degree (m := er.output) el er.output_poly
  let fr := frame_output er.output er.output_poly
  change PolyCost (fun i => (r.time i+(nrm.time i+(core.time i+er.time i)))+fr.time i) 18 ∧
    PolyCost fr.output 6
  exact ⟨(rt.add (nt.add (ct.add et))).add ft,fl⟩

set_option maxRecDepth 4096 in
private theorem clock_le (n : ℕ) :
    XProg.totalTimeT (encProgram (dims n) 16 6 (floodBits n)) 0 0 (encInputLength (dims n)) ≤ clockBound n := by
  have hv : ∀ i : Fin 326, inputBound 0 (encInputLength (dims n)) i ≤ encInputLength (dims n) := by
    intro i
    simp [inputBound, Function.update_apply]
    split_ifs <;> omega
  let a := prefixEstimate
  let b := coreRun _ a.output_poly
  let c := frame_output _ b.output_poly
  have hb := (((a.sound n).seq (b.sound n)).seq (c.sound n)) _ hv
  have ht := hb.1.trans_eq (Nat.add_assoc (a.time n) (b.time n) (c.time n))
  let L := encInputLength (dims n)
  let start := inputBound (0 : Fin 326) L
  let P := encProgram (dims n) 16 6 (floodBits n)
  change (2*L+2) + XProg.timeBoundT P start + (2*XProg.lenBoundT P start 0+2) ≤
    (2*L+2) + (a.time n + (b.time n+c.time n)) + (2*c.output n+2)
  exact Nat.add_le_add (Nat.add_le_add_left ht (2*L+2))
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hb.2 0)) 2)

set_option maxRecDepth 4096 in
attribute [local irreducible] PolyCost in
private theorem clock_degree : PolyCost clockBound 18 := by
  have pt := prefix_time input_degree
  have pl := prefix_space input_degree polynomial_enc_input
  obtain ⟨st,sl⟩ := suffix_grade (m := prefixEstimate.output) pl prefixEstimate.output_poly
  exact ((((PolyCost.const 2).mul input_degree).add (PolyCost.const 2)).add (pt.add st)).add
    (((PolyCost.const 2).mul sl).add (PolyCost.const 2))

attribute [local irreducible] PolyCost in
theorem encryption_cost_degree :
    PolyCost (fun n => (encMP (dims n) 16 6 (floodBits n)).cost) 18 :=
  by
    let p n := encProgram (dims n) 16 6 (floodBits n)
    let input n := encInputLength (dims n)
    change PolyCost (fun n => ((p n).toMachineT 0 0 (input n)).cost) 18
    have ht : PolyCost (fun n => XProg.totalTimeT (p n) 0 0 (input n)) 18 :=
      clock_degree.mono clock_le
    apply Machine.polyCost_bitLength (k := 326) (a := 18) (b := 12) (fun _ => rfl) ht
    simpa only [XProg.states_toMachineT,XProg.card_state,Nat.max_zero] using
      encryption_states_degree.add (PolyCost.const 4)

theorem polynomial_encryption_cost : PolynomiallyBounded (fun n => (encMP (dims n) 16 6 (floodBits n)).cost) := by
  obtain ⟨C,hC⟩ := encryption_cost_degree
  exact polynomiallyBounded_iff_le.mpr ⟨C,18,hC⟩

end AdvancedEncryption.ExpLUT.Asymptotic
