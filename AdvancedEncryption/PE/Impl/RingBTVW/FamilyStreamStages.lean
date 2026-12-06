import PE.Impl.RingBTVW.FamilyPreparationDegree
import PE.Impl.RingBTVW.FamilyRegisterInput
import PE.Impl.RingBTVW.FamilyKeyPhaseDegree

/-! Composition of the concrete preprocessing, register evaluation, and key-sum phases. -/
namespace AdvancedEncryption.RingBTVW.Family.Register
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Tape.ValVM SigabaNeo.Tape.Prog
open SigabaNeo.Encode SigabaNeo.Tape.Prog.KST SigabaNeo.Lattices SigabaNeo.Lattices.Algo
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Prog.WB2

set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private abbrev sTop (n : ℕ) := bsT (degree n) (modulusBits n) (digits n) (columns n)
private abbrev sPred (n : ℕ) := bsG (degree n) (modulusBits n) (digits n) (columns n)
private abbrev vTop (n : ℕ) := VT (degree n) (modulusBits n) (digits n) (columns n)
private abbrev vPred (n : ℕ) := VG (degree n) (modulusBits n) (digits n) (columns n)
private def topStore (C n : ℕ) := encB (sTop n) (vTop n) (gB (wordList C n topExit))
private def predStore (C n : ℕ) := encB (sPred n) (vPred n) (gB (wordList C n predicateExit))
private noncomputable abbrev topPrep (n : ℕ) := prepTS (digit_capacity n) (config n) (2^50) 512
private noncomputable abbrev predPrep (n : ℕ) := prepGS (digit_capacity n) (config n) (2^50) 512
private abbrev source (x y : ℕ) (i : Fin 256) := wfIn x y (eW i)

private theorem actual_out {k : ℕ} {p : XProg k} {a b : Fin k → ℕ} {t : ℕ} (hp : Ph p a t b) :
    Ph p a t (p.lenBoundT a) := fun l hl => ⟨(hp l hl).1,p.lenBoundT_mono hl⟩

private theorem source_bound (x y : ℕ) (i : Fin 256) : source x y i ≤ max x y := by
  simp only [source,wfIn,io2]; split_ifs <;> omega

private theorem shared_cap {a : ℕ → Fin 120 → ℕ} {bs : ℕ → Fin 132 → ℕ} {L : List ℕ}
    (hw : ∀ i, PolyCost (fun n => a n i) (gB L i))
    (hs : ∀ i, PolyCost (fun n => bs n i) 14) : ∃ C,
    (∀ n i, bs n i ≤ wordCap C n 14) ∧ (∀ n i, a n i ≤ gB (wordList C n L) i) := by
  obtain ⟨D,hD⟩ := uniform_wordCap hw
  obtain ⟨E,hE⟩ := uniform_wordCap hs
  refine ⟨max D E,fun n i => (hE n i).trans (Nat.mul_le_mul_right _ (le_max_right ..)),?_⟩
  intro n i
  rw [get_wordList]
  exact (hD n i).trans (Nat.mul_le_mul_right _ (le_max_left ..))

attribute [local irreducible] PolyCost in
private theorem top_stages (x y : ℕ → ℕ) (hx : PolyCost x 22) (hy : PolyCost y 22) :
    ∃ C t, PolyCost t 52 ∧ ∀ n,
      Ph (.seq (topPrep n) runTR) (source (x n) (y n)) (t n) (topStore C n) := by
  let b n := source (x n) (y n)
  let out n := (topPrep n).lenBoundT (b n)
  let z n := prepCap false n (b n)
  have hm : PolyCost (fun n => max (x n) (y n)) 22 := hx.max hy
  have h0 n := source_bound (x n) (y n)
  have hp n := ph_prepTS (digit_capacity n) (config n) 512 (2^50) (b n) (z n)
    (template_input_valid _ _ _ _ _ _ _ _) (fun j => SigabaNeo.Tape.le_supB (templateInput (degree n) (modulusBits n) (digits n) (columns n) 512 (2^50) (x n) (y n)) j)
  have upper n : out n ≤ paramsTop (degree n) (modulusBits n) (digits n) (columns n) 512 (2^50)
      (z n) (x n) (y n) (treeHeight (degree n) (modulusBits n+1)) (offB (config n))
      (offW (digit_capacity n) (config n)) (offPsi (digit_capacity n) (config n)) :=
    (hp n (b n) le_rfl).2
  obtain ⟨_,s,_,hs,hspace⟩ := top_prep_space _ hm
  have coarse (i : Fin 120) : PolyCost (fun n => out n (mw i)) 22 :=
    hs.mono (fun n => (hspace n (b n) (h0 n)).2 _)
  have hh := treeHeight_linear ringUpper (widthUpper.add (PolyCost.const 1))
  obtain ⟨C,hC,hw⟩ := shared_cap (L := topEntry) (bs := sTop)
    (top_word_input out z x y _ _ _ _ hh upper coarse) (fun i => (stepTape_degree i).1)
  have input n : out n ≤ encB (sTop n) (vTop n) (gB (wordList C n topEntry)) := by
    have h := top_value_scratch (degree n) (modulusBits n) (digits n) (columns n) 512 (2^50)
      (z n) (x n) (y n) (treeHeight (degree n) (modulusBits n+1)) (offB (config n))
      (offW (digit_capacity n) (config n)) (offPsi (digit_capacity n) (config n))
    exact encB_of_components (fun j => (upper n (ms j)).trans (top_step_input ..))
      ((upper n tTV).trans h.1.le) (hw n)
      ⟨Nat.eq_zero_of_le_zero ((upper n tX0).trans h.2.1.le),
       Nat.eq_zero_of_le_zero ((upper n tX1).trans h.2.2.1.le),
       Nat.eq_zero_of_le_zero ((upper n tX2).trans h.2.2.2.le)⟩
  obtain ⟨t,ht,hrun⟩ := top_flow_phase C hC
  have hprep := prep_time_degree false b hm h0
  exact ⟨C,_,(PolyCost.add (f := fun n => prepTime false n (b n)) (g := t) hprep ht),fun n => (actual_out (hp n)).seq ((hrun n).mono (input n) le_rfl le_rfl)⟩

private theorem store_size {bs : ℕ → Fin 132 → ℕ} {v : ℕ → ℕ} {L : List ℕ}
    (hs : ∀ i, PolyCost (fun n => bs n i) 14) (hv : PolyCost v 14)
    (hd : ∀ i : Fin 120, gB L i ≤ 22) (C : ℕ) :
    ∃ s, PolyCost s 22 ∧ ∀ n i, encB (bs n) (v n) (gB (wordList C n L)) i ≤ s n := by
  obtain ⟨A,ha⟩ := uniform_wordCap hs
  obtain ⟨B,hb⟩ := hv
  let D := max A (max B C)
  refine ⟨fun n => wordCap D n 22,⟨D,fun _ => le_rfl⟩,fun n i => ?_⟩
  have hi : (n+1)^14 ≤ (n+1)^22 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold encB
  split
  · exact (ha n _).trans (Nat.mul_le_mul (le_max_left ..) hi)
  split
  · exact (hb n).trans (Nat.mul_le_mul ((le_max_left ..).trans (le_max_right ..)) hi)
  split
  · rw [get_wordList]
    exact Nat.mul_le_mul ((le_max_right ..).trans (le_max_right ..))
      (Nat.pow_le_pow_right (by omega) (hd _))
  · exact Nat.zero_le _

private theorem top_store_size (C : ℕ) :
    ∃ s, PolyCost s 22 ∧ ∀ n i, topStore C n i ≤ s n := by
  apply store_size (bs := sTop) (v := vTop) (L := topExit) (fun i => (stepTape_degree i).1)
  · simpa only [show ∀ n, sTop n 1 = vTop n from fun _ => (top_operands ..).1] using
      (show PolyCost (fun n => sTop n 1) 14 from (stepTape_degree 1).1)
  · decide +kernel

private theorem pred_store_size (C : ℕ) :
    ∃ s, PolyCost s 22 ∧ ∀ n i, predStore C n i ≤ s n := by
  apply store_size (bs := sPred) (v := vPred) (L := predicateExit) (fun i => (stepTape_degree i).2)
  · simpa only [show ∀ n, sPred n 1 = vPred n from fun _ => (predicate_operands ..).1] using
      (show PolyCost (fun n => sPred n 1) 14 from (stepTape_degree 1).2)
  · decide +kernel

attribute [local irreducible] PolyCost in
private theorem predicate_stages (A : ℕ) : ∃ C t, PolyCost t 52 ∧ ∀ n,
    Ph (.seq (predPrep n) runGR) (topStore A n) (t n) (predStore C n) := by
  let b := topStore A
  let out n := (predPrep n).lenBoundT (b n)
  let z n := prepCap true n (b n)
  let B n := gB (wordList A n topExit)
  let oP n := offPsi (digit_capacity n) (config n)
  let oR n := offR (digit_capacity n) (config n)
  let oX n := oP n + nA*lenPsi (degree n) (modulusBits n) (digits n)
  obtain ⟨m,hm,h0⟩ := top_store_size A
  have hp n := ph_prepGS (digit_capacity n) (config n) 512 (2^50) (b n) (z n)
    (predicate_template_valid _ _ _ _ _ _ _) (fun j => SigabaNeo.Tape.le_supB (predicateTemplateInput (degree n) (modulusBits n) (digits n) (columns n) 512 (2^50) (b n)) j)
  have upper n : out n ≤ paramsPred (degree n) (modulusBits n) (digits n) (columns n)
      512 (2^50) (z n) (oP n) (oR n) (oX n) (B n) := (hp n (b n) le_rfl).2
  obtain ⟨_,s,_,hs,hspace⟩ := predicate_prep_space m hm
  have coarse (i : Fin 120) : PolyCost (fun n => out n (mw i)) 22 :=
    hs.mono (fun n => (hspace n (b n) (h0 n)).2 _)
  obtain ⟨C,hC,hw⟩ := shared_cap (L := predicateEntry) (bs := sPred)
    (predicate_word_input out z oP oR oX B upper coarse) (fun i => (stepTape_degree i).2)
  have input n : out n ≤ encB (sPred n) (vPred n) (gB (wordList C n predicateEntry)) := by
    have h := predicate_value_scratch (degree n) (modulusBits n) (digits n) (columns n)
      512 (2^50) (z n) (oP n) (oR n) (oX n) (B n)
    exact encB_of_components (fun j => (upper n (ms j)).trans (predicate_step_input ..))
      ((upper n tTV).trans h.1.le) (hw n)
      ⟨Nat.eq_zero_of_le_zero ((upper n tX0).trans h.2.1.le),
       Nat.eq_zero_of_le_zero ((upper n tX1).trans h.2.2.1.le),
       Nat.eq_zero_of_le_zero ((upper n tX2).trans h.2.2.2.le)⟩
  obtain ⟨t,ht,hrun⟩ := predicate_flow_phase C hC
  have hprep := prep_time_degree true b hm h0
  exact ⟨C,_,(PolyCost.add (f := fun n => prepTime true n (b n)) (g := t) hprep ht),fun n => (actual_out (hp n)).seq ((hrun n).mono (input n) le_rfl le_rfl)⟩

private theorem assoc_phase {k} {p q r : XProg k} {a b t}
    (h : Ph (.seq (.seq p q) r) a t b) : Ph (.seq p (.seq q r)) a t b := by
  intro l hl
  exact ⟨by simpa only [XProg.timeBoundT_seq,show (p.seq q).lenBoundT l = q.lenBoundT (p.lenBoundT l) from rfl,Nat.add_assoc] using (h l hl).1,
    (h l hl).2⟩

attribute [local irreducible] PolyCost in
theorem stream_charge : KeyCost.StreamCharge 52 := by
  intro x y hx hy
  obtain ⟨C,t,ht,hT⟩ := top_stages x y hx hy
  obtain ⟨D,u,hu,hU⟩ := predicate_stages C
  obtain ⟨m,hm,hout⟩ := pred_store_size D
  obtain ⟨v,g,hv,hg,hV⟩ := keySum_degree m hm
  have clear : RunAt 22 52 (fun _ => .prog (clrsP finClr) : ℕ → XProg 256) :=
    RunAt.stable rfl (by decide +kernel)
  obtain ⟨w,s,hw,hs,hW⟩ := clear g hg
  refine ⟨_,_,ht.add (hu.add (hv.add hw)),(hx.max hy).max hs,fun n => ?_⟩
  have tail := assoc_phase (((hV n).mono (hout n) le_rfl le_rfl).seq (hW n))
  have body := assoc_phase ((hT n).seq (assoc_phase ((hU n).seq tail)))
  have frame := ph_wfB2S (digit_capacity n) (config n) 512 (2^50)
    (β := wfIn (x n) (y n)) body
  obtain ⟨hclock,hlength⟩ := frame _ le_rfl
  refine ⟨hclock,fun i => (hlength i).trans (embed_cap eW ?_ ?_ i)⟩
  · intro j; simp only [wfIn,io2]; split_ifs <;> omega
  · intro j; exact le_max_right ..

end AdvancedEncryption.RingBTVW.Family.Register
