import PE.Impl.RingBTVW.FamilyCostLower
import SigabaNeoStd.Machines.Prog.LiteralCostLower

/-! The key-generation clock pays for the unary tree-label template in the stream evaluator. -/
namespace AdvancedEncryption.RingBTVW.Family
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.ValVM SigabaNeo.Lattices
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Prog.WB2
open AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private abbrev labelSize (N K k d : ℕ) := (2*(K+1)*N+1)*((K+1)*VT N K k d)

private theorem templateLower {j} {i c : Fin j} (hc : c ≠ i) (v : ℕ) (ts : List (Fin j × ℕ))
    (hm : (i,v) ∈ ts) (l : Fin j → ℕ) : (v/2)^2 ≤ XProg.timeBoundT (tmplP c ts) l := by
  induction ts generalizing l with
  | nil => simp at hm
  | cons x xs ih =>
    rcases List.mem_cons.mp hm with he | he
    · subst x
      exact (XProg.natP_clock_lower hc v l).trans (Nat.le_add_right ..)
    · exact (ih he _).trans (Nat.le_add_left ..)

private theorem streamLiteral (n : ℕ) (l : Fin 256 → ℕ) :
    (labelSize (degree n) (modulusBits n) (digits n) (columns n)/2)^2 ≤
      XProg.timeBoundT (stream n) l := by
  let hk := digit_capacity n
  let cfg := config n
  let v := labelSize (degree n) (modulusBits n) (digits n) (columns n)
  let ts := stepT (degree n) (modulusBits n) (digits n) (columns n) ++
    wordsT (degree n) (modulusBits n) (digits n) (columns n) 512 (offB cfg) (offW hk cfg) (offPsi hk cfg)
  have hm : (mw TLB,v) ∈ ts := by
    apply List.mem_append_right
    simp only [wordsT, List.mem_cons]
    tauto
  have h := templateLower (c := tX0) (i := mw TLB) (by decide) v ts hm
  unfold stream wfB2S wfBodyS prepTS cntS prepTRest
  rw [XProg.timeBoundT_frame]
  -- Follow the first preparation, then its second template list.
  apply le_trans _ (Nat.le_add_right ..)
  iterate 5 apply le_trans _ (Nat.le_add_left ..)
  iterate 4 apply le_trans _ (Nat.le_add_left ..)
  exact (h _).trans (Nat.le_add_right ..)

private theorem labelLower (n : ℕ) :
    n^22 ≤ labelSize (degree n) (modulusBits n) (digits n) (columns n)/2 := by
  have bound (a b : ℕ) (h : 128^a ≤ b) : n^a ≤ b*(scale n)^a := by
    exact (Nat.pow_le_pow_left (index_le n) a).trans (by rw [mul_pow]; gcongr)
  have hN : n^4 ≤ degree n := by rw [degree_eq]; exact bound _ _ (by decide)
  have hK : n^2 ≤ modulusBits n := by rw [modulusBits_eq]; exact bound _ _ (by decide)
  have hd : n^6 ≤ columns n := by rw [columns_eq]; exact bound _ _ (by decide)
  have hk : n^2 ≤ digits n := hK.trans (by unfold digits; omega)
  let N := degree n
  let K := modulusBits n
  let k := digits n
  let d := columns n
  have hV : d*(2*k)*(N*K) ≤ VT N K k d := by unfold VT lenA; omega
  have hh : 2*n^22 ≤ labelSize N K k d := calc
    2*n^22 = (2*n^2*n^4)*(n^2*(n^6*(2*n^2)*(n^4*n^2)))/2 := by ring_nf; omega
    _ ≤ (2*K*N)*(K*(d*(2*k)*(N*K))) := by
      apply le_trans (Nat.div_le_self ..); gcongr
    _ ≤ labelSize N K k d := by
      unfold labelSize
      apply Nat.mul_le_mul
      · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_succ K))).trans (Nat.le_succ _)
      · exact Nat.mul_le_mul (Nat.le_succ K) hV
  change n^22 ≤ labelSize N K k d / 2
  omega

private theorem keyStream {v n : ℕ} (h : ∀ l, v ≤ XProg.timeBoundT (stream n) l) (l : Fin 256 → ℕ) : v ≤ XProg.timeBoundT
    (keyGenP (digit_capacity n) (config n) (bfX (digit_capacity n) (config n) (stream n)) (keyCfg n)) l := by
  unfold keyGenP keyGenF branchK winR bfX
  apply le_trans _ (Nat.le_add_left ..)
  apply le_trans _ ((le_max_right ..).trans (Nat.le_succ _))
  iterate 2 apply le_trans _ (Nat.le_add_left ..)
  apply le_trans _ (Nat.le_add_right ..)
  apply le_trans _ ((le_max_left ..).trans (Nat.le_succ _))
  apply le_trans _ (Nat.le_add_left ..)
  apply le_trans _ (Nat.le_add_right ..)
  iterate 3 apply le_trans _ (Nat.le_add_left ..)
  exact (h _).trans (Nat.le_add_right ..)

/-- The public KeyGen pays for the complete register stream. -/
theorem key_time_of_stream_lower {n v : ℕ} (bound : ∀ l, v ≤ (stream n).timeBoundT l) : v ≤ ((publicImplementation n).machine .keyGen).time := by
  have h : v ≤ ((implementation n).machine .keyGen).time := by
    change _ ≤ (keyMachineP _ _ _ _).time
    rw [time_keyMachineP]
    exact (keyStream bound _).trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  have hw : ((implementation n).machine .keyGen).time ≤
      ((publicImplementation n).machine .keyGen).time := by
    change _ ≤ ((Prefix.machine _ _ _).andThenLin _).time
    rw [Machine.time_andThenLin]; omega
  exact h.trans hw

theorem honest_of_stream_lower {n v : ℕ} (bound : ∀ l, v ≤ (stream n).timeBoundT l) :
    v ≤ PE.cost (familyParams n) (publicImplementation n) := by
  apply (key_time_of_stream_lower bound).trans
  simp only [PE.cost, familyParams, Nat.one_mul]
  omega

/-- Decryption also runs the complete register-stream evaluator on its accepting path. -/
theorem dec_time_of_stream_lower {n v : ℕ} (bound : ∀ l, v ≤ (stream n).timeBoundT l) :
    v ≤ ((publicImplementation n).machine .dec).time := by
  have block (l : Fin 256 → ℕ) : v ≤ (decGenP (digit_capacity n) (config n)
      (cfX (digit_capacity n) (config n) (stream n))).timeBoundT l := by
    unfold decGenP decGenF branchD cfX
    apply le_trans _ (Nat.le_add_left ..)
    apply le_trans _ ((Nat.le_max_right ..).trans (Nat.le_succ _))
    iterate 2 apply le_trans _ (Nat.le_add_left ..)
    apply le_trans _ (Nat.le_add_right ..)
    apply le_trans _ ((Nat.le_max_left ..).trans (Nat.le_succ _))
    apply le_trans _ (Nat.le_add_left ..)
    apply le_trans _ (Nat.le_add_right ..)
    iterate 3 apply le_trans _ (Nat.le_add_left ..)
    exact (bound _).trans (Nat.le_add_right ..)
  have inner : v ≤ ((implementation n).machine .dec).time := by
    change _ ≤ (decMachineP _ _ _).time
    rw [time_decMachineP]
    exact (block _).trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  change _ ≤ ((Prefix.machine _ _ _).andThenLin _).time
  rw [Machine.time_andThenLin]; omega

/-- The unary label alone gives a degree-44 lower bound. -/
theorem honest_literal_lower (n : ℕ) : n^44 ≤ PE.cost (familyParams n) (publicImplementation n) := by
  apply honest_of_stream_lower
  intro l
  exact (show n^44 ≤ _ from by
    simpa only [← pow_mul] using Nat.pow_le_pow_left (labelLower n) 2).trans (streamLiteral n l)

end AdvancedEncryption.RingBTVW.Family
