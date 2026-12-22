import PE.RingBTVW.LayerImplementation
import PE.RingBTVW.LayerKeyCost
import PE.RingBTVW.LayerRegisterDegree
import SigabaNeoStd.Machines.Prog.FirstRoundLower

/-! The KeyGen clock is at least `n^41`. On the installed templates, the register
interpreter calls the public NAND, which costs `n^26` inside its own 132-tape frame, from
register loops of total degree 15. The bound follows the first round of every loop. -/

namespace AdvancedEncryption.RingBTVW.LayerProgram.KeyClockLower

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.ValVM SigabaNeo.Lattices SigabaNeo.Lattices.Algo
open Family KeyInit
open SigabaNeo.Tape.Prog.FirstRound (value product)

private abbrev D := Prog.FirstRound.State 256
private abbrev physical (c : Code) := (compileA publicGateCert c).toX

private structure Bound (p : XProg 256) where
  eval : D → ℕ × D
  sound {n} (hn : 1 ≤ n) (s : D) (l : Fin 256 → ℕ) (fits : ∀ i, value n (s i) ≤ l i) :
    value n (eval s).1 ≤ p.timeBoundT l ∧ ∀ i, value n ((eval s).2 i) ≤ p.lenBoundT l i

private theorem monotone_value {n} (hn : 1 ≤ n) : Monotone (value n) := by
  intro a b h
  cases a with
  | zero => exact Nat.zero_le _
  | succ a => cases b with
              | zero => omega
              | succ b => exact Nat.pow_le_pow_right hn (by omega)

private def raw (p : XProg 256) : Bound p :=
  ⟨XProg.FirstRound.analyze p, fun hn => XProg.FirstRound.sound hn p⟩

private def seqB {p q} (a : Bound p) (b : Bound q) : Bound (.seq p q) where
  eval s := let x := a.eval s; let y := b.eval x.2; (max x.1 y.1, y.2)
  sound hn s l fits := by
    obtain ⟨ta,sa⟩ := a.sound hn s l fits
    obtain ⟨tb,sb⟩ := b.sound hn _ _ sa
    refine ⟨?_,sb⟩
    rw [(monotone_value hn).map_max]; change _ ≤ _ + _; omega

private def ifB (i) {p q} (a : Bound p) (b : Bound q) : Bound (.ifBit i p q) where
  eval s := let x := a.eval s; let y := b.eval s; (max x.1 y.1, x.2)
  sound hn s l fits := by
    obtain ⟨ta,sa⟩ := a.sound hn s l fits
    have tb := (b.sound hn s l fits).1
    refine ⟨?_,fun j => (sa j).trans (Nat.le_max_left ..)⟩
    rw [(monotone_value hn).map_max]
    exact (max_le_max ta tb).trans (Nat.le_succ _)

private def loopB (i) {p} (b : Bound p) : Bound (.loop i p) where
  eval s := (product (s i) (b.eval (Function.update s i 0)).1,s)
  sound hn s l fits := by
    rename_i n
    have tail (j) : value n ((Function.update s i 0) j) ≤ tailB i l j := by
      by_cases h : j = i
      · subst j; simp [value,tailB]
      · simpa [tailB,Function.update_of_ne h] using fits j
    have bt := (b.sound hn _ _ tail).1
    refine ⟨?_,fun j => (fits j).trans (le_iterSupT (XProg.loopStepT i p) (Nat.zero_le _) l j)⟩
    apply LE.le.trans _ (XProg.loop_entry_lower i p l)
    have prod (a b : ℕ) : value n (product a b) = value n a * value n b := by
      cases a <;> cases b <;> simp [product,value,pow_add]
    rw [prod]
    unfold Prog.roundTimeT
    exact Nat.mul_le_mul (fits i) (bt.trans (Nat.le_add_left ..))

/-- Lengths of the public NAND's templates, as `value` codes. -/
private def gateMarks (j : Fin 132) : ℕ :=
  if j.val = 3 then 3 else if j.val = 4 then 5 else if j.val = 5 then 7 else if j.val = 6 then 3
  else if j.val = 7 then 3 else if j.val = 8 then 1 else if j.val = 9 then 7 else if j.val = 10 then 9
  else if j.val = 11 then 11 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem gate_certificate : 27 ≤ (Prog.FirstRound.analyzeAt 11 publicGate gateMarks).1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem gate_keeps : ∀ j : Fin 132, 3 ≤ j.val → j.val < 12 → publicGate.preservesB j = true := by
  decide +kernel

attribute [local irreducible] publicGate

private def keep (i : Fin 256) : Bool := 132 ≤ i.val || (3 ≤ i.val && i.val < 12)
private def marked (s : D) : Prop := ∀ j : Fin 132, gateMarks j ≤ s (tS j)
private instance (s) : Decidable (marked s) := by unfold marked; infer_instance

/-- The public NAND in its frame: `n^26` steps once its templates are installed, and its
templates survive the call. -/
private def gateB : Bound (.frame eS (.prog publicGate)) where
  eval s := (if marked s then 27 else 0, fun i => if keep i then s i else 0)
  sound hn s l fits := by
    rename_i n
    constructor
    · dsimp only
      split
      · rename_i ok
        have fit (j : Fin 132) : value n (gateMarks j) ≤ l (eS j) :=
          (monotone_value hn (ok j)).trans (fits _)
        exact (monotone_value hn gate_certificate).trans
          (Prog.FirstRound.soundAt 11 hn publicGate gateMarks _ fit).1
      · exact Nat.zero_le _
    · intro i
      dsimp only
      split
      · rename_i h
        apply (fits i).trans_eq
        symm
        show embedF eS l (publicGate.lenBoundT (fun j => l (eS j))) i = l i
        rcases embedF_cases eS l (publicGate.lenBoundT (fun j => l (eS j))) i with ⟨_,e⟩ | ⟨j,hj,e⟩
        · exact e
        · rw [e]
          have v : i.val = j.val := by rw [← hj]; rfl
          have range : 3 ≤ j.val ∧ j.val < 12 := by
            simp only [keep,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at h
            have := j.isLt
            omega
          rw [Prog.lenBoundT_of_preserves j publicGate
            (Prog.preserves_of_preservesB (gate_keeps j range.1 range.2)), hj]
      · exact Nat.zero_le _

private def analyze : (c : Code) → Bound (physical c)
  | .gate .. => seqB (raw _) (seqB (raw _) (seqB gateB (raw _)))
  | .seq p q => seqB (analyze p) (analyze q)
  | .ifb i p q => ifB (tWd i) (analyze p) (analyze q)
  | .rep i p => loopB (tWd i) (analyze p)
  | c => raw (physical c)

/-- Installed lengths at the interpreter's entry, as `value` codes: the NAND templates and
the loop counters of the register program. -/
private def entry (i : Fin 256) : ℕ :=
  if h : i.val < 132 then gateMarks ⟨i.val,h⟩
  else if i = tWd GCNT then 2 else if i = tWd 92 then 5 else if i = tWd 59 then 7
  else if i = tWd 12 ∨ i = tWd 13 ∨ i = tWd 91 ∨ i = tWd 20 then 3
  else if i = tWd 90 ∨ i = tWd 44 then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem score : 42 ≤ ((analyze RegisterDegree.interpreter).eval entry).1 := by
  decide +kernel

private abbrev fixed (S n : ℕ) :=
  template S n (degree (parameterIndex S n)) (modulusBits (parameterIndex S n))

/-- Every installed template has at least its literal length afterwards. -/
private theorem installed (S n : ℕ) (b : Fin 256 → ℕ) (i : Fin 256) (hi : i ∈ fixedTapes) :
    (fixed S n i).length ≤ (install (fixed S n) fixedTapes).lenBoundT b i := by
  have blank : fixed S n tX2 = [] := by simp [fixed,template]
  have spec := XProg.lenBoundT_spec (install (fixed S n) fixedTapes) b (fun _ => [])
    (fun _ => Nat.zero_le _) _ (by
      rw [install_law _ blank _ _ rfl]; exact (PMF.mem_support_pure_iff _ _).mpr rfl) i
  simpa [hi] using spec

private theorem gate_length (S n : ℕ) (j : Fin 132) :
    (fixed S n (tS j)).length = (gateStore (degree (parameterIndex S n))
      (modulusBits (parameterIndex S n)) j).length := by
  simp only [fixed,template,enc_tS]

private theorem word_length (S n : ℕ) (r : Fin 120) (data : r ≠ GST) (word : r ≠ GS) :
    let m := parameterIndex S n
    ∃ one zero : List Bool, (fixed S n (tWd r)).length =
      (wireTemplates S n (degree m) (modulusBits m) (3+n*(S*1020))
        (publicRowBits (degree m) (modulusBits m)) (bundleBits (degree m) (modulusBits m)) one zero r).length := by
  obtain ⟨one,zero,h⟩ := registerWords_static (S := S) (n := n) (N := degree (parameterIndex S n))
    (K := modulusBits (parameterIndex S n)) (count := 3+n*(S*1020)) (dataWord := []) (stream := []) data word
  exact ⟨one,zero,by simp only [fixed,template,enc_tWd,h]⟩

private theorem entry_floor (S n : ℕ) (hS : 0 < S) (b : Fin 256 → ℕ) (i : Fin 256) :
    value n (entry i) ≤ (install (fixed S n) fixedTapes).lenBoundT b i := by
  let m := parameterIndex S n
  have hs := scale_ge_layers S n hS
  have hK : n^2 ≤ modulusBits m := (Nat.pow_le_pow_left hs 2).trans
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 27)).trans_eq (modulusBits_eq m).symm)
  have hN : n^4 ≤ degree m := (Nat.pow_le_pow_left hs 4).trans
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 36)).trans_eq (degree_eq m).symm)
  have ht : 1 ≤ treeHeight (degree m) (modulusBits m + 1) := by
    change 1 ≤ treeHeight (degree m) (digits m)
    rw [tree_rounds]; omega
  have hNK : n^6 ≤ degree m * modulusBits m := by
    rw [show n^6 = n^4*n^2 by ring]; exact Nat.mul_le_mul hN hK
  have h8 : n^8 ≤ publicRowBits (degree m) (modulusBits m) := by
    rw [show n^8 = n^2*n^6 by ring]; exact Nat.mul_le_mul (hK.trans (by omega)) hNK
  dsimp only [m] at hK hN ht hNK h8
  have h6 : n^6 ≤ 2*(modulusBits (parameterIndex S n)+1)*degree (parameterIndex S n) := by
    rw [show n^6 = n^2*n^4 by ring]
    exact Nat.mul_le_mul (hK.trans (by omega)) hN
  have mem (j : Fin 256) (h1 : j ≠ tWd GST) (h2 : j ≠ tWd GS) : j ∈ fixedTapes := by
    simp [fixedTapes,h1,h2]
  have word (r : Fin 120) (h1 : r ≠ GST) (h2 : r ≠ GS) (v : ℕ)
      (hv : ∀ one zero, value n v ≤ (wireTemplates S n (degree (parameterIndex S n))
        (modulusBits (parameterIndex S n)) (3+n*(S*1020))
        (publicRowBits (degree (parameterIndex S n)) (modulusBits (parameterIndex S n)))
        (bundleBits (degree (parameterIndex S n)) (modulusBits (parameterIndex S n))) one zero r).length) :
      value n v ≤ (install (fixed S n) fixedTapes).lenBoundT b (tWd r) := by
    obtain ⟨one,zero,e⟩ := word_length S n r h1 h2
    exact (e ▸ hv one zero).trans (installed S n b _
      (mem _ (fun q => h1 (tWd_inj q)) (fun q => h2 (tWd_inj q))))
  unfold entry
  split_ifs with low hc h92 h59 h2 h0
  · have mj := mem i (fun e => by subst e; simp [tWd] at low) (fun e => by subst e; simp [tWd] at low)
    apply le_trans _ (installed S n b i mj)
    obtain ⟨j,rfl⟩ : ∃ j : Fin 132, i = tS j := ⟨⟨i.val,low⟩,Fin.ext rfl⟩
    rw [show (⟨(tS j).val,low⟩ : Fin 132) = j from Fin.ext rfl,gate_length]
    have h10 : n^10 ≤ 2*(modulusBits (parameterIndex S n)+1)*
        publicRowBits (degree (parameterIndex S n)) (modulusBits (parameterIndex S n)) := by
      rw [show n^10 = n^2*n^8 by ring]
      exact Nat.mul_le_mul (hK.trans (by omega)) h8
    by_cases z : gateMarks j = 0
    · rw [z]; exact Nat.zero_le _
    have cases : j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨
        j.val = 9 ∨ j.val = 10 ∨ j.val = 11 := by
      unfold gateMarks at z; split_ifs at z <;> omega
    rcases cases with h|h|h|h|h|h|h|h|h <;>
      simp only [gateMarks,gateStore,h,List.length_replicate,value]
    all_goals first | assumption | exact hK.trans (Nat.le_succ _) | exact hK.trans (by omega) | simp
  · subst hc
    refine word GCNT (by decide) (by decide) 2 fun _ _ => ?_
    show n^1 ≤ (List.replicate (3+n*(S*1020)) false).length
    rw [List.length_replicate,pow_one]
    have := Nat.mul_le_mul_left n (show 1 ≤ S*1020 by omega)
    omega
  · subst h92
    refine word 92 (by decide) (by decide) 5 fun _ _ => ?_
    show n^4 ≤ (List.replicate (degree (parameterIndex S n)) false).length
    rw [List.length_replicate]; exact hN
  · subst h59
    refine word 59 (by decide) (by decide) 7 fun _ _ => ?_
    show n^6 ≤ (List.replicate (2*(modulusBits (parameterIndex S n)+1)*degree (parameterIndex S n)+1) false).length
    rw [List.length_replicate]; exact h6.trans (Nat.le_succ _)
  · rcases h2 with rfl | rfl | rfl | rfl
    · refine word 12 (by decide) (by decide) 3 fun _ _ => ?_
      show n^2 ≤ (List.replicate (modulusBits (parameterIndex S n)+1) false).length
      rw [List.length_replicate]; exact hK.trans (Nat.le_succ _)
    · refine word 13 (by decide) (by decide) 3 fun _ _ => ?_
      show n^2 ≤ (List.replicate (modulusBits (parameterIndex S n)+2) false).length
      rw [List.length_replicate]; exact hK.trans (by omega)
    · refine word 91 (by decide) (by decide) 3 fun _ _ => ?_
      show n^2 ≤ (List.replicate (modulusBits (parameterIndex S n)+1) true).length
      rw [List.length_replicate]; exact hK.trans (Nat.le_succ _)
    · refine word 20 (by decide) (by decide) 3 fun _ _ => ?_
      show n^2 ≤ (List.replicate (modulusBits (parameterIndex S n)) false).length
      rw [List.length_replicate]; exact hK
  · rcases h0 with rfl | rfl
    · refine word 90 (by decide) (by decide) 1 fun _ _ => ?_
      show n^0 ≤ [true,true].length
      simp
    · refine word 44 (by decide) (by decide) 1 fun _ _ => ?_
      show n^0 ≤ (List.replicate (treeHeight (degree (parameterIndex S n)) (modulusBits (parameterIndex S n)+1)) false).length
      rw [List.length_replicate,pow_zero]; exact ht
  · exact Nat.zero_le _

theorem loop_floor (S n : ℕ) (hS : 0 < S) (b : Fin 256 → ℕ) :
    n^41 ≤ (compileA publicGateCert RegisterDegree.interpreter).toX.timeBoundT
      ((install (fixed S n) fixedTapes).lenBoundT b) := by
  by_cases h : n = 0
  · simp [h]
  have hn : 1 ≤ n := by omega
  exact (monotone_value hn score).trans
    ((analyze RegisterDegree.interpreter).sound hn _ _ (entry_floor S n hS b)).1

/-- The public-key machine runs the register interpreter on its installed templates. -/
theorem sampler_floor (S n : ℕ) (hS : 0 < S) (l : Fin 257 → ℕ) :
    n^41 ≤ (keySampler S n).timeBoundT l := by
  unfold keySampler publicKeyProgram
  apply le_trans _ (Nat.le_add_left ..)
  unfold keyBody
  apply le_trans _ (Nat.le_add_left ..)
  apply le_trans _ (Nat.le_add_right ..)
  change _ ≤ XProg.timeBoundT (matrixProgram ..) _
  unfold matrixProgram
  apply le_trans _ (Nat.le_add_right ..)
  unfold evaluateRows
  apply le_trans _ (Nat.le_add_left ..)
  apply le_trans _ (Nat.le_add_left ..)
  apply le_trans _ (Nat.le_add_left ..)
  exact loop_floor S n hS _

theorem publicKey_clock_floor (S n : ℕ) (hS : 0 < S) : n^41 ≤ (publicKeyMachine S hS n).time := by
  change _ ≤ (_ + XProg.timeBoundT (keySampler S n) _ + _)
  exact ((sampler_floor S n hS _).trans (Nat.le_add_left ..)).trans (Nat.le_add_right ..)

/-- The accepting branch includes the complete sampler, at the guard's output bounds. -/
theorem guarded_clock_floor (S n : ℕ) (hS : 0 < S) : n^41 ≤ (guardedKeyMachine S hS n).time := by
  change _ ≤ (_ + (_ + (max _ ((keySampler S n).timeBoundT _) + 1)) + _)
  have hs := sampler_floor S n hS
  exact (((((hs _).trans (le_max_right ..)).trans (Nat.le_add_right ..)).trans
    (Nat.le_add_left ..)).trans (Nat.le_add_left ..)).trans (Nat.le_add_right ..)

end AdvancedEncryption.RingBTVW.LayerProgram.KeyClockLower
