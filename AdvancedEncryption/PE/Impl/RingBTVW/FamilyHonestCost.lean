import SigabaNeoStd.Machines.Prog.HeaderCost
import PE.Impl.RingBTVW.FamilyBlockCost
import PE.Impl.RingBTVW.FamilyImplementation
import PE.Impl.RingBTVW.Prog.KeyCostConf
import PE.Impl.RingBTVW.Prog.KeyGenCost
import PE.Impl.RingBTVW.Prog.DecGenCost
import PE.Impl.RingBTVW.Prog.ShellsBP

/-! Honest cost of all four cryptographic algorithms, including the public parameter adapter. -/
namespace AdvancedEncryption.RingBTVW.Family

open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Lattices SigabaNeo.Lattices.Algo
open SigabaNeo.Encode AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram
open SigabaNeo.Tape.Prog

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private abbrev hk (n : ℕ) := digit_capacity n
private noncomputable abbrev cfg (n : ℕ) := config n
private theorem cfgD n : (cfg n).d = columns n := rfl
private theorem cfgL n : (cfg n).L = bpLen := rfl
private theorem keyB n : (keyCfg n).B = boxBits n := rfl
private theorem smallWidth n : (keyCfg n).sW.length = modulusBits n := (keyCfg_valid n).hsl
private theorem highWidth n : (powW (modulusBits n) ((keyCfg n).B-1)).length = modulusBits n := length_powW ..
private theorem radWidth n : (Algo.decRadW (modulusBits n)).length = modulusBits n := length_toBits ..

@[fun_prop] private theorem poly_keyM : PolynomiallyBounded (fun n => (keyCfg n).m) := by
  have eq n := (keyCfg_valid n).hm.symm
  simp only [Algo.nCoef_trap, cfgD, keyB, Algo.nT] at eq
  simp only [eq]; fun_prop

@[fun_prop] private theorem poly_master : PolynomiallyBounded (fun n => fixLen (mskEnc (hk n) (cfg n))) := by
  simp only [fixLen, Enum.length_prod, Algo.len_fin, Algo.len_col, Prog.len_trap, Prog.len_Attr, Prog.len_Index,
    Prog.len_JC, Prog.len_AI]
  simp only [cfgD]; fun_prop

@[fun_prop] private theorem poly_dummy : PolynomiallyBounded
    (fun n => ((keyEnc (N := degree n) (K := modulusBits n) (cfg n)).enc (dummyKey (cfg n))).length) := by
  simp only [length_enc_fixLen, fixLen, Algo.len_fin, Algo.len_col, Algo.len_trapCol]
  simp only [cfgD]; fun_prop

@[fun_prop] private theorem poly_nKG : PolynomiallyBounded (fun n => nKG (hk n) (cfg n)) := by
  simp only [nKG, cfgL]; fun_prop

@[fun_prop] private theorem poly_nDec : PolynomiallyBounded (fun n => nDec (hk n) (cfg n)) := by
  simp only [nDec, cfgL]; fun_prop

@[fun_prop] private theorem poly_keyTemplate : PolynomiallyBounded
    (fun n => tmplMax (keyTmplR (hk n) (cfg n) (keyCfg n))) := by
  simp only [keyTmplR, keyTmpl, List.cons_append, List.nil_append, tmplMax, Prod.snd, keyB, cfgD, Algo.nT]
  have hp := layout_pkEnc
  fun_prop

@[fun_prop] private theorem poly_decTemplate : PolynomiallyBounded
    (fun n => tmplMax (decTmpl (cfg n))) := by
  simp only [decTmpl, tmplMax, Prod.snd, cfgD, Algo.nT]
  fun_prop

@[fun_prop] private theorem poly_offsets : PolynomiallyBounded
    (fun n => (decOffs (hk n) (cfg n)).sum) := by
  have hp := layout_pkEnc
  have hs := layout_skEnc
  have hc := layout_ctEnc
  have hpsi : PolynomiallyBounded (fun n => lPsi (N := degree n) (K := modulusBits n) (hk n)) := by
    simp only [lPsi, fixLen, Algo.len_fin, Algo.len_col, Prog.len_Attr]; fun_prop
  simp only [decOffs, List.sum_cons, List.sum_nil, cfgD, Algo.nT]
  fun_prop

private noncomputable abbrev blockK n := bfX (hk n) (cfg n) (stream n)
private noncomputable abbrev blockD n := cfX (hk n) (cfg n) (stream n)

private theorem poly_key_states : PolynomiallyBounded (fun n => (keyGenP (hk n) (cfg n) (blockK n) (keyCfg n)).size) := by
  have hf : PolynomiallyBounded (fun n => (frontBP (cfg n).L).size) := PolynomiallyBounded.const (frontBP bpLen).size
  have hb := polynomial_bfX_states
  have hp := layout_pkEnc
  apply PolynomiallyBounded.mono_of_le _ (fun n => size_keyGenF (hk := hk n) (c := cfg n) eF (frontBP (cfg n).L)
    (blockK n) 512 (keyCfg n) _ (fun x hx => (le_tmplMax _ x hx).trans_lt Nat.lt_two_pow_self))
  simp only [smallWidth, highWidth]
  cost_tree

private theorem poly_dec_states : PolynomiallyBounded (fun n => (decGenP (hk n) (cfg n) (blockD n)).size) := by
  have hf : PolynomiallyBounded (fun n => (frontBP (cfg n).L).size) := PolynomiallyBounded.const (frontBP bpLen).size
  have hb := polynomial_cfX_states
  apply PolynomiallyBounded.mono_of_le _ (fun n => size_decGenF (hk n) (cfg n) eF (frontBP (cfg n).L) (blockD n) _ _
    (fun x hx => List.le_sum_of_mem hx) (fun x hx => (le_tmplMax _ x hx).trans_lt Nat.lt_two_pow_self))
  cost_tree

@[fun_prop] private theorem poly_front {f : ℕ → ℕ} (h : PolynomiallyBounded f) :
    PolynomiallyBounded (fun n => frontBTn bpLen bpLen (f n)) := by
  let x n := bpLen + (f n + 1) + 2^64
  have hx : PolynomiallyBounded x := by dsimp [x]; fun_prop
  exact ((PolynomiallyBounded.const (2^8)).mul (hx.pow 2)).mono_of_le fun n =>
    frontBTn_le (by decide) bpLen_le (by dsimp [x]; omega) (by dsimp [x]; omega) (by dsimp [x]; omega)

@[fun_prop] private theorem poly_try {m : ℕ → ℕ} (hm : PolynomiallyBounded m) :
    PolynomiallyBounded (fun n => keyTryRT (m n)) := by
  unfold keyTryRT
  exact ((PolynomiallyBounded.const 23).mul ((hm.add (.const 1)).pow 2)).add
    ((PolynomiallyBounded.const _).mul ((((PolynomiallyBounded.const 2).mul hm).add (.const 1)).pow _))

@[fun_prop] private theorem poly_real_tmpl {m : ℕ → ℕ} (hm : PolynomiallyBounded m) :
    PolynomiallyBounded (fun n => tmplT (keyTmplR (hk n) (cfg n) (keyCfg n)) (m n)) := by
  have len n : (keyTmplR (hk n) (cfg n) (keyCfg n)).length = 23 := rfl
  apply PolynomiallyBounded.mono_of_le _ (fun n => tmplT_le _ (m n) _ (le_tmplMax _))
  simp only [len]; fun_prop

@[fun_prop] private theorem poly_winG {m : ℕ → ℕ} (hm : PolynomiallyBounded m) :
    PolynomiallyBounded (fun n => winG (hk n) (cfg n) (keyCfg n) (m n)) := by
  simp only [winG, smallWidth, highWidth]; fun_prop

@[fun_prop] private theorem poly_winT {m : ℕ → ℕ} (hm : PolynomiallyBounded m) :
    PolynomiallyBounded (fun n => winT2 (hk n) (cfg n) (keyCfg n) (m n)) := by
  simp only [winT2, etT, putT, prefT, frT, smallWidth, highWidth]
  fun_prop

local macro "key_clock_poly" : tactic => `(tactic| (
  simp only [keyGTF, keyBTF, keyBLF, parseT, dumT, dumD, longT, putT, leT, unfrT, prefT, frT]
  fun_prop))

private theorem poly_key_time : PolynomiallyBounded (fun n => ((machines n).key).time) := by
  let a n := 8*(nKG (hk n) (cfg n)+2)
  have ha : PolynomiallyBounded a := by dsimp [a]; fun_prop
  obtain ⟨t,g,ht,hg,h⟩ := polynomial_bfX (fun n => max (a n) (frontBA bpLen)) (ha.max (.const _))
  let s n := max (g n) (tmplMax (keyTmplR (hk n) (cfg n) (keyCfg n)))
  have hs : PolynomiallyBounded s := hg.max poly_keyTemplate
  have bound n := ph_keyGenF (hk := hk n) (c := cfg n) frEmb_eF (by decide) (frontSpec_frontBP bpLen).ph
    (blockK n) 512 (keyCfg n) (Tb := t n) (Gb := s n)
    (fun l _ _ hl l' hl' => ⟨(h n l' (hl'.trans hl)).1,fun i => ((h n l' (hl'.trans hl)).2 i).trans
      (le_max_left ..)⟩) (le_max_right ..)
  apply PolynomiallyBounded.mono_of_le (g := fun n => 2*(nKG (hk n) (cfg n)+1)+2+
    keyGTF (hk n) (cfg n) (frontBTn bpLen bpLen (a n)) (frontBA bpLen) (keyCfg n) (t n) (s n) +
    (2* keyBLF (hk n) (cfg n) (frontBA bpLen) (keyCfg n) (s n) + 2))
  · key_clock_poly
  · intro n
    change (keyMachineP _ _ _ _).time ≤ _
    rw [time_keyMachineP]
    exact Nat.add_le_add (Nat.add_le_add_left (bound n).1 _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (bound n).2) _)

local macro "dec_clock_poly" : tactic => `(tactic| (
  simp only [decGTF, decBLF, decBTF, decFG, decFT, parse4T, longT, putT, leT, unfrT, prefT,
    getT, frT, decTmpl, tmplT, Prod.snd, radWidth, cfgD, Algo.nT]
  fun_prop))

private theorem poly_dec_time : PolynomiallyBounded (fun n => ((machines n).dec).time) := by
  let a n := 16*(nDec (hk n) (cfg n)+2)
  have ha : PolynomiallyBounded a := by dsimp [a]; fun_prop
  obtain ⟨t,g,ht,hg,h⟩ := polynomial_cfX (fun n => max (a n) (frontBA bpLen)) (ha.max (.const _))
  let s n := max (g n) (tmplMax (decTmpl (cfg n)))
  have hs : PolynomiallyBounded s := hg.max poly_decTemplate
  let b n := (decOffs (hk n) (cfg n)).sum
  have hb : PolynomiallyBounded b := poly_offsets
  have bound n := ph_decGenF (hk := hk n) (c := cfg n) frEmb_eF (by decide) (frontSpec_frontBP bpLen).ph
    (blockD n) (b n) (Tb := t n) (Gb := s n)
    (fun l _ _ hl l' hl' => ⟨(h n l' (hl'.trans hl)).1,fun i => ((h n l' (hl'.trans hl)).2 i).trans
      (le_max_left ..)⟩) (fun _ hx => List.le_sum_of_mem hx) (fun x hx => (le_tmplMax _ x hx).trans (le_max_right ..))
  apply PolynomiallyBounded.mono_of_le (g := fun n => 2*(nDec (hk n) (cfg n)+1)+2+
    decGTF (hk n) (cfg n) (frontBTn bpLen bpLen (a n)) (frontBA bpLen) (b n) (t n) (s n) +
    (2* decBLF (hk n) (cfg n) (frontBA bpLen) (b n) (s n) + 2))
  · dec_clock_poly
  · intro n
    change (decMachineP _ _ _).time ≤ _
    rw [time_decMachineP]
    exact Nat.add_le_add (Nat.add_le_add_left (bound n).1 _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (bound n).2) _)

private theorem poly_key_machine_states : PolynomiallyBounded (fun n => (machines n).key.states) := by
  change PolynomiallyBounded (fun n => ((keyGenP (hk n) (cfg n) (blockK n) (keyCfg n)).toMachineB 255 0 (nKG (hk n) (cfg n))).states)
  simpa only [XProg.states_toMachineB, XProg.card_state] using (poly_key_states.add (poly_nKG.add (.const 3))).add (.const 2)

theorem poly_dec_machine_states : PolynomiallyBounded (fun n => (machines n).dec.states) := by
  change PolynomiallyBounded (fun n => ((decGenP (hk n) (cfg n) (blockD n)).toMachineB 255 0 (nDec (hk n) (cfg n))).states)
  simpa only [XProg.states_toMachineB, XProg.card_state] using (poly_dec_states.add (poly_nDec.add (.const 3))).add (.const 2)

private theorem polyDegree {f : ℕ → ℕ} (h : PolynomiallyBounded f) : ∃ d, PolyCost f d := by
  obtain ⟨C,d,hd⟩ := polynomiallyBounded_iff_le.mp h
  exact ⟨d,C,hd⟩

private theorem wrapped_polynomial {a : Alg} (k : ℕ) (tapes : ∀ n, ((implementation n).machine a).tapes = k)
    (time : PolynomiallyBounded (fun n => ((implementation n).machine a).time))
    (states : PolynomiallyBounded (fun n => ((implementation n).machine a).states)) :
    PolynomiallyBounded (fun n => ((publicImplementation n).machine a).cost) := by
  obtain ⟨t,ht⟩ := polyDegree time
  obtain ⟨s,hs⟩ := polyDegree states
  have hh : PolyCost (fun n => (PublicHeader.header PUniv (familyParams n)).length) 1 := by
    change PolyCost (fun n => (Turing.MultiTapeTM.frame (paramsWord PUniv (familyParams n))).length) 1
    simp only [Turing.MultiTapeTM.length_frame, Generic.length_familyParamsWord_bp]
    exact ((PolyCost.const 2).mul (((PolyCost.const 4).mul PolyCost.index).add (PolyCost.const 3))).add
      (PolyCost.const 1)
  have h := Machine.polyCost_linearHeader tapes (PublicHeader.header PUniv params) hh
    (Machine.polyCost tapes ht hs)
  obtain ⟨C,hC⟩ := h
  exact polynomiallyBounded_iff_le.mpr ⟨C,_,hC⟩

/-- The full charge, including all four machine descriptions and their actual clocks,
is bounded above by a polynomial in the family index. -/
theorem honest_cost_polynomial :
    PolynomiallyBounded (fun n => PE.cost (familyParams n) (publicImplementation n)) := by
  have hs := wrapped_polynomial (a := .setup) 96 (fun _ => rfl) polynomial_setup_clock polynomial_setup_states
  have hk := wrapped_polynomial (a := .keyGen) 256 (fun _ => rfl) poly_key_time poly_key_machine_states
  have he := wrapped_polynomial (a := .enc) 124 (fun _ => rfl) polynomial_enc_clock polynomial_enc_states
  have hd := wrapped_polynomial (a := .dec) 256 (fun _ => rfl) poly_dec_time poly_dec_machine_states
  exact (((hs.add hk).add he).add hd).mono_of_le fun n => by
    dsimp only [PE.cost, familyParams, Machine.cost, Nat.one_mul]; omega

end AdvancedEncryption.RingBTVW.Family
