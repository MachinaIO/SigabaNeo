import PE.Impl.RingBTVW.FamilyStreamClock
import PE.Impl.RingBTVW.FamilyComponentCost
import PE.Impl.RingBTVW.Prog.KeySize
import PE.Impl.RingBTVW.Prog.DecSize
import PE.Impl.RingBTVW.Prog.BlockCost

/-! Cost of the two wrappers around the shared stream interpreter. -/
namespace AdvancedEncryption.RingBTVW.Family

open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Lattices
open SigabaNeo.Encode AdvancedEncryption.RingBTVW.Prog

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace BlockParams

abbrev cap (n : ℕ) := digit_capacity n
noncomputable abbrev cfg (n : ℕ) := config n

end BlockParams

open BlockParams
private theorem cfgD (n : ℕ) : (cfg n).d = columns n := rfl

local macro "block_poly" : tactic => `(tactic| (
  simp only [lenPK, lenKA, lenCj, lenT, lenZ, lPsi, nJ, offBk, offWk, fixLen, fencLen, rowL,
    Enum.length_prod, Prog.len_fin, Prog.len_trap, Prog.len_col, Prog.len_Attr, Prog.len_Index,
    Prog.len_JC, Prog.len_AI, preTmpl, preTmplC, postTmpl, postTmplC, tmplMax, Prod.snd]
  try simp only [cfgD]
  fun_prop))

noncomputable def keyBudget (n a : ℕ) :=
  (a + 1 + 3 + lenPK (cap n) (cfg n) + (lenT (degree n) (modulusBits n) (digits n) + 1) + nJ (N := (degree n)) (cap n) * RingBTVW.rowL (degree n) (modulusBits n) (digits n) +
      (cfg n).d * ((degree n) * (modulusBits n)) + nA * ((cfg n).d * RingBTVW.rowL (degree n) (modulusBits n) (digits n)) +
      nJ (N := (degree n)) (cap n) * (lenZ (cfg n) + RingBTVW.rowL (degree n) (modulusBits n) (digits n)) + nA * (2 * RingBTVW.rowL (degree n) (modulusBits n) (digits n)) + nA +
      lenZ (cfg n) + RingBTVW.rowL (degree n) (modulusBits n) (digits n) + (lenZ (cfg n) - (lenT (degree n) (modulusBits n) (digits n) + 1)) + nA) +
  (offBk (cfg n)) +
  (nA * ((cfg n).d * RingBTVW.rowL (degree n) (modulusBits n) (digits n))) +
  (nA * (2 * RingBTVW.rowL (degree n) (modulusBits n) (digits n))) +
  (nJ (N := (degree n)) (cap n)) +
  (a + 1 + 1 + lenPK (cap n) (cfg n) + (cfg n).d * ((degree n) * (modulusBits n)) + nA * ((cfg n).d * RingBTVW.rowL (degree n) (modulusBits n) (digits n)) +
      nJ (N := (degree n)) (cap n) * (lenZ (cfg n) + RingBTVW.rowL (degree n) (modulusBits n) (digits n)) + nA * (2 * RingBTVW.rowL (degree n) (modulusBits n) (digits n)) + nA) +
  (lenPK (cap n) (cfg n)) +
  (lenT (degree n) (modulusBits n) (digits n) + 1) +
  (nJ (N := (degree n)) (cap n) * RingBTVW.rowL (degree n) (modulusBits n) (digits n)) +
  (offWk (cap n) (cfg n) + lenT (degree n) (modulusBits n) (digits n)) +
  (lenZ (cfg n)) +
  (tmplMax (preTmpl (lenZ (cfg n)) (RingBTVW.rowL (degree n) (modulusBits n) (digits n)) (nJ (N := (degree n)) (cap n)) ((cfg n).d * ((degree n) * (modulusBits n)))
      (nA * ((cfg n).d * RingBTVW.rowL (degree n) (modulusBits n) (digits n))) (nA * (2 * RingBTVW.rowL (degree n) (modulusBits n) (digits n))) (lenZ (cfg n) - (lenT (degree n) (modulusBits n) (digits n) + 1)))) +
  (tmplMax (postTmpl (degree n) (modulusBits n) (digits n)))

private theorem keyBudget_poly {a : ℕ → ℕ} (ha : PolynomiallyBounded a) :
    PolynomiallyBounded (fun n => keyBudget n (a n)) := by
  unfold keyBudget
  block_poly

theorem polynomial_bfX_states : PolynomiallyBounded (fun n => (bfX (cap n) (cfg n) (stream n)).size) := by
  apply PolynomiallyBounded.mono_of_le _ (fun n => size_bfX_le (hk := cap n) (c := cfg n) (stream n)
    (X := keyBudget n 0) (m := keyBudget n 0) (by unfold keyBudget; omega) (by unfold keyBudget; omega)
    (by unfold keyBudget; omega)
    (by unfold keyBudget; omega)
    (by unfold keyBudget; omega)
    (by unfold keyBudget; omega)

    (fun x hx => lt_of_le_of_lt ((le_tmplMax _ x hx).trans (by unfold keyBudget; omega)) Nat.lt_two_pow_self)
    (fun x hx => lt_of_le_of_lt ((le_tmplMax _ x hx).trans (by unfold keyBudget; omega)) Nat.lt_two_pow_self))
  have hb := keyBudget_poly (PolynomiallyBounded.const 0)
  have hs := polynomial_stream_states
  cost_tree

/-- Uniform tape bound used by the pre- and postprocessing of a decryption block. -/
noncomputable def decBudget (n a : ℕ) :=
  (2 * (a + 1 + 6 + lenPK (cap n) (cfg n) + lenKA (cap n) (cfg n) + ((degree n) * (modulusBits n) + 1) + 2 * lPsi (N := (degree n)) (K := (modulusBits n)) (cap n) +
      (cfg n).d * ((degree n) * (modulusBits n)) + nA * (((cfg n).d - 2) * RingBTVW.rowL (degree n) (modulusBits n) (digits n) + 2 * RingBTVW.rowL (degree n) (modulusBits n) (digits n)) +
      (lenZ (cfg n) - (lenKA (cap n) (cfg n) + (degree n) * (modulusBits n) + 1)) + lenZ (cfg n) + RingBTVW.rowL (degree n) (modulusBits n) (digits n) +
      ((cfg n).d - 2) * RingBTVW.rowL (degree n) (modulusBits n) (digits n) + 2 * RingBTVW.rowL (degree n) (modulusBits n) (digits n) + lPsi (N := (degree n)) (K := (modulusBits n)) (cap n) + nA +
      (cfg n).d * ((degree n) * (modulusBits n)) + (lenZ (cfg n) - (lenKA (cap n) (cfg n) + (degree n) * (modulusBits n) + 1)) + nJ (N := (degree n)) (cap n) + nA) +
      lenCj (N := (degree n)) (cap n) + nJ (N := (degree n)) (cap n) * (lenZ (cfg n) + RingBTVW.rowL (degree n) (modulusBits n) (digits n)) +
      lPsi (N := (degree n)) (K := (modulusBits n)) (cap n) + nA) +
  (lenPK (cap n) (cfg n) + lenKA (cap n) (cfg n) + lenCj (N := (degree n)) (cap n)) +
  (lenPK (cap n) (cfg n) + fixLen (keyEnc (N := (degree n)) (K := (modulusBits n)) (cfg n))) +
  (lenPK (cap n) (cfg n) + lenKA (cap n) (cfg n)) +
  (a + 1 + 1 + lenPK (cap n) (cfg n) + (cfg n).d * ((degree n) * (modulusBits n)) +
      nA * (((cfg n).d - 2) * RingBTVW.rowL (degree n) (modulusBits n) (digits n) + 2 * RingBTVW.rowL (degree n) (modulusBits n) (digits n)) +
      nJ (N := (degree n)) (cap n) * (lenZ (cfg n) + RingBTVW.rowL (degree n) (modulusBits n) (digits n)) + lPsi (N := (degree n)) (K := (modulusBits n)) (cap n) + nA) +
  (lenPK (cap n) (cfg n)) +
  (lenKA (cap n) (cfg n)) +
  ((degree n) * (modulusBits n) + 1) +
  (lPsi (N := (degree n)) (K := (modulusBits n)) (cap n)) +
  (lenCj (N := (degree n)) (cap n)) +
  (offWk (cap n) (cfg n) + lenKA (cap n) (cfg n) + (degree n) * (modulusBits n)) +
  (nJ (N := (degree n)) (cap n) * (lenZ (cfg n) + RingBTVW.rowL (degree n) (modulusBits n) (digits n))) +
  (lenZ (cfg n)) +
  (nJ (N := (degree n)) (cap n) * RingBTVW.rowL (degree n) (modulusBits n) (digits n)) +
  ((digits n) * ((degree n) * (modulusBits n))) +
  (tmplMax (preTmplC (lenZ (cfg n)) (RingBTVW.rowL (degree n) (modulusBits n) (digits n)) (nJ (N := (degree n)) (cap n)) ((cfg n).d * ((degree n) * (modulusBits n)))
      (((cfg n).d - 2) * RingBTVW.rowL (degree n) (modulusBits n) (digits n)) (2 * RingBTVW.rowL (degree n) (modulusBits n) (digits n)) (lenZ (cfg n) - (lenKA (cap n) (cfg n) + (degree n) * (modulusBits n) + 1))
      (lPsi (N := (degree n)) (K := (modulusBits n)) (cap n)))) +
  (tmplMax (postTmplC (degree n) (modulusBits n) (digits n) (lenZ (cfg n)) (RingBTVW.rowL (degree n) (modulusBits n) (digits n)) (nJ (N := (degree n)) (cap n))))

private theorem decBudget_poly {a : ℕ → ℕ} (ha : PolynomiallyBounded a) :
    PolynomiallyBounded (fun n => decBudget n (a n)) := by
  unfold decBudget
  block_poly

theorem polynomial_cfX_states : PolynomiallyBounded (fun n => (cfX (cap n) (cfg n) (stream n)).size) := by
  apply PolynomiallyBounded.mono_of_le _ (fun n => size_cfX_le (hk := cap n) (c := cfg n) (stream n)
    (X := decBudget n 0) (m := decBudget n 0) (by unfold decBudget; omega) (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)

    (fun x hx => lt_of_le_of_lt ((le_tmplMax _ x hx).trans (by unfold decBudget; omega)) Nat.lt_two_pow_self)
    (fun x hx => lt_of_le_of_lt ((le_tmplMax _ x hx).trans (by unfold decBudget; omega)) Nat.lt_two_pow_self))
  have hb := decBudget_poly (PolynomiallyBounded.const 0)
  have hs := polynomial_stream_states
  cost_tree

@[fun_prop] private theorem poly_prefT {P M : ℕ → ℕ}
    (hP : PolynomiallyBounded P) (hM : PolynomiallyBounded M) :
    PolynomiallyBounded (fun i => prefT (P i) (M i)) := by
  simp only [prefT]
  fun_prop

@[fun_prop] private theorem poly_getT {o L M : ℕ → ℕ}
    (ho : PolynomiallyBounded o) (hL : PolynomiallyBounded L) (hM : PolynomiallyBounded M) :
    PolynomiallyBounded (fun i => getT (o i) (L i) (M i)) := by
  simp only [getT]
  fun_prop

@[fun_prop] private theorem poly_wTX {X : ℕ → ℕ}
    (hX : PolynomiallyBounded X) :
    PolynomiallyBounded (fun i => wTX (X i)) := by
  simp only [wTX]
  fun_prop

@[fun_prop] private theorem poly_preTCX {X : ℕ → ℕ}
    (hX : PolynomiallyBounded X) :
    PolynomiallyBounded (fun i => preTCX (X i)) := by
  simp only [preTCX]
  fun_prop

@[fun_prop] private theorem poly_skipT {M : ℕ → ℕ}
    (hM : PolynomiallyBounded M) :
    PolynomiallyBounded (fun i => skipT (M i)) := by
  simp only [skipT]
  fun_prop

@[fun_prop] private theorem poly_gadCT {N K k M9 : ℕ → ℕ}
    (hN : PolynomiallyBounded N) (hK : PolynomiallyBounded K) (hk : PolynomiallyBounded k) (hM9 : PolynomiallyBounded M9) :
    PolynomiallyBounded (fun i => gadCT (N i) (K i) (k i) (M9 i)) := by
  simp only [gadCT, forT, loopT]
  fun_prop

@[fun_prop] private theorem poly_postCG {L A NK LW N K k nJ R M : ℕ → ℕ}
    (hL : PolynomiallyBounded L) (hA : PolynomiallyBounded A) (hNK : PolynomiallyBounded NK) (hLW : PolynomiallyBounded LW) (hN : PolynomiallyBounded N) (hK : PolynomiallyBounded K) (hk : PolynomiallyBounded k) (hnJ : PolynomiallyBounded nJ) (hR : PolynomiallyBounded R) (hM : PolynomiallyBounded M) :
    PolynomiallyBounded (fun i => postCG (L i) (A i) (NK i) (LW i) (N i) (K i) (k i) (nJ i) (R i) (M i)) := by
  simp only [postCG]
  fun_prop

@[fun_prop] private theorem poly_postCT {L A NK oW LW Zr N K k Z R nJ M : ℕ → ℕ}
    (hL : PolynomiallyBounded L) (hA : PolynomiallyBounded A) (hNK : PolynomiallyBounded NK) (hoW : PolynomiallyBounded oW) (hLW : PolynomiallyBounded LW) (hZr : PolynomiallyBounded Zr) (hN : PolynomiallyBounded N) (hK : PolynomiallyBounded K) (hk : PolynomiallyBounded k) (hZ : PolynomiallyBounded Z) (hR : PolynomiallyBounded R) (hnJ : PolynomiallyBounded nJ) (hM : PolynomiallyBounded M) :
    PolynomiallyBounded (fun i => postCT (L i) (A i) (NK i) (oW i) (LW i) (Zr i) (N i) (K i) (k i) (Z i) (R i) (nJ i) (M i)) := by
  simp only [postCT, postTmplC, tmplT, Prod.snd]
  fun_prop

theorem polynomial_bfX : PolyRun (fun n => bfX (cap n) (cfg n) (stream n)) := by
  intro m hm
  let budget n := keyBudget n (m n)
  have hb : PolynomiallyBounded budget := keyBudget_poly hm
  obtain ⟨tw,g,ht,hg,hw⟩ := polynomial_stream (fun n => max (budget n) (m n)) (hb.max hm)
  let scratch n := max (g n) (budget n)
  have hs : PolynomiallyBounded scratch := hg.max hb
  let t n := (256 * (2 * ((m n) + 1) + 3) + (2 * ((m n) + 1) + 3) + (mvBitT (m n) (m n) +
      (preTX (budget n) + ((tw n) + postBT (lenPK (cap n) (cfg n)) (lenT (degree n) (modulusBits n) (digits n)) (offWk (cap n) (cfg n)) (lenZ (cfg n)) (degree n) (modulusBits n) (digits n) (scratch n)))))
  let o n := (scratch n) + 1 + lenPK (cap n) (cfg n) + 1 + lenT (degree n) (modulusBits n) (digits n) + 1 + 1 + 1 + lenPK (cap n) (cfg n) + 1 + lenT (degree n) (modulusBits n) (digits n)
  have clock : PolynomiallyBounded t := by
    simp only [t, preTX, preTCX, postBT, postCT, gadBT, gadCT, skipT, wTX, getT, prefT, mvBitT, postTmpl,
      postTmplC, tmplT, forT, loopT, stepT, Prod.snd]
    first | fun_prop | block_poly
  have space : PolynomiallyBounded o := by
    simp only [o, postCG]
    first | fun_prop | block_poly
  refine ⟨t,o,clock,space,fun n l hl => ?_⟩
  have input (i : Fin 256) : wfIn (budget n) (m n) i ≤ max (budget n) (m n) := by
    simp only [wfIn, io2]; split_ifs <;> omega
  have H := hw n _ input
  have post : tmplMax (postTmpl (degree n) (modulusBits n) (digits n)) ≤ budget n := by unfold budget keyBudget; omega
  have phase := ph_bfX (hk := cap n) (c := cfg n) (X := budget n) (Lw := budget n)
    (a := m n) (LF := m n) (Tw := tw n) (Gw := scratch n) (Mβ := m n)
    H.1 (fun i => (H.2 i).trans (le_max_left ..))
    (by unfold budget keyBudget; omega)
    (by unfold budget keyBudget; omega)
    (by unfold budget keyBudget; omega)
    (by unfold budget keyBudget; omega)
    (by unfold budget keyBudget; omega)
    (by unfold budget keyBudget; omega)
    (fun x hx => ((le_tmplMax _ x hx).trans post).trans (le_max_right ..)) (hl 0) (hl 1) hl
  exact phase l le_rfl

theorem polynomial_cfX : PolyRun (fun n => cfX (cap n) (cfg n) (stream n)) := by
  intro m hm
  let budget n := decBudget n (m n)
  have hb : PolynomiallyBounded budget := decBudget_poly hm
  obtain ⟨tw,g,ht,hg,hw⟩ := polynomial_stream (fun n => max (budget n) (m n)) (hb.max hm)
  let scratch n := max (g n) (budget n)
  have hs : PolynomiallyBounded scratch := hg.max hb
  let t n := (256 * (2 * ((m n) + 1) + 3) + (2 * ((m n) + 1) + 3) + (mvBitT (m n) (m n) +
      (preTCX (budget n) + ((tw n) + postCT (lenPK (cap n) (cfg n)) (lenKA (cap n) (cfg n)) ((degree n) * (modulusBits n)) (offWk (cap n) (cfg n))
        (nJ (N := (degree n)) (cap n) * (lenZ (cfg n) + RingBTVW.rowL (degree n) (modulusBits n) (digits n))) (lenZ (cfg n)) (degree n) (modulusBits n) (digits n) (lenZ (cfg n))
        (RingBTVW.rowL (degree n) (modulusBits n) (digits n)) (nJ (N := (degree n)) (cap n)) (scratch n)))))
  let o n := postCG (lenPK (cap n) (cfg n)) (lenKA (cap n) (cfg n)) ((degree n) * (modulusBits n))
        (nJ (N := (degree n)) (cap n) * (lenZ (cfg n) + RingBTVW.rowL (degree n) (modulusBits n) (digits n))) (degree n) (modulusBits n) (digits n) (nJ (N := (degree n)) (cap n))
        (RingBTVW.rowL (degree n) (modulusBits n) (digits n)) (scratch n)
  have clock : PolynomiallyBounded t := by
    dsimp only [t, mvBitT]
    block_poly
  have space : PolynomiallyBounded o := by
    dsimp only [o]
    block_poly
  refine ⟨t,o,clock,space,fun n l hl => ?_⟩
  have input (i : Fin 256) : wfIn (budget n) (m n) i ≤ max (budget n) (m n) := by
    simp only [wfIn, io2]; split_ifs <;> omega
  have H := hw n _ input
  have post : tmplMax (postTmplC (degree n) (modulusBits n) (digits n) (lenZ (cfg n)) (rowL (degree n) (modulusBits n) (digits n)) (nJ (N := degree n) (cap n))) ≤ budget n := by unfold budget decBudget; omega
  have phase := ph_cfX (hk := cap n) (c := cfg n) (X := budget n) (Lw := budget n)
    (a := m n) (LF := m n) (Tw := tw n) (Gw := scratch n) (Mβ := m n)
    H.1 (fun i => (H.2 i).trans (le_max_left ..))
    (by unfold budget decBudget; omega)
    (by unfold budget decBudget; omega)
    (by unfold budget decBudget; omega)
    (by unfold budget decBudget; omega)
    (by unfold budget decBudget; omega)
    (fun x hx => ((le_tmplMax _ x hx).trans post).trans (le_max_right ..)) (hl 0) (hl 1) hl
  exact phase l le_rfl

end AdvancedEncryption.RingBTVW.Family
