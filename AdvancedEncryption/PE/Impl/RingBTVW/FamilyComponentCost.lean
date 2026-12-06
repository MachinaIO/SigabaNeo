import PE.Impl.RingBTVW.Params.FamilyPolynomial
import PE.Impl.RingBTVW.FamilySetupCost
import PE.Impl.RingBTVW.Prog.CompLib

/-! Polynomial clock and word-length bounds for the public, challenge and simulation-data programs. -/

namespace AdvancedEncryption.RingBTVW.Family

open SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Tape SigabaNeo.Tape.XProg
open AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram AdvancedEncryption.PE.Generic
open AdvancedEncryption.RingBTVW.Prog Cslib

private theorem config_columns (n : ℕ) : (config n).d = columns n := rfl
private theorem config_flood (n : ℕ) : (config n).w = floodBits n := rfl

local macro "family_comp_unfold" : tactic => `(tactic| (
  try simp only [timepub3, sizepub3, timepub5, sizepub5, timeChal3, sizeChal3, timechal3Tail,
    sizechal3Tail, timeChal5, sizeChal5, timechal5Tail, sizechal5Tail, timeSd3, sizeSd3, timeSd5,
    sizeSd5, timesdTail, sizesdTail, timeGetB, timeMmB, timeAddB, timeSubB, timeJoinB, timeGadB,
    timeOneB, timePsiCore, timeBjCore, timeTrB, timeSelB, timeHashB, timeFlipB, timeFin, sizeMmB,
    sizeAddB, sizePsiCore, sizeBjCore, sizeTrB, sizeSelB, sizeHashB, sizeGadB, o3B, o3s, o3e0, o3R,
    o3x, o3w, o3p, o3e1, o3e, o3e', o5a, o5z, o5p, o5v, o5va, o5vz, o5vp, o5x, o5u, o5w, o5R, o5e,
    offK, P1, fPsi, fWm, fencLen, wEnc, rmTEnc, rmEnc, matTEnc, eEnc, pkEnc, ctEnc, rowL, fJ, fT, fC,
    fD, fR, Enum.length_prod, len_fin, len_col, len_trap, len_Attr, len_Index,
    len_JC, len_AI, scrL_length, max_self]
  try simp only [config_columns, config_flood]
  fun_prop))

@[fun_prop] theorem poly_sizepub3 : PolynomiallyBounded (fun n => sizepub3 (digit_capacity n) (config n)) := by
  family_comp_unfold

@[fun_prop] theorem poly_sizepub5 : PolynomiallyBounded (fun n => sizepub5 (digit_capacity n) (config n)) := by
  family_comp_unfold

@[fun_prop] theorem poly_sizeChal3 : PolynomiallyBounded (fun n => sizeChal3 (digit_capacity n) (config n)) := by
  family_comp_unfold

@[fun_prop] theorem poly_sizeChal5 : PolynomiallyBounded (fun n => sizeChal5 (digit_capacity n) (config n)) := by
  family_comp_unfold

@[fun_prop] theorem poly_sizeSd3 : PolynomiallyBounded (fun n => sizeSd3 (digit_capacity n) (config n)) := by
  family_comp_unfold

@[fun_prop] theorem poly_sizeSd5 : PolynomiallyBounded (fun n => sizeSd5 (digit_capacity n) (config n)) := by
  family_comp_unfold

@[fun_prop] theorem poly_timepub3 {bound : ℕ → ℕ} (h : PolynomiallyBounded bound) :
    PolynomiallyBounded (fun n => timepub3 (digit_capacity n) (config n) (bound n)) := by
  family_comp_unfold

@[fun_prop] theorem poly_timepub5 {bound : ℕ → ℕ} (h : PolynomiallyBounded bound) :
    PolynomiallyBounded (fun n => timepub5 (digit_capacity n) (config n) (bound n)) := by
  family_comp_unfold

@[fun_prop] theorem poly_timeChal3 {bound : ℕ → ℕ} (h : PolynomiallyBounded bound) :
    PolynomiallyBounded (fun n => timeChal3 (digit_capacity n) (config n) (bound n)) := by
  family_comp_unfold

@[fun_prop] theorem poly_timeChal5 {bound : ℕ → ℕ} (h : PolynomiallyBounded bound) :
    PolynomiallyBounded (fun n => timeChal5 (digit_capacity n) (config n) (bound n)) := by
  family_comp_unfold

@[fun_prop] theorem poly_timeSd3 {bound : ℕ → ℕ} (h : PolynomiallyBounded bound) :
    PolynomiallyBounded (fun n => timeSd3 (digit_capacity n) (config n) (bound n)) := by
  family_comp_unfold

@[fun_prop] theorem poly_timeSd5 {bound : ℕ → ℕ} (h : PolynomiallyBounded bound) :
    PolynomiallyBounded (fun n => timeSd5 (digit_capacity n) (config n) (bound n)) := by
  family_comp_unfold

@[fun_prop] private theorem literal_states {k} (t c : Fin k) {f : ℕ → ℕ}
    (hf : PolynomiallyBounded f) : PolynomiallyBounded (fun n => (natP t c (f n)).size) :=
  PolynomiallyBounded.mono_of_le (g := fun n => 195 * f n + 36) (by fun_prop)
    (fun n => size_natP_le t c _ _ Nat.lt_two_pow_self)

local macro "program_states" : tactic => `(tactic| (
  simp only [trB, selB, hashB, mmB, addB, subB, getB, joinB, gadB, oneB, flipB, size_seq]
  fun_prop))

@[fun_prop] private theorem states_trB {a b c d e : ℕ → ℕ}
    (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) (hc : PolynomiallyBounded c) (hd : PolynomiallyBounded d) (he : PolynomiallyBounded e) :
    PolynomiallyBounded (fun n => (trB (a n) (b n) (c n) (d n) (e n)).size) := by program_states

@[fun_prop] private theorem states_selB {a b : ℕ → ℕ}
    (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) :
    PolynomiallyBounded (fun n => (selB (a n) (b n)).size) := by program_states

@[fun_prop] private theorem states_hashB {a b c d : ℕ → ℕ}
    (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) (hc : PolynomiallyBounded c) (hd : PolynomiallyBounded d) :
    PolynomiallyBounded (fun n => (hashB (a n) (b n) (c n) (d n)).size) := by program_states

@[fun_prop] private theorem states_mmB {a b c d e : ℕ → ℕ}
    (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) (hc : PolynomiallyBounded c) (hd : PolynomiallyBounded d) (he : PolynomiallyBounded e) :
    PolynomiallyBounded (fun n => (mmB (a n) (b n) (c n) (d n) (e n)).size) := by program_states

@[fun_prop] private theorem states_addB {a b c : ℕ → ℕ}
    (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) (hc : PolynomiallyBounded c) :
    PolynomiallyBounded (fun n => (addB (a n) (b n) (c n)).size) := by program_states

@[fun_prop] private theorem states_subB {a b c : ℕ → ℕ}
    (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) (hc : PolynomiallyBounded c) :
    PolynomiallyBounded (fun n => (subB (a n) (b n) (c n)).size) := by program_states

@[fun_prop] private theorem states_getB {a b : ℕ → ℕ}
    (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) :
    PolynomiallyBounded (fun n => (getB (a n) (b n)).size) := by program_states

@[fun_prop] private theorem states_joinB {a b c : ℕ → ℕ}
    (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) (hc : PolynomiallyBounded c) :
    PolynomiallyBounded (fun n => (joinB (a n) (b n) (c n)).size) := by program_states

@[fun_prop] private theorem states_gadB {a b c : ℕ → ℕ}
    (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) (hc : PolynomiallyBounded c) :
    PolynomiallyBounded (fun n => (gadB (a n) (b n) (c n)).size) := by program_states

@[fun_prop] private theorem states_oneB {a b : ℕ → ℕ}
    (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) :
    PolynomiallyBounded (fun n => (oneB (a n) (b n)).size) := by program_states

@[fun_prop] private theorem states_flipB {a b : ℕ → ℕ}
    (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) :
    PolynomiallyBounded (fun n => (flipB (a n) (b n)).size) := by program_states

@[fun_prop] private theorem states_psiCore {a b c d : ℕ → ℕ} (ha : PolynomiallyBounded a)
    (hb : PolynomiallyBounded b) (hc : PolynomiallyBounded c) (hd : PolynomiallyBounded d) :
    PolynomiallyBounded (fun n => (psiCore (a n) (b n) (c n) (d n)).size) := by
  simp only [psiCore, size_seq, size_frame]; fun_prop

@[fun_prop] private theorem states_bjCore {a b c d : ℕ → ℕ} (ha : PolynomiallyBounded a)
    (hb : PolynomiallyBounded b) (hc : PolynomiallyBounded c) (hd : PolynomiallyBounded d) :
    PolynomiallyBounded (fun n => (bjCore (a n) (b n) (c n) (d n)).size) := by
  simp only [bjCore, size_seq, size_frame]; fun_prop

local macro "layout_poly" : tactic => `(tactic| (
  try simp only [preI, fencLen, fixLen, inst3Enc, inst5Enc, sec3Enc, sec5Enc, secIEnc, pubEnc,
    restEnc, coinsEnc, skEnc, keyEnc, wEnc, eEnc, rmTEnc, matTEnc, ctEnc, pkEnc,
    Enum.length_prod, len_fin, len_col, len_trap, len_Attr, len_Index, len_JC, len_AI]
  try simp only [config_columns]
  fun_prop))

@[fun_prop] theorem layout_inst3Enc : PolynomiallyBounded (fun n => fixLen (inst3Enc (N := degree n) (K := modulusBits n) (k := digits n))) := by layout_poly

@[fun_prop] theorem layout_inst5Enc : PolynomiallyBounded (fun n => fixLen (inst5Enc (N := degree n) (K := modulusBits n) (k := digits n) (columns n))) := by layout_poly

@[fun_prop] theorem layout_sec3Enc : PolynomiallyBounded (fun n => fixLen (sec3Enc (digit_capacity n) (config n))) := by layout_poly

@[fun_prop] theorem layout_sec5Enc : PolynomiallyBounded (fun n => fixLen (sec5Enc (digit_capacity n) (config n))) := by layout_poly

@[fun_prop] theorem layout_secIEnc : PolynomiallyBounded (fun n => fixLen (secIEnc (digit_capacity n) (config n))) := by layout_poly

@[fun_prop] theorem layout_pkEnc : PolynomiallyBounded (fun n => fixLen (pkEnc (digit_capacity n) (config n))) := by layout_poly

@[fun_prop] theorem layout_ctEnc : PolynomiallyBounded (fun n => fixLen (ctEnc (digit_capacity n) (config n))) := by layout_poly

@[fun_prop] theorem layout_skEnc : PolynomiallyBounded (fun n => fixLen (skEnc (digit_capacity n) (config n))) := by layout_poly

@[fun_prop] theorem poly_preI : PolynomiallyBounded (fun n => preI (digit_capacity n) (config n)) := by layout_poly

@[fun_prop] theorem poly_offK : PolynomiallyBounded (fun n => offK (digit_capacity n) (config n)) := by
  simp only [offK]; family_comp_unfold

@[fun_prop] theorem poly_sChalI {a b : ℕ → ℕ} (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) :
    PolynomiallyBounded (fun n => sChalI (digit_capacity n) (config n) (a n) (b n)) := by
  simp only [sChalI, offK]; family_comp_unfold

@[fun_prop] theorem poly_timeChalI {a b : ℕ → ℕ} (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) :
    PolynomiallyBounded (fun n => timeChalI (digit_capacity n) (config n) (a n) (b n)) := by
  simp only [timeChalI, tChal, tFlip, tApp, countT, tBit, tMv, tFH]; family_comp_unfold


local macro "block_states" : tactic => `(tactic| (
  with_reducible (repeat' first | apply PolynomiallyBounded.add | apply states_getB | apply states_mmB | apply states_addB | apply states_psiCore | apply states_bjCore | apply states_gadB | apply states_subB | apply states_oneB | apply states_joinB | apply states_trB | apply states_flipB | apply states_selB | apply states_hashB | exact PolynomiallyBounded.const _)
  all_goals family_comp_unfold))

@[fun_prop] theorem states_pub3L :
    PolynomiallyBounded (fun n => (pub3L (digit_capacity n) (config n)).size) := by
  simp only [pub3L, pub3P, pub3Body, lift256, liftP, size_frame, size_seq]
  block_states

@[fun_prop] theorem states_pub5L :
    PolynomiallyBounded (fun n => (pub5L (digit_capacity n) (config n)).size) := by
  simp only [pub5L, pub5P, pub5Body, lift256, liftP, size_frame, size_seq]
  block_states

@[fun_prop] theorem states_chal3L :
    PolynomiallyBounded (fun n => (chal3L (digit_capacity n) (config n)).size) := by
  simp only [chal3L, chal3P, pub3Body, chal3TailBody, lift256, liftP, size_frame, size_seq]
  block_states

@[fun_prop] theorem states_chal5L :
    PolynomiallyBounded (fun n => (chal5L (digit_capacity n) (config n)).size) := by
  simp only [chal5L, chal5P, pub5Body, chal5TailBody, lift256, liftP, size_frame, size_seq]
  block_states

@[fun_prop] theorem states_sd3P :
    PolynomiallyBounded (fun n => (sd3P (digit_capacity n) (config n)).size) := by
  simp only [sd3P, pub3Body, sdTailBody, size_frame, size_seq]
  block_states

@[fun_prop] theorem states_sd5P :
    PolynomiallyBounded (fun n => (sd5P (digit_capacity n) (config n)).size) := by
  simp only [sd5P, pub5Body, sdTailBody, size_frame, size_seq]
  block_states

@[fun_prop] theorem states_chalIL2 :
    PolynomiallyBounded (fun n => (chalIL2 (digit_capacity n) (config n)).size) := by
  simp only [chalIL2, chalIL, chalIP, chalBodyP, dropF, flipP, withCount, forN, lift256, lift82, liftP, size_frame, size_seq, size_loop, size_ifBit]
  block_states

end AdvancedEncryption.RingBTVW.Family
