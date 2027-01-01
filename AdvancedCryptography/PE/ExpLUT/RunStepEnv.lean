import SigabaNeoStd.Circuit.Run.Bounds
import PE.ExpLUT.RunStepBody
import PE.ExpLUT.Spec

/-!
# Buffers and sizes for the safety proofs

The buffers of `explutCircuit S` (`bufsf_*`, by `rfl`), and the tactic `sf_arith` for the
inequalities between sizes that `Safe` produces.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit

section Buffers

variable (S : ℕ)

@[simp] theorem bufsf_sin : (explutCircuit S).buffer? "sin" = some ⟨"sin", 1, 1⟩ := rfl
@[simp] theorem bufsf_sout : (explutCircuit S).buffer? "sout" = some ⟨"sout", (.add (.add (.mul 2 "Lmpk") (.mul 2 "Lmsk")) 2), 1⟩ := rfl
@[simp] theorem bufsf_ein : (explutCircuit S).buffer? "ein" = some ⟨"ein", "Ein", 1⟩ := rfl
@[simp] theorem bufsf_eout : (explutCircuit S).buffer? "eout" = some ⟨"eout", (.add (.mul 2 "Lct") 1), 1⟩ := rfl
@[simp] theorem bufsf_kin : (explutCircuit S).buffer? "kin" = some ⟨"kin", "Kin", 1⟩ := rfl
@[simp] theorem bufsf_kout : (explutCircuit S).buffer? "kout" = some ⟨"kout", (.add (.mul 2 "Lsk") 1), 1⟩ := rfl
@[simp] theorem bufsf_din : (explutCircuit S).buffer? "din" = some ⟨"din", "Din", 1⟩ := rfl
@[simp] theorem bufsf_dout : (explutCircuit S).buffer? "dout" = some ⟨"dout", 3, 1⟩ := rfl
@[simp] theorem bufsf_xlen : (explutCircuit S).buffer? "xlen" = some ⟨"xlen", 1, "Wl"⟩ := rfl
@[simp] theorem bufsf_klen : (explutCircuit S).buffer? "klen" = some ⟨"klen", 1, "Wl"⟩ := rfl
@[simp] theorem bufsf_dlen : (explutCircuit S).buffer? "dlen" = some ⟨"dlen", 1, "Wl"⟩ := rfl
@[simp] theorem bufsf_klo : (explutCircuit S).buffer? "klo" = some ⟨"klo", 1, "Wl"⟩ := rfl
@[simp] theorem bufsf_flen : (explutCircuit S).buffer? "flen" = some ⟨"flen", 1, "Wl"⟩ := rfl
@[simp] theorem bufsf_fok : (explutCircuit S).buffer? "fok" = some ⟨"fok", 1, 1⟩ := rfl
@[simp] theorem bufsf_tok : (explutCircuit S).buffer? "tok" = some ⟨"tok", 1, 1⟩ := rfl
@[simp] theorem bufsf_vok : (explutCircuit S).buffer? "vok" = some ⟨"vok", 1, 1⟩ := rfl
@[simp] theorem bufsf_zbit : (explutCircuit S).buffer? "zbit" = some ⟨"zbit", 1, 1⟩ := rfl
@[simp] theorem bufsf_mu : (explutCircuit S).buffer? "mu" = some ⟨"mu", 1, 1⟩ := rfl
@[simp] theorem bufsf_wM : (explutCircuit S).buffer? "wM" = some ⟨"wM", "Lmsk", 1⟩ := rfl
@[simp] theorem bufsf_wS : (explutCircuit S).buffer? "wS" = some ⟨"wS", "Lsk", 1⟩ := rfl
@[simp] theorem bufsf_wC : (explutCircuit S).buffer? "wC" = some ⟨"wC", "Lct", 1⟩ := rfl
@[simp] theorem bufsf_wT : (explutCircuit S).buffer? "wT" = some ⟨"wT", "Lt", 1⟩ := rfl
@[simp] theorem bufsf_wX : (explutCircuit S).buffer? "wX" = some ⟨"wX", "Lx", 1⟩ := rfl
@[simp] theorem bufsf_wU : (explutCircuit S).buffer? "wU" = some ⟨"wU", 1, 1⟩ := rfl
@[simp] theorem bufsf_xb : (explutCircuit S).buffer? "xb" = some ⟨"xb", .kappa, 8⟩ := rfl
@[simp] theorem bufsf_tab : (explutCircuit S).buffer? "tab" = some ⟨"tab", (.mul .kappa "W"), "b"⟩ := rfl
@[simp] theorem bufsf_mode : (explutCircuit S).buffer? "mode" = some ⟨"mode", .kappa, 1⟩ := rfl
@[simp] theorem bufsf_mpk : (explutCircuit S).buffer? "mpk" = some ⟨"mpk", (.mul "P" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_tr : (explutCircuit S).buffer? "tr" = some ⟨"tr", (.mul "Tn" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_ct : (explutCircuit S).buffer? "ct" = some ⟨"ct", (.mul "Cc" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_key : (explutCircuit S).buffer? "key" = some ⟨"key", (.mul "KC" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_one : (explutCircuit S).buffer? "one" = some ⟨"one", "N", "K"⟩ := rfl
@[simp] theorem bufsf_r1 : (explutCircuit S).buffer? "r1" = some ⟨"r1", "N", "K"⟩ := rfl
@[simp] theorem bufsf_acc : (explutCircuit S).buffer? "acc" = some ⟨"acc", "N", "K"⟩ := rfl
@[simp] theorem bufsf_e10 : (explutCircuit S).buffer? "e10" = some ⟨"e10", (.mul 2 "N"), "K"⟩ := rfl
@[simp] theorem bufsf_e01 : (explutCircuit S).buffer? "e01" = some ⟨"e01", (.mul 2 "N"), "K"⟩ := rfl
@[simp] theorem bufsf_sv : (explutCircuit S).buffer? "sv" = some ⟨"sv", (.mul 2 "N"), "K"⟩ := rfl
@[simp] theorem bufsf_sw : (explutCircuit S).buffer? "sw" = some ⟨"sw", (.mul 2 "N"), "K"⟩ := rfl
@[simp] theorem bufsf_g0 : (explutCircuit S).buffer? "g0" = some ⟨"g0", (.mul "C2" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_g1 : (explutCircuit S).buffer? "g1" = some ⟨"g1", (.mul "C2" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_x1 : (explutCircuit S).buffer? "x1" = some ⟨"x1", (.mul "C2" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_x2 : (explutCircuit S).buffer? "x2" = some ⟨"x2", (.mul "C2" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_x3 : (explutCircuit S).buffer? "x3" = some ⟨"x3", (.mul "C2" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_g2 : (explutCircuit S).buffer? "g2" = some ⟨"g2", (.mul "C2" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_ck : (explutCircuit S).buffer? "ck" = some ⟨"ck", (.mul "C2" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_ccur : (explutCircuit S).buffer? "ccur" = some ⟨"ccur", (.mul "C2" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_Acur : (explutCircuit S).buffer? "Acur" = some ⟨"Acur", (.mul "M4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_Ak : (explutCircuit S).buffer? "Ak" = some ⟨"Ak", (.mul "M4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_Mid : (explutCircuit S).buffer? "Mid" = some ⟨"Mid", (.mul "M4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_Gc : (explutCircuit S).buffer? "Gc" = some ⟨"Gc", (.mul "M4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_Cm : (explutCircuit S).buffer? "Cm" = some ⟨"Cm", (.mul "M4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_aG : (explutCircuit S).buffer? "aG" = some ⟨"aG", (.mul "M4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_tA : (explutCircuit S).buffer? "tA" = some ⟨"tA", (.mul "M4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_zero : (explutCircuit S).buffer? "zero" = some ⟨"zero", (.mul (.add "M4" "W") "N"), "K"⟩ := rfl
@[simp] theorem bufsf_VA : (explutCircuit S).buffer? "VA" = some ⟨"VA", (.mul "G4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_VM : (explutCircuit S).buffer? "VM" = some ⟨"VM", (.mul "G4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_VC : (explutCircuit S).buffer? "VC" = some ⟨"VC", (.mul "G4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_VG : (explutCircuit S).buffer? "VG" = some ⟨"VG", (.mul "G4" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_big : (explutCircuit S).buffer? "big" = some ⟨"big", (.mul "CD" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_big2 : (explutCircuit S).buffer? "big2" = some ⟨"big2", (.mul "CD" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_Ar : (explutCircuit S).buffer? "Ar" = some ⟨"Ar", (.mul (.mul "W" "M4") "N"), "K"⟩ := rfl
@[simp] theorem bufsf_cr : (explutCircuit S).buffer? "cr" = some ⟨"cr", (.mul (.mul "W" "C2") "N"), "K"⟩ := rfl
@[simp] theorem bufsf_coef : (explutCircuit S).buffer? "coef" = some ⟨"coef", (.mul "W" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_yk : (explutCircuit S).buffer? "yk" = some ⟨"yk", (.mul "W" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_gk : (explutCircuit S).buffer? "gk" = some ⟨"gk", (.mul "W" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_tg : (explutCircuit S).buffer? "tg" = some ⟨"tg", (.mul "W" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_zk : (explutCircuit S).buffer? "zk" = some ⟨"zk", (.mul (.mul "W" "K") "N"), "K"⟩ := rfl
@[simp] theorem bufsf_sB : (explutCircuit S).buffer? "sB" = some ⟨"sB", (.mul "BC" "N"), "K"⟩ := rfl
@[simp] theorem bufsf_sT : (explutCircuit S).buffer? "sT" = some ⟨"sT", (.mul "Tn" "N"), "K"⟩ := rfl

end Buffers

theorem buffers_explutCircuit (S : ℕ) : (explutCircuit S).buffers = explutRaw.buffers := rfl

theorem noBufVar_i (S : ℕ) : NoBufVar (explutCircuit S) "i" := by
  unfold NoBufVar; rw [buffers_explutCircuit]; decide
theorem noBufVar_j (S : ℕ) : NoBufVar (explutCircuit S) "j" := by
  unfold NoBufVar; rw [buffers_explutCircuit]; decide
theorem noBufVar_k (S : ℕ) : NoBufVar (explutCircuit S) "k" := by
  unfold NoBufVar; rw [buffers_explutCircuit]; decide
theorem noBufVar_t (S : ℕ) : NoBufVar (explutCircuit S) "t" := by
  unfold NoBufVar; rw [buffers_explutCircuit]; decide

/-- The equations of the named sizes, down to `K`, `N`, `b`, `mb`, `κ` and the word lengths. -/
macro "sf_env" : tactic => `(tactic| simp only [env_C2, env_M4, env_G4, env_AD, env_CD, env_BC,
  env_oH, env_oa, env_oA0, env_oAin, env_oAaut, env_od, env_P, env_ch, env_cca, env_ccb, env_cci,
  env_cc0, env_ccm, env_Cc, env_kE, env_kL, env_KC, env_RB, env_Lmpk, env_LT, env_Lmsk, env_Lct,
  env_Lkey, env_Lsk, env_Tn, env_J2, env_W] at *)

/-- An inequality between sizes, inside loops. -/
macro "sf_arith" : tactic => `(tactic| ((try sf_env) <;> (sf_pow; sf_subst; (try ring_nf at *) <;> omega)))

/-- Unfold `Safe` for nodes of `explutCircuit S` and prove the size inequalities. -/
macro "sf_safe" : tactic => `(tactic| (
  simp only [SafeAll, Safe, List.map_cons, List.map_nil, Size.eval, outShape_RAdd, outShape_RSub, outShape_MatMulT, outShape_VecMat, outShape_Aut, outShape_GInvT, outShape_GDec, outShape_ScaleG, outShape_MonoMul, outShape_EncBit, outShape_LutCoefs, outShape_Decode, outShape_Mask, outShape_SampleGaussian, outShape_Pack, outShape_Unpack, outShape_Frame, outShape_Const, outShape_RotBlocks, outShape_Field, outShape_TableParse, true_and, and_true,
    noBufVar_i, noBufVar_j, noBufVar_k, noBufVar_t]
  simp (config := {decide := true}) only [RAdd, RSub, MatMulT, VecMat, Aut, GInvT, GDec, ScaleG, MonoMul, EncBit, LutCoefs, Decode, Mask, SampleGaussian, Pack, Unpack, Frame, Const, RotBlocks, Ops.Field, TableParse,
    List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, InOK, OutOK, MoveOK, OneOK, bufOK_some,
    bufsf_sin, bufsf_sout, bufsf_ein, bufsf_eout, bufsf_kin, bufsf_kout, bufsf_din, bufsf_dout, bufsf_xlen, bufsf_klen, bufsf_dlen, bufsf_klo, bufsf_flen, bufsf_fok, bufsf_tok, bufsf_vok, bufsf_zbit, bufsf_mu, bufsf_wM, bufsf_wS, bufsf_wC, bufsf_wT, bufsf_wX, bufsf_wU, bufsf_xb, bufsf_tab, bufsf_mode, bufsf_mpk, bufsf_tr, bufsf_ct, bufsf_key, bufsf_one, bufsf_r1, bufsf_acc, bufsf_e10, bufsf_e01, bufsf_sv, bufsf_sw, bufsf_g0, bufsf_g1, bufsf_x1, bufsf_x2, bufsf_x3, bufsf_g2, bufsf_ck, bufsf_ccur, bufsf_Acur, bufsf_Ak, bufsf_Mid, bufsf_Gc, bufsf_Cm, bufsf_aG, bufsf_tA, bufsf_zero, bufsf_VA, bufsf_VM, bufsf_VC, bufsf_VG, bufsf_big, bufsf_big2, bufsf_Ar, bufsf_cr, bufsf_coef, bufsf_yk, bufsf_gk, bufsf_tg, bufsf_zk, bufsf_sB, bufsf_sT, Component.env, lookup_cons_ite, pt, Index.eval, List.sum_nil, List.sum_cons, Size.eval,
    List.map_nil, List.map_cons, zero_add, add_zero, ite_true, ite_false, getD_some_sf,
    List.lookup_nil, le_refl, true_and, and_true, implies_true, Nat.mul_one, Nat.one_mul, bindVar]
  repeat' (first | apply And.intro | intro _ _)
  all_goals sf_arith))

end AdvancedCryptography.ExpLUT.Arch
