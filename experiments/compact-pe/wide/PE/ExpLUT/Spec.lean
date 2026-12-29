import SigabaNeo.Trusted.Paper.Term
import PE.ExpLUT.Words
import PE.ExpLUT.RunSizes
import PE.ExpLUT.Laws
import PE.ExpLUT.KeyGen
import PE.ExpLUT.Samplers
import PE.ExpLUT.Predicate

/-!
# The specifications of the ExpLUT circuit

The law of each algorithm of `explut` (`PE.ExpLUT.Circuit`), run as a program without oracles
(`Program.run`), in terms of the scheme at the dimensions `D = dims S κ` (`S` the problem's width)
composed with the word encoders of `PE.ExpLUT.Words`.

* **Sizes.** `env_X`: the defining equation of every named size of the circuit; `envD_*`: the sizes
  are the dimensions of `PE.ExpLUT.Dims` (`N`, `K`, `b`, `m̄`, `eta`, the flooding, shift and box
  bits) and the word lengths are those of `Words` (`envD_Lmpk`, `envD_Lmsk`, `envD_Lct`,
  `envD_Lsk`).
* **Laws used by the circuit.** The circuit draws its "uniform" ring elements with `unifRing`
  (`Samplers`, `N K` coins, within `N / 2^K` of uniform, `closeTo_unifRingLaw`), not exactly
  uniform ones; so `setupLawU` and `ctUU` are `setupLaw` and the simulator's `ctU` with every
  uniform ring element drawn from a law `U`. At `U = uniformOfFintype` they are exactly the
  scheme's laws; the circuit's specs use `U = unifRingLaw`. The other laws are the scheme's exactly:
  `χT`, `χs`, `χe`, `χfl`, `Big`, `Small`, `dec` of `Samplers`.
* **Specs.** `SetupSpec`, `EncSpec`, `KeyGenSpec` (table words, `κ = t + 1`), `KeyGenBadSpec`
  (any other input: the empty key word), `DecSpec` (well-formed input), `DecBadSpec` (malformed
  input: the bit `false`), `SimSpec` (any input: a `U`-uniform ciphertext).
* `dec_deterministic`: the decryption program calls no randomized Component (decided).
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit Cslib Cslib.Probability Dim Matrix
open AdvancedCryptography.PE.BranchingProgram

/-! ### Sizes -/

/-- The sizes of the circuit at the width `S`. -/
noncomputable abbrev envG (S κ : ℕ) : String → ℕ := (explutCircuit S).sizeEnv κ

section Env

variable (S κ : ℕ)

set_option maxRecDepth 100000

theorem env_S : envG S κ "S" = S :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "S") rfl).trans rfl

theorem env_b : envG S κ "b" = Nat.clog 2 (envG S κ "S" * 256) :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "b") rfl).trans rfl

theorem env_W : envG S κ "W" = 2 ^ envG S κ "b" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "W") rfl).trans rfl

theorem env_u : envG S κ "u" = (envG S κ "b" + 16) * (κ + 1) :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "u") rfl).trans rfl

/-- The ring exponent displayed in the verified parameter header. -/
def paperExponent {Γ : SigabaNeo.Paper.Scope} (b k : SigabaNeo.Paper.Term Γ ℕ) :
    SigabaNeo.Paper.Term Γ ℕ :=
  .add (.add (.add b .one) (.mul (.nat 2) (.clog (.add k .one))))
    (.clog (.add (.clog (.add k .one)) .one))

theorem env_e : envG S κ "e" = envG S κ "b" + 1 + 2 * Nat.clog 2 (κ + 1) + Nat.clog 2 (Nat.clog 2 (κ + 1) + 1) :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "e") rfl).trans rfl

theorem env_N : envG S κ "N" = 2 ^ envG S κ "e" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "N") rfl).trans rfl

theorem env_NW : envG S κ "NW" =
    2 ^ (1 + 2 * Nat.clog 2 (κ + 1) + Nat.clog 2 (Nat.clog 2 (κ + 1) + 1)) :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "NW") rfl).trans rfl

theorem env_K : envG S κ "K" = 8 * (envG S κ "u" * (envG S κ "b" + 16 + 4 * Nat.clog 2 (κ + 1))) :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "K") rfl).trans rfl

theorem env_mb : envG S κ "mb" = 3 * (envG S κ "N" * envG S κ "K") + 408 * envG S κ "u" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "mb") rfl).trans rfl

theorem env_fl : envG S κ "fl" = 16 * envG S κ "u" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "fl") rfl).trans rfl

theorem env_shB : envG S κ "shB" = 3 * (envG S κ "u" * (envG S κ "b" + 16 + 4 * Nat.clog 2 (κ + 1))) :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "shB") rfl).trans rfl

theorem env_bxB : envG S κ "bxB" = 4 * (envG S κ "u" * (envG S κ "b" + 16 + 4 * Nat.clog 2 (κ + 1))) :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "bxB") rfl).trans rfl

theorem env_eta : envG S κ "eta" = 16 :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "eta") rfl).trans rfl

theorem env_C2 : envG S κ "C2" = 2 * envG S κ "K" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "C2") rfl).trans rfl

theorem env_M4 : envG S κ "M4" = 4 * envG S κ "K" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "M4") rfl).trans rfl

theorem env_G4 : envG S κ "G4" = 4 * envG S κ "K" * envG S κ "K" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "G4") rfl).trans rfl

theorem env_AD : envG S κ "AD" = 16 * envG S κ "K" * envG S κ "K" * envG S κ "K" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "AD") rfl).trans rfl

theorem env_CD : envG S κ "CD" = 8 * envG S κ "K" * envG S κ "K" * envG S κ "K" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "CD") rfl).trans rfl

theorem env_J2 : envG S κ "J2" = 2 * envG S κ "b" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "J2") rfl).trans rfl

theorem env_BC : envG S κ "BC" = envG S κ "mb" + envG S κ "K" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "BC") rfl).trans rfl

theorem env_oH : envG S κ "oH" = 2 * envG S κ "BC" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "oH") rfl).trans rfl

theorem env_oa : envG S κ "oa" = envG S κ "oH" + envG S κ "J2" * envG S κ "M4" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "oa") rfl).trans rfl

theorem env_oA0 : envG S κ "oA0" = envG S κ "oa" + κ * envG S κ "C2" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "oA0") rfl).trans rfl

theorem env_oAin : envG S κ "oAin" = envG S κ "oA0" + envG S κ "M4" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "oAin") rfl).trans rfl

theorem env_oAaut : envG S κ "oAaut" = envG S κ "oAin" + κ * envG S κ "AD" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "oAaut") rfl).trans rfl

theorem env_od : envG S κ "od" = envG S κ "oAaut" + envG S κ "b" * envG S κ "AD" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "od") rfl).trans rfl

theorem env_P : envG S κ "P" = envG S κ "od" + 2 :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "P") rfl).trans rfl

theorem env_Tn : envG S κ "Tn" = envG S κ "mb" * envG S κ "K" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "Tn") rfl).trans rfl

theorem env_ch : envG S κ "ch" = envG S κ "BC" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "ch") rfl).trans rfl

theorem env_cca : envG S κ "cca" = envG S κ "ch" + envG S κ "J2" * envG S κ "C2" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "cca") rfl).trans rfl

theorem env_ccb : envG S κ "ccb" = envG S κ "cca" + envG S κ "b" * envG S κ "CD" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "ccb") rfl).trans rfl

theorem env_cci : envG S κ "cci" = envG S κ "ccb" + κ * envG S κ "C2" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "cci") rfl).trans rfl

theorem env_cc0 : envG S κ "cc0" = envG S κ "cci" + κ * envG S κ "CD" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "cc0") rfl).trans rfl

theorem env_ccm : envG S κ "ccm" = envG S κ "cc0" + envG S κ "C2" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "ccm") rfl).trans rfl

theorem env_Cc : envG S κ "Cc" = envG S κ "ccm" + 1 :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "Cc") rfl).trans rfl

theorem env_kE : envG S κ "kE" = envG S κ "W" * envG S κ "BC" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "kE") rfl).trans rfl

theorem env_kL : envG S κ "kL" = envG S κ "kE" + envG S κ "W" * envG S κ "J2" * envG S κ "C2" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "kL") rfl).trans rfl

theorem env_KC : envG S κ "KC" = envG S κ "kL" + envG S κ "C2" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "KC") rfl).trans rfl

theorem env_RB : envG S κ "RB" = envG S κ "N" * envG S κ "K" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "RB") rfl).trans rfl

theorem env_Lmpk : envG S κ "Lmpk" = envG S κ "P" * envG S κ "RB" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "Lmpk") rfl).trans rfl

theorem env_LT : envG S κ "LT" = envG S κ "Tn" * envG S κ "RB" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "LT") rfl).trans rfl

theorem env_Lmsk : envG S κ "Lmsk" = envG S κ "Lmpk" + envG S κ "LT" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "Lmsk") rfl).trans rfl

theorem env_Lct : envG S κ "Lct" = envG S κ "Cc" * envG S κ "RB" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "Lct") rfl).trans rfl

theorem env_Lkey : envG S κ "Lkey" = envG S κ "KC" * envG S κ "RB" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "Lkey") rfl).trans rfl

theorem env_Lsk : envG S κ "Lsk" = envG S κ "Lmpk" + envG S κ "Lkey" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "Lsk") rfl).trans rfl

theorem env_Lg : envG S κ "Lg" = 4 * κ + 3 :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "Lg") rfl).trans rfl

theorem env_Lx : envG S κ "Lx" = 8 * κ :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "Lx") rfl).trans rfl

theorem env_Lt : envG S κ "Lt" = κ * envG S κ "W" * envG S κ "b" + envG S κ "W" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "Lt") rfl).trans rfl

theorem env_Ein : envG S κ "Ein" = 2 * envG S κ "Lg" + 2 * envG S κ "Lmpk" + 2 * envG S κ "Lx" + 7 :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "Ein") rfl).trans rfl

theorem env_Kin : envG S κ "Kin" = 2 * envG S κ "Lg" + 2 * envG S κ "Lmsk" + 2 * envG S κ "Lt" + 4 :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "Kin") rfl).trans rfl

theorem env_Din : envG S κ "Din" = 2 * envG S κ "Lg" + 2 * envG S κ "Lsk" + 2 * envG S κ "Lt" + 2 * envG S κ "Lct" + 5 :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "Din") rfl).trans rfl

theorem env_Wl : envG S κ "Wl" = Nat.clog 2 (envG S κ "Ein" + envG S κ "Kin" + envG S κ "Din") + 1 :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "Wl") rfl).trans rfl

theorem env_fb : envG S κ "fb" = 2 ^ Nat.clog 2 (κ + 1) :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "fb") rfl).trans rfl

theorem env_fd : envG S κ "fd" = 2 ^ (envG S κ "b" + 1 + Nat.clog 2 (Nat.clog 2 (κ + 1) + 1)) :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "fd") rfl).trans rfl

theorem env_fm : envG S κ "fm" = envG S κ "fb" * envG S κ "fd" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "fm") rfl).trans rfl

theorem env_fa : envG S κ "fa" = 2 * envG S κ "fm" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "fa") rfl).trans rfl

theorem env_fp : envG S κ "fp" = 2 * envG S κ "fa" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "fp") rfl).trans rfl

theorem env_ft : envG S κ "ft" = 2 * envG S κ "fb" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "ft") rfl).trans rfl

theorem env_fs : envG S κ "fs" = 2 * envG S κ "fd" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "fs") rfl).trans rfl

theorem env_flg : envG S κ "flg" = Nat.clog 2 (κ + 1) + 1 :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "flg") rfl).trans rfl


/-- The sizes of `explut` are those of `explutCircuit` at the problem's width. -/
theorem explut_sizeEnv : explut.sizeEnv κ = envG Growing.width κ := rfl

theorem envD_b : envG S κ "b" = (dims S κ).b := by rw [env_b, env_S]; rfl

theorem envD_W : envG S κ "W" = 2 ^ (dims S κ).b := by rw [env_W, envD_b]

theorem envD_N : envG S κ "N" = (dims S κ).N := by rw [env_N, env_e, envD_b]; rfl

theorem envD_u : envG S κ "u" = unit S κ := by rw [env_u, envD_b]; rfl

theorem envD_K : envG S κ "K" = (dims S κ).K := by
  rw [env_K, envD_u, envD_b]; rfl

theorem envD_mb : envG S κ "mb" = (dims S κ).mb := by
  rw [env_mb, envD_N, envD_K, envD_u]; rfl

theorem envD_eta : envG S κ "eta" = Samplers.eta S κ := by rw [env_eta]; rfl

theorem envD_fl : envG S κ "fl" = floodBits S κ := by rw [env_fl, envD_u]; rfl

theorem envD_shB : envG S κ "shB" = shiftBits S κ := by
  rw [env_shB, envD_u, envD_b]; rfl

theorem envD_bxB : envG S κ "bxB" = boxBits S κ := by
  rw [env_bxB, envD_u, envD_b]; rfl

/-- Every size of the circuit in terms of `b`, `N`, `K`, `m̄`. -/
theorem envD_RB : envG S κ "RB" = (dims S κ).N * (dims S κ).K := by
  rw [env_RB, envD_N, envD_K]

theorem envD_P : envG S κ "P" = nMPK (dims S κ) κ := by
  simp only [env_P, env_od, env_oAaut, env_oAin, env_oA0, env_oa, env_oH, env_BC, env_J2, env_M4,
    env_C2, env_AD, envD_K, envD_mb, envD_b, nMPK]; ring

theorem envD_Cc : envG S κ "Cc" = nCT (dims S κ) κ := by
  simp only [env_Cc, env_ccm, env_cc0, env_cci, env_ccb, env_cca, env_ch, env_BC, env_J2, env_C2,
    env_CD, envD_K, envD_mb, envD_b, nCT]; ring

theorem envD_KC : envG S κ "KC" = nKey (dims S κ) := by
  simp only [env_KC, env_kL, env_kE, env_BC, env_J2, env_C2, envD_W, envD_K, envD_mb, envD_b, nKey]

theorem envD_Lmpk : envG S κ "Lmpk" = nMPK (dims S κ) κ * ((dims S κ).N * (dims S κ).K) := by
  rw [env_Lmpk, envD_P, envD_RB]

theorem envD_Lmsk : envG S κ "Lmsk" =
    (nMPK (dims S κ) κ + (dims S κ).mb * (dims S κ).K) * ((dims S κ).N * (dims S κ).K) := by
  rw [env_Lmsk, envD_Lmpk, env_LT, env_Tn, envD_mb, envD_K, envD_RB]; ring

theorem envD_Lct : envG S κ "Lct" = nCT (dims S κ) κ * ((dims S κ).N * (dims S κ).K) := by
  rw [env_Lct, envD_Cc, envD_RB]

theorem envD_Lsk : envG S κ "Lsk" =
    (nMPK (dims S κ) κ + nKey (dims S κ)) * ((dims S κ).N * (dims S κ).K) := by
  rw [env_Lsk, envD_Lmpk, env_Lkey, envD_KC, envD_RB]; ring

end Env

/-! ### The words have the lengths of the circuit's buffers -/

section WordLengths

variable (S κ : ℕ)

theorem length_mpkWord (m : MPKt (dims S κ) κ) : (mpkWord (dims S κ) m).length = envG S κ "Lmpk" := by
  rw [envD_Lmpk, mpkWord, length_ringsWord, length_mpkList]

theorem length_mskWord (m : MSKt (dims S κ) κ) : (mskWord (dims S κ) m).length = envG S κ "Lmsk" := by
  rw [envD_Lmsk, mskWord, length_ringsWord, length_mskList]

theorem length_ctWord (c : CTt (dims S κ) κ) : (ctWord (dims S κ) c).length = envG S κ "Lct" := by
  rw [envD_Lct, ctWord, length_ringsWord, length_ctList]

theorem length_skWord (m : MPKt (dims S κ) κ) (k : Keyt (dims S κ)) :
    (skWord (dims S κ) m k).length = envG S κ "Lsk" := by
  rw [envD_Lsk, skWord, length_ringsWord, List.length_append, length_mpkList, length_keyList]

end WordLengths

/-! ### The laws of the circuit's random choices -/

section Laws

variable (D : Dims) (κ : ℕ)

/-- `n`-fold independent copies over a finite index. -/
noncomputable abbrev fam {α : Type} [Finite α] (P : PMF α) (ι : Type) [Fintype ι] : PMF (ι → α) :=
  PMF.pi fun _ : ι => P

/-- The coins of `Setup` with every uniform ring element drawn from `U` (in the order of
`setupCoinsLaw`, which is also the order of the circuit's samplers). -/
noncomputable def setupCoinsLawU (U χT : PMF (Rg D)) :
    PMF (SetupCoins (setting D) (Wb D) (Jh D) (Pos κ)) :=
  (fam U (Wb D)).bind fun Abar =>
  (fam (fam χT (Fin (setting D).τ)) (Wb D)).bind fun T =>
  (fam U (BCol (Wb D) (setting D).τ)).bind fun B2 =>
  (fam (fam (fam U (Col (setting D).τ)) (Fin 2)) (Jh D)).bind fun H =>
  (fam (fam U (Col (setting D).τ)) (Pos κ)).bind fun a =>
  (fam (fam U (Col (setting D).τ)) (Fin 2)).bind fun A0 =>
  (fam (fam (fam (fam U (Col (setting D).τ)) (Fin 2)) (Dig (setting D).τ)) (Pos κ)).bind fun Ain =>
  (fam (fam (fam (fam U (Col (setting D).τ)) (Fin 2)) (Dig (setting D).τ)) (Fin (setting D).b)).bind
    fun Aaut =>
  (fam U (Fin 2)).map fun d => ⟨Abar, T, B2, H, a, A0, Ain, Aaut, d⟩

/-- `Setup` with every uniform ring element drawn from `U`. -/
noncomputable def setupLawU (U χT : PMF (Rg D)) :
    PMF (MPKt D κ × MSKt D κ) :=
  (setupCoinsLawU D κ U χT).map setup

/-- The simulator's ciphertext with every ring element drawn from `U` (in the order of `ctU`). -/
noncomputable def ctUU (U : PMF (Rg D)) : PMF (CTt D κ) :=
  (fam U (BCol (Wb D) (setting D).τ)).bind fun b =>
  (fam (fam U (Col (setting D).τ)) (Jh D)).bind fun h =>
  U.bind fun cm =>
  (fam (fam U (Col (setting D).τ)) (Pos κ)).bind fun cb =>
  (fam U (Col (setting D).τ)).bind fun c0 =>
  (fam (fam (fam U (Col (setting D).τ)) (Dig (setting D).τ)) (Pos κ)).bind fun cin =>
  (fam (fam (fam U (Col (setting D).τ)) (Dig (setting D).τ)) (Fin (setting D).b)).map fun caut =>
    ⟨b, h, caut, cb, cin, c0, cm⟩

end Laws

/-! ### The specifications -/

/-- The parameters every algorithm receives first: `(1^κ, 1^κ, [])`. -/
def given (κ : ℕ) : List Bool := encodeTuple [List.replicate κ true, List.replicate κ true, []]

/-- Algorithm `alg` of the circuit at `κ`. -/
noncomputable def prog (κ : ℕ) (alg : String) : Program := ⟨explut, alg, κ⟩

/-- The problem's width. -/
abbrev Sw : ℕ := Growing.width

/-- The dimensions at `κ`. -/
abbrev Dk (κ : ℕ) : Dims := dims Sw κ

/-- **Setup**: `setupLaw` with uniform-ish ring elements (`unifRingLaw`) and trapdoor law `χT`. -/
def SetupSpec : Prop :=
  ∀ κ : ℕ, (prog κ "setup").run (encodeTuple [given κ]) =
    (setupLawU (Dk κ) κ (Samplers.unifRingLaw (Dk κ)) (Samplers.χT Sw κ)).map fun v =>
      encodeTuple [mpkWord (Dk κ) v.1, mskWord (Dk κ) v.2]

/-- **Enc** of `μ` for the attribute `x` under any public key: `encLaw` with `χs`, `χe`, `χfl`. -/
def EncSpec : Prop :=
  ∀ (κ : ℕ) (mpk : MPKt (Dk κ) κ) (x : Growing.Attribute κ) (μ : Bool),
    (prog κ "enc").run (encodeTuple [given κ, mpkWord (Dk κ) mpk, Growing.encAttribute κ x, [μ]]) =
      (encLaw (setting (Dk κ)) (Wb (Dk κ)) (Jh (Dk κ)) (Pos κ) (Samplers.χs Sw κ)
          (Samplers.χe Sw κ) (Samplers.χfl Sw κ) (helperMap (Dk κ)) Sw (half (Dk κ)) mpk
          (Predicate.attr x) (msgR (Dk κ) μ)).map fun c =>
        encodeTuple [ctWord (Dk κ) c]

/-- **KeyGen** on a table word at `κ = t + 1`, for any master secret key: `keyGenLaw` (one try of
box rejection with the real trapdoor, the zero key on abort) with `Big`, `Small`, `dec`; the
output is the secret key word `(mpk, k)`. -/
def KeyGenSpec : Prop :=
  ∀ (t : ℕ) (msk : MSKt (Dk (t + 1)) (t + 1)) (F : Growing.Program Sw (t + 1)),
    (prog (t + 1) "keyGen").run
        (encodeTuple [given (t + 1), mskWord (Dk (t + 1)) msk, Growing.tableWord Growing.width_pos (t + 1) F]) =
      (keyGenLaw (Samplers.Big Sw (t + 1)) (Samplers.Small Sw (t + 1)) (Samplers.Big_nonempty Sw (t + 1))
          (Samplers.dec Sw (t + 1)) (helperMap (Dk (t + 1))) msk
          (Predicate.bp Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t))).map fun k =>
        encodeTuple [skWord (Dk (t + 1)) msk.mpk k]

/-- **KeyGen on any other input**: at `κ = 0`, on a word that is not a table word, or on a master
secret key word of the wrong length, the output is the empty key word. -/
def KeyGenBadSpec : Prop :=
  ∀ (κ : ℕ) (m w : List Bool),
    (κ = 0 ∨ (¬ ∃ F : Growing.Program Sw κ, Growing.tableWord Growing.width_pos κ F = w) ∨
      m.length ≠ envG Sw κ "Lmsk") →
    (prog κ "keyGen").run (encodeTuple [given κ, m, w]) = PMF.pure (encodeTuple [[]])

/-- **Dec** on a well-formed input at `κ = t + 1`: the bit `decrypt` (decoded with `decodeBit`). -/
def DecSpec : Prop :=
  ∀ (t : ℕ) (mpk : MPKt (Dk (t + 1)) (t + 1)) (k : Keyt (Dk (t + 1)))
    (F : Growing.Program Sw (t + 1)) (ct : CTt (Dk (t + 1)) (t + 1)),
    (prog (t + 1) "dec").run
        (encodeTuple [given (t + 1), skWord (Dk (t + 1)) mpk k,
          Growing.tableWord Growing.width_pos (t + 1) F, ctWord (Dk (t + 1)) ct]) =
      PMF.pure (encodeTuple [[decrypt (SigabaNeo.Lattices.decodeBit (Dk (t + 1)).N_pos)
        (helperMap (Dk (t + 1))) mpk (Predicate.bp Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t))
        k ct]])

/-- **Dec on a malformed input**: at `κ = 0`, on a word that is not a table word, or on a key or
ciphertext word of the wrong length, the output is the bit `false`. -/
def DecBadSpec : Prop :=
  ∀ (κ : ℕ) (s w c : List Bool),
    (κ = 0 ∨ (¬ ∃ F : Growing.Program Sw κ, Growing.tableWord Growing.width_pos κ F = w) ∨
      s.length ≠ envG Sw κ "Lsk" ∨ c.length ≠ envG Sw κ "Lct") →
    (prog κ "dec").run (encodeTuple [given κ, s, w, c]) = PMF.pure (encodeTuple [[false]])

/-- **Sim** on any input: the uniform ciphertext `ctU` with uniform-ish ring elements. -/
def SimSpec : Prop :=
  ∀ (κ : ℕ) (x : List Bool),
    (prog κ "Sim").run x = (ctUU (Dk κ) κ (Samplers.unifRingLaw (Dk κ))).map fun c =>
      encodeTuple [ctWord (Dk κ) c]

/-! ### Determinism -/

/-- **Decryption is deterministic** (decided; the check does not depend on `κ`). -/
theorem dec_deterministic (κ : ℕ) : (prog κ "dec").Deterministic :=
  (by decide +kernel : (prog 0 "dec").Deterministic)

end AdvancedCryptography.ExpLUT.Arch
