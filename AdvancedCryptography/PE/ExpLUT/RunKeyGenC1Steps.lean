import SigabaNeoStd.Circuit.RingOps.Calls
import PE.ExpLUT.RunKeyGenC1Math

/-!
# Steps of `keyMidC1` on buffers of ring elements

* `safe_C1`: `keyMidC1` is safe;
* the sizes of `keyMidC1` in terms of the dimensions.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGC1

open SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim AdvancedCryptography.ExpLUT.Arch

/-- The buffers `keyMidC1` writes. -/
def wl : List String := ["sB", "yk", "ck", "r1", "gk", "tg", "zk"]

/-- The buffers outside `wl` are those of `s0`. -/
def Fr (s0 s : Store) : Prop := ∀ b, b ∉ wl → s.lookup b = s0.lookup b

theorem fr_step {s0 s s' : Store} {o : String} (ho : o ∈ wl) (h : Fr s0 s)
    (h' : ∀ c, c ≠ o → s'.lookup c = s.lookup c) : Fr s0 s' :=
  fun b hb => (h' b (fun e => hb (e ▸ ho))).trans (h b hb)

theorem hasR_fr {N K : ℕ} {s0 s : Store} {b : String} {n : ℕ} {f : ℕ → RR N K} (h : Fr s0 s)
    (hb : b ∉ wl) (h0 : HasR N K s0 b n f) : HasR N K s b n f := (h b hb).trans h0

/-! ### Safety -/

theorem safe_C1 (S κ : ℕ) : SafeAll (explutCircuit S) κ keyMidC1 (envG S κ) := by
  have h := safe_keyMid S κ
  rw [keyMid_split] at h
  rw [safeAll_append, safeAll_append] at h
  exact h.1.2

/-! ### Sizes -/

section Sizes

variable (S κ : ℕ)

theorem hC2 : envG S κ "C2" = 2 * (dims S κ).K := by rw [env_C2, envD_K]
theorem hM4 : envG S κ "M4" = 4 * (dims S κ).K := by rw [env_M4, envD_K]
theorem hJ2 : envG S κ "J2" = 2 * (dims S κ).b := by rw [env_J2, envD_b]
theorem hBC : envG S κ "BC" = (dims S κ).mb + (dims S κ).K := by rw [env_BC, envD_mb, envD_K]
theorem hoH : envG S κ "oH" = 2 * ((dims S κ).mb + (dims S κ).K) := by rw [env_oH, hBC]
theorem hkE : envG S κ "kE" = 2 ^ (dims S κ).b * ((dims S κ).mb + (dims S κ).K) := by
  rw [env_kE, envD_W, hBC]
theorem hkL : envG S κ "kL" = 2 ^ (dims S κ).b * ((dims S κ).mb + (dims S κ).K) +
    2 ^ (dims S κ).b * (2 * (dims S κ).b * (2 * (dims S κ).K)) := by
  rw [env_kL, hkE, envD_W, hJ2, hC2]; ring
theorem hod : envG S κ "od" = nMPK (dims S κ) κ - 2 := by
  have := envD_P S κ; rw [env_P] at this; omega

/-- The sizes of the circuit in terms of abstract dimensions `D`. -/
structure EnvOK (D : Dims) : Prop where
  N : envG S κ "N" = D.N
  K : envG S κ "K" = D.K
  W : envG S κ "W" = 2 ^ D.b
  b : envG S κ "b" = D.b
  mb : envG S κ "mb" = D.mb
  C2 : envG S κ "C2" = 2 * D.K
  M4 : envG S κ "M4" = 4 * D.K
  J2 : envG S κ "J2" = 2 * D.b
  BC : envG S κ "BC" = D.mb + D.K
  oH : envG S κ "oH" = 2 * (D.mb + D.K)
  kE : envG S κ "kE" = 2 ^ D.b * (D.mb + D.K)
  kL : envG S κ "kL" = 2 ^ D.b * (D.mb + D.K) + 2 ^ D.b * (2 * D.b * (2 * D.K))
  od : envG S κ "od" = nMPK D κ - 2
  P : envG S κ "P" = nMPK D κ
  KC : envG S κ "KC" = nKey D

theorem envOK : EnvOK S κ (dims S κ) :=
  ⟨envD_N S κ, envD_K S κ, envD_W S κ, envD_b S κ, envD_mb S κ, hC2 S κ, hM4 S κ, hJ2 S κ,
    hBC S κ, hoH S κ, hkE S κ, hkL S κ, hod S κ, envD_P S κ, envD_KC S κ⟩

end Sizes

/-- Sizes and indices, evaluated in terms of the dimensions of `he : EnvOK S κ D`. -/
macro "ev " he:term : tactic => `(tactic| (
  simp (config := {decide := true, failIfUnchanged := false}) only [List.map_cons, List.map_nil,
    Index.eval, List.sum_cons, List.sum_nil, Size.eval, size_eval_lit, bindVar, ite_true, ite_false,
    ($he).N, ($he).K, ($he).W, ($he).b, ($he).mb, ($he).C2, ($he).M4, ($he).J2, ($he).BC, ($he).oH,
    ($he).kE, ($he).kL, ($he).od, Nat.add_zero, Nat.zero_add, Nat.zero_mul]))

end AdvancedCryptography.ExpLUT.Arch.KGC1
