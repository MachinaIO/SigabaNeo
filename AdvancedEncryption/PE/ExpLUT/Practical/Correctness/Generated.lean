import PE.ExpLUT.Practical.Correctness.Budget
import PE.ExpLUT.Practical.MarginRetry

/-! Authorized decryption for the actual finite samplers. Construct the row
identities and error witness from generated values, including the trapdoor
publication equation. The machine receives just the encoded public data,
key, ciphertext and predicate. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

open BlockSampler

variable (H : Fits p) (P : SpectralSampler.Profile p) (f : Factors) (D : Tables p)
  (F : FinitePE.BP p) (x : Attr p) (b : Bool) {K : PK p} {k : Key p} {C : CT p}

include H in
theorem witness (margin : Safe p) (w : List Bool)
    (hk : GeneratedKey.Sound K F k) (hc : enc f x b K w = some C) :
    ∃ e : FinitePE.Evidence p, (audit K F k C e).Encoded (F.result x) b ∧
      cnorm (audit K F k C e).residual < (p.q+2)/4 := by
  obtain ⟨s,E,rfl,hs,he⟩ := enc_inputs H f x b K w hc
  exact ⟨evidence K F _ (F.result x) s E, generated_rows H K F x b s E k hk,
    (phase_budget H K F x b s E hs he k hk).trans_lt margin⟩

theorem decrypt_generated (margin : Safe p) (auth : F.result x = 0) (w : List Bool)
    (hk : GeneratedKey.Sound K F k) (hc : enc f x b K w = some C) :
    decrypt H K F k C = b := by
  obtain ⟨e,rows,h⟩ := witness H f F x b margin w hk hc
  exact authorized H K F x b k C e auth rows h

theorem tm_generated (margin : Safe p) (auth : F.result x = 0) (w : List Bool)
    (hk : GeneratedKey.Sound K F k) (hc : enc f x b K w = some C) :
    (FinitePE.core H P f D).tmDec.run (((decCode H).pair (bpCode p)).code.enc ((K,k,C),F)) =
      PMF.pure [b] := by
  obtain ⟨e,rows,h⟩ := witness H f F x b margin w hk hc
  exact tm_authorized H P f D F x b K k C e auth rows h

/-- The three key procedures differ only in which draws can be retried.
A successful result must satisfy the same matrix equation and cutoff. -/
structure KeyBody (p : Params) (f : Factors) where
  bits : ℕ
  run : FinitePE.BP p → PK p → Trap p → List Bool → Option (Key p)
  sound : ∀ F K T w u k, FinitePE.setup p f w = some (K,T) →
    run F K T u = some k → GeneratedKey.Sound K F k

def original : KeyBody p f where
  bits := keyBits p
  run := keyGen H P f D
  sound F _ _ w u _ hs hk := GeneratedKey.original_sound H P D F f w u hs hk

def indexed (a : Extension.Profile) (extra : ℕ) : KeyBody p factors where
  bits := Extension.allocated p extra
  run F K T := Extension.key H P D F K T a extra
  sound F _ _ w u _ hs hk := GeneratedKey.indexed_sound H P D F factors w u a extra hs hk

def retried (a : Extension.Profile) (r : ℕ) : KeyBody p factors where
  bits := ColumnRetry.allocation p r
  run F K T := ColumnRetry.key H P D r F K T a
  sound F K T w u _ hs hk := ColumnRetry.sound H P D r F K T a factors w u hs hk

variable {f : Factors}

/-- The fixed-tape implication is valid for arbitrary strings, including
strings with unused suffixes. It does not assume any input distribution. -/
theorem successful (body : KeyBody p f) (margin : Safe p) (auth : F.result x = 0)
    (w u v : List Bool) {T : Trap p} (hs : FinitePE.setup p f w = some (K,T))
    (hk : body.run F K T u = some k) (hc : enc f x b K v = some C) :
    decrypt H K F k C = b :=
  decrypt_generated H f F x b margin auth v (body.sound F K T w u k hs hk) hc

#print axioms witness
#print axioms decrypt_generated
#print axioms tm_generated
#print axioms original
#print axioms indexed
#print axioms retried
#print axioms successful
end
end AdvancedEncryption.ExpLUT.Practical.Correctness
