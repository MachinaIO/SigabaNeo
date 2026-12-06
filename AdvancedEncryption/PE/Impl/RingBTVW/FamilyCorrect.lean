import PE.Impl.RingBTVW.FamilyImplementation

/-! Correctness and expressiveness of the publicly parameterized compiled machines. -/

namespace AdvancedEncryption.RingBTVW.Family

open SigabaNeo AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram

open AdvancedEncryption.PE.Gates.BPCircuit AdvancedEncryption.PE.Gates.BPWord

variable (n : ℕ)

private theorem config_length : bpLen ≤ (config n).L := le_rfl

private theorem scheme_correct :
    ∀ (x : PUniv.Attr) (C : List Bool), ValidC C → C.length ≤ (config n).L →
      output (tablesOf C) x = false → ∀ b : Bool, 1 - ((2 : ℝ)^n)⁻¹ ≤
        (((setupM (digit_capacity n) (config n)).bind fun v =>
            (keyM (digit_capacity n) (config n) v.2 C).bind fun sk =>
              (encM (digit_capacity n) (config n) v.1 x b).map fun ct =>
                decM (digit_capacity n) (config n) sk C ct) [b]).toReal :=
  fun x C valid _ authorized b => decrypts n x C valid authorized b

private theorem internal_correct_raw :
    ∀ x C, Authorized (U := PUniv) params (impl (digit_capacity n) (config n) (machines n)) C x →
      ∀ b, 1 - ((2 : ℝ)^n)⁻¹ ≤
        (decryptLaw PUniv params (impl (digit_capacity n) (config n) (machines n)) x C b (PUniv.encMsg b)).toReal :=
  @correct_of_scheme_at (degree n) (modulusBits n) (digits n)
    (digit_capacity n) (config n) (machines n) n (config_length n) (scheme_correct n)

private theorem transport_internal {I J : Impl PE.sig} (h : I = J)
    (given : ∀ x C, Authorized (U := PUniv) params I C x → ∀ b,
      1 - ((2 : ℝ)^n)⁻¹ ≤ (decryptLaw PUniv params I x C b (PUniv.encMsg b)).toReal) :
    ∀ x C, Authorized (U := PUniv) params J C x → ∀ b,
      1 - ((2 : ℝ)^n)⁻¹ ≤ (decryptLaw PUniv params J x C b (PUniv.encMsg b)).toReal := h ▸ given

private theorem internal_correct : ∀ x C, Authorized (U := PUniv) params (implementation n) C x →
    ∀ b, 1 - ((2 : ℝ)^n)⁻¹ ≤ (decryptLaw PUniv params (implementation n) x C b (PUniv.encMsg b)).toReal :=
  transport_internal n (I := impl (digit_capacity n) (config n) (machines n))
    (J := implementation n) rfl (internal_correct_raw n)

theorem correct : Correct (univ w8) (familyParams n) (publicImplementation n) :=
  (Relaxed.correct_iff (p := familyParams n) (publicImplementation n)).mpr
    (PublicHeader.correct PUniv params (familyParams n) (implementation n) (internal_correct n))

theorem expressive : Expressive (univ w8) (familyParams n) (publicImplementation n) :=
  Relaxed.expressive_of <| PublicHeader.expressive PUniv params (familyParams n) (implementation n)
    (RingBTVW.expressive (ms := machines n) (digit_capacity n) (config n))

end AdvancedEncryption.RingBTVW.Family
