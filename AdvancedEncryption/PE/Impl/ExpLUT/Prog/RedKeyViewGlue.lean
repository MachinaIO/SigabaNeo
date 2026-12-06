import PE.Impl.ExpLUT.Prog.RedKeyC1Ring
import PE.Impl.ExpLUT.Prog.RedKeyMidPub

/-! Uniform length and clock bounds for the parked key handler's word transfers. -/
namespace AdvancedEncryption.ExpLUT.Prog.RedKeyC

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.RingVM
open SigabaNeo.Tape.RingVM.Handler AdvancedEncryption.ExpLUT.Prog.RedKeyMid
open AdvancedEncryption.ExpLUT.Prog.KeyTime (Cert)
open scoped SigabaNeo.Tape.Prog
/-! ### Straight-line programs with bits -/

/-- A straight-line program of copies, clears and pushed bits. -/
def c1CX {k : ℕ} : Tape.Prog k → Prop
  | .prim (.copy _ _) => True
  | .prim (.clear _) => True
  | .prim (.cons _ _) => True
  | .seq p q => c1CX p ∧ c1CX q
  | _ => False

theorem c1CX_bounds {k : ℕ} : ∀ p : Tape.Prog k, c1CX p → ∀ (M : ℕ) (ℓ : Fin k → ℕ),
    (∀ t, ℓ t ≤ M) → (∀ t, p.lenBoundT ℓ t ≤ M + c1Cnt p) ∧
      p.timeBoundT ℓ ≤ c1Cnt p * (2 * (M + c1Cnt p) + 5) := by
  intro p
  induction p with
  | prim p =>
    intro hp M ℓ hℓ
    have hs := XProg.supB_le_of hℓ
    cases p with
    | copy i j =>
      refine ⟨fun t => ?_, ?_⟩
      · show Function.update ℓ i (ℓ j) t ≤ M + 1
        rw [Function.update_apply]; split_ifs <;> exact (hℓ _).trans (by omega)
      · show 2 * (supB ℓ + 0) + 3 ≤ 1 * (2 * (M + 1) + 5); omega
    | clear i =>
      refine ⟨fun t => ?_, ?_⟩
      · show Function.update ℓ i 0 t ≤ M + 1
        rw [Function.update_apply]; split_ifs
        · exact Nat.zero_le _
        · exact (hℓ _).trans (by omega)
      · show 2 * (supB ℓ + 0) + 3 ≤ 1 * (2 * (M + 1) + 5); omega
    | cons i b =>
      refine ⟨fun t => ?_, ?_⟩
      · show Function.update ℓ i (ℓ i + 1) t ≤ M + 1
        rw [Function.update_apply]; split_ifs
        · have := hℓ i; omega
        · exact (hℓ _).trans (by omega)
      · show 2 * (supB ℓ + 1) + 3 ≤ 1 * (2 * (M + 1) + 5); omega
    | _ => exact absurd hp id
  | seq p q ihp ihq =>
    intro hp M ℓ hℓ
    obtain ⟨h1, h2⟩ := ihp hp.1 M ℓ hℓ
    obtain ⟨h3, h4⟩ := ihq hp.2 (M + c1Cnt p) _ h1
    refine ⟨fun t => (h3 t).trans (by show _ ≤ M + (c1Cnt p + c1Cnt q); omega), ?_⟩
    show p.timeBoundT ℓ + q.timeBoundT (p.lenBoundT ℓ) ≤
      (c1Cnt p + c1Cnt q) * (2 * (M + (c1Cnt p + c1Cnt q)) + 5)
    have e1 : c1Cnt p * (2 * (M + c1Cnt p) + 5) ≤
        c1Cnt p * (2 * (M + (c1Cnt p + c1Cnt q)) + 5) := Nat.mul_le_mul_left _ (by omega)
    have e2 : c1Cnt q * (2 * (M + c1Cnt p + c1Cnt q) + 5) ≤
        c1Cnt q * (2 * (M + (c1Cnt p + c1Cnt q)) + 5) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.add_mul]; omega
  | _ => intro hp; exact absurd hp id

theorem c1_io2_0 (a b d : ℕ) : io2 (R := 245) a b d 0 = a := rfl
theorem c1_io2_1 (a b d : ℕ) : io2 (R := 245) a b d 1 = b := rfl
theorem c1_io2_o (a b d : ℕ) (t : Fin 247) (h0 : ¬ t = 0) (h1 : ¬ t = 1) :
    io2 (R := 245) a b d t = d := by
  have e0 : t.val ≠ 0 := fun h => h0 (Fin.ext h)
  have e1 : t.val ≠ 1 := fun h => h1 (Fin.ext h)
  simp [io2, e0, e1]

end AdvancedEncryption.ExpLUT.Prog.RedKeyC
