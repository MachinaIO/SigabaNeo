import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WideDigit

/-!
# Four actual iterations, yielding two quotient digits and the final remainder
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Site} {w : Window} {ρ : SymRegs} {z : Thread}
  {d k a b c e f q x n : ℕ}

theorem positive (h : valid d k) : 0 < d := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide

/-- The quotient kernels keep the last two digits. The matrix kernel
keeps the final remainder. These are the same four iterations. -/
theorem four (code : (P.env t).code = s.code) (win : (P.env t).window = 0)
    (keep : ∀ r ∈ ρ, s.uses r.1 = false) (validDK : valid d k)
    (hb : b < 2^32) (hc : c < 2^32) (he : e < 2^32) (hf : f < 2^32)
    (h : Abs z s.start (s.initial (window d k 0 0 e f) 0 (u b) (u c) ++ ρ)) :
    let r := rest d (rest d 0 b) c
    let r' := rest d r e
    ∃ y, Lane P t R M N z y blank ∧
      Abs y (s.finish+1)
        (s.leave (window d k 96 (part d r e) 0 0) (u (part d r' f)) 0 (u (rest d r' f)) ++ ρ) := by
  have hd := positive validDK
  have hz : 0 < 2^32 := by decide
  have le := rest_lt hd
  obtain ⟨y₁,l₁,h₁⟩ := digit (R := R) (M := M) (N := N) (n := 0) (q := 0)
    false code win keep validDK hd hb hc he hf (by decide) (by cases s <;> rfl) h
  obtain ⟨y₂,l₂,h₂⟩ := digit (R := R) (M := M) (N := N) (n := 32) (q := part d 0 b)
    false code win keep validDK (le 0 b) hc he hf hz (by decide) (by cases s <;> rfl) h₁
  let r := rest d (rest d 0 b) c
  obtain ⟨y₃,l₃,h₃⟩ := digit (R := R) (M := M) (N := N) (n := 64) (q := part d (rest d 0 b) c)
    false code win keep validDK (le (rest d 0 b) c) he hf hz hz (by decide) (by cases s <;> rfl) h₂
  obtain ⟨y₄,l₄,h₄⟩ := digit (R := R) (M := M) (N := N) (n := 96) (q := part d r e)
    true code win keep validDK (le r e) hf hz hz hz (by decide) (by cases s <;> rfl) h₃
  exact ⟨y₄,l₁.before (l₂.before (l₃.before l₄)),h₄⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
