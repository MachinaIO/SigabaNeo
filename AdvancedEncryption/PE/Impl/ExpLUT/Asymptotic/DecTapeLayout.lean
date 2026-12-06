import PE.Impl.ExpLUT.Asymptotic.DecCopyClock
import PE.Impl.ExpLUT.Prog.DecTimeUni

/-! Register degrees for the compiled decryption instructions, including their copy dependencies. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.DecDegree
open SigabaNeo SigabaNeo.Tape.RingVM AdvancedEncryption.ExpLUT.Prog

/-- Word-length exponents for the 200 decryption registers. Unused registers have degree zero. -/
def registerDegree (r : Fin 200) : ℕ :=
  match r.val with
  | 4 | 5 | 8 | 15 | 18 | 89 | 95 | 152 => 1
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33
    | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47
    | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 119 => 2
  | 2 | 3 | 17 | 64 | 81 | 82 | 83 | 85 | 86 | 87 | 88 | 109 | 113 | 114
    | 116 | 142 | 144 | 145 | 146 | 153 | 185 | 191 | 195 | 197 => 3
  | 6 | 7 | 19 | 56 | 61 | 67 | 71 | 92 | 98 | 99 | 102 | 103 | 105 | 112
    | 118 | 124 | 125 | 128 | 129 | 132 | 133 | 134 | 135 | 136 | 137 | 138 | 139 | 143
    | 151 | 154 | 160 | 161 | 162 | 163 | 165 | 171 | 172 | 176 | 177 | 194 | 196 | 199 => 4
  | 10 | 16 | 58 | 59 | 60 | 62 | 63 | 65 | 66 | 68 | 69 | 70 | 72 | 73
    | 76 | 77 | 80 | 84 | 90 | 91 | 93 | 94 | 96 | 97 | 100 | 101 | 104 | 106
    | 107 | 108 | 110 | 111 | 117 | 120 | 121 | 122 | 123 | 126 | 127 | 130 | 131 | 141
    | 164 | 166 | 167 | 174 | 180 | 181 | 182 | 183 | 184 | 186 | 187 | 188 | 189 | 190
    | 192 | 193 | 198 => 6
  | _ => 0

private def respects (g : Fin 200 → ℕ) : Code → Bool
  | .add d .. | .sub d .. | .mul d .. | .canon d .. | .neg d .. => decide (3 ≤ g d)
  | .digit d _ t | .rotB d _ t | .aut d _ t | .rhoJ d _ t => decide (3 ≤ g d ∧ g t ≤ 6)
  | .cp d s => decide (g s ≤ g d)
  | .rep _ b => respects g b
  | .seq p q | .ifb _ p q => respects g p && respects g q
  | _ => true

private theorem closed_of_respects {g : Fin 200 → ℕ} (n C N K : ℕ)
    (hNK : N*K ≤ C*(n+1)^3) (p : Code) (hp : respects g p = true) :
    Closed (C*(n+1)^6) N K (fun i => C*(n+1)^(g i)) p := by
  have mono {a b : ℕ} (h : a ≤ b) : C*(n+1)^a ≤ C*(n+1)^b :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  induction p with
  | rep t b ih => exact ih hp
  | seq p q ih jh | ifb _ p q ih jh =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hp
    exact ⟨ih h,jh j⟩
  | _ =>
    simp only [respects,decide_eq_true_eq] at hp
    first | exact hNK.trans (mono hp) | exact ⟨hNK.trans (mono hp.1),mono hp.2⟩ | exact mono hp | trivial

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem max_register_degree : ∀ i, registerDegree i ≤ 6 := by decide +kernel

theorem dec_closed (n C N K : ℕ) (hw : N*K ≤ C*(n+1)^3) :
    Closed (C*(n+1)^6) N K (fun i => C*(n+1)^(registerDegree i)) decCode :=
  closed_of_respects n C N K hw decCode (by decide +kernel)

theorem register_clock_grade : copyDegree registerDegree decCode registerDegree ≤ 17 := by decide +kernel

end AdvancedEncryption.ExpLUT.Asymptotic.DecDegree
