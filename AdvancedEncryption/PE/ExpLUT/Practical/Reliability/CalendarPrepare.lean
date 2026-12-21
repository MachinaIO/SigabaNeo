import PE.ExpLUT.Practical.Reliability.CalendarPolynomial

/-! Packet boundaries for all calendar public draws and every Gaussian polynomial. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Load

def publicNarrow (l : List Packet) (i : ℕ) :=
  publicPoly l (left+i*narrowWords) calendar.q calendar.qPrimes

def publicWide (l : List Packet) (i : ℕ) :=
  publicPoly l (left+i*narrowWords) calendar.Q (calendar.qPrimes ++ calendar.pPrimes)

def trapDraw (l : List Packet) (i : ℕ) :=
  errorPoly l (i*noise) calendar.q calendar.sigmaT none

def sampleError (l : List Packet) (M i : ℕ) :=
  errorPoly l (errors+i*noise) M calendar.sigmaChi (some calendar.errorCutoff)

theorem narrow_eq {l : List Packet} (hl : setupWords ≤ l.length)
    (i : ℕ) (hi : i < 467887) :
    publicNarrow l i = rns calendar.n calendar.q calendar.qPrimes (tape l) (publicBits i) := by
  rw [publicNarrow,public_base,public_eq]
  · apply le_trans _ hl
    change 265*30*(32768*384)+i*62914560+15*32768*128 ≤ 29536938885120
    omega
  · exact fun q h => Uniform.calendar_moduli q (List.mem_append_left _ h)

theorem wide_eq {l : List Packet} (hl : setupWords ≤ l.length)
    (i : ℕ) (hi : i+1 < 467887) :
    publicWide l i =
      rns calendar.n calendar.Q (calendar.qPrimes ++ calendar.pPrimes) (tape l) (publicBits i) := by
  rw [publicWide,public_base,public_eq _ _ _ _ _ Uniform.calendar_moduli]
  apply le_trans _ hl
  change 265*30*(32768*384)+i*62914560+30*32768*128 ≤ 29536938885120
  omega

theorem trap_eq {l : List Packet} (hl : setupWords ≤ l.length)
    (i : ℕ) (hi : i < 265*30) :
    trapDraw l i = noisePoly factors calendar.n calendar.q calendar.sigmaT none
      (tape l) (i*calendar.n*db) := by
  rw [trapDraw,error_eq _ _ _ _ _ (.inl rfl),show i*calendar.n*db = i*noise*64 by
    rw [Nat.mul_assoc i,unit_lengths.2.2.1,Nat.mul_assoc i,mul_comm noise]]
  apply le_trans _ hl
  change i*12582912+12582912 ≤ 29536938885120
  omega

theorem chi_eq {l : List Packet} (hl : encWords ≤ l.length)
    (M i : ℕ) (hi : i < 118376) :
    sampleError l M i = noisePoly factors calendar.n M calendar.sigmaChi
      (some calendar.errorCutoff) (tape l) (encBitsAt i) := by
  rw [sampleError,enc_base,error_eq _ _ _ _ _ (.inr rfl)]
  apply le_trans _ hl
  change 4194304+i*12582912+12582912 ≤ 1489518985216
  omega

theorem helper_count : helpers calendar = 2700 := by rw [helpers,count]; rfl

theorem var_bounds : calendar.mBar = 265 ∧ calendar.tau = 30 ∧ calendar.mB = 295 ∧ m calendar = 60 ∧
    calendar.ell = 2 ∧ calendar.ell * (2 * calendar.tau) = 120 ∧ companions calendar = 115200 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Load

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
