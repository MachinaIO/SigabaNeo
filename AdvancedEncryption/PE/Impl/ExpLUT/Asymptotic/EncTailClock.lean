import PE.Impl.ExpLUT.Prog.EncInitTime
import SigabaNeoStd.Machines.Prog.FamilyCost

/-! The attribute counter written by the compiled initializer has sixteen positions. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog
open Prog Prog.EncW

private def loop16 {k} (p : Tape.Prog k) (m : ℕ) : ℕ :=
  (2*m+3) + (16*(2*m+3+p.tbC*(m+1)^p.tbD+1)+2)

def tailClock (m : ℕ) : ℕ :=
  loop16 (map tCb1 cbP) m + (loop16 cinBody m + (Tape.Prog.seq c0P cmP).tbC*(m+1)^(Tape.Prog.seq c0P cmP).tbD)

theorem tail_clock {k} (u : Fin 104 → Fin k) (hu : Function.Injective u)
    {ℓ : Fin k → ℕ} {m : ℕ} (h : ∀ i, ℓ i ≤ m) (hc : ℓ (u 35) ≤ 16) :
    timeBoundT (map u tailP) ℓ ≤ tailClock m := by
  have h1 := time_forN_noGrow (map u (map tCb1 cbP))
    ((show (map tCb1 cbP).NoGrow from rfl).map u) (u 39) (u 35) h hc
  rw [tbC_map, tbD_map] at h1
  have h1' := Sym.lenBoundT_le_const (map u cinbotP) ((show cinbotP.NoGrow from rfl).map u) h
  have hc' : lenBoundT (map u cinbotP) ℓ (u 35) ≤ 16 := by
    rw [lenBoundT_of_preserves _ _ ((preserves_map hu 35 cinbotP).mpr cinbot_preserves_count)]
    exact hc
  have h2 := time_forN_noGrow (map u cinBody) ((show cinBody.NoGrow from rfl).map u)
    (u 39) (u 35) h1' hc'
  rw [tbC_map, tbD_map] at h2
  have h2' := Sym.lenBoundT_le_const (map u cinP) ((show cinP.NoGrow from rfl).map u) h1'
  have h3 := time_noGrow_le (map u (.seq c0P cmP)) ((show (Tape.Prog.seq c0P cmP).NoGrow from rfl).map u) h2'
  rw [tbC_map,tbD_map] at h3
  exact Nat.add_le_add h1 (Nat.add_le_add h2 h3)

set_option maxRecDepth 60000
theorem tailClock_polynomial {m : ℕ → ℕ} (h : Cslib.PolynomiallyBounded m) :
    Cslib.PolynomiallyBounded (fun n => tailClock (m n)) := by
  unfold tailClock loop16
  fun_prop

attribute [local irreducible] PolyCost
theorem tail_clock_degree {m : ℕ → ℕ} (h : PolyCost m 6) : PolyCost (fun n => tailClock (m n)) 48 := by
  have cap := h.add (PolyCost.const 1)
  have prim := ((PolyCost.const 2).mul h).add (PolyCost.const 3)
  have block {k} (p : Tape.Prog k) (hd : p.tbD ≤ 8) :
      PolyCost (fun n => p.tbC*(m n+1)^p.tbD) 48 :=
    ((PolyCost.const p.tbC).mul (cap.pow _)).weaken (by simpa using Nat.mul_le_mul_left 6 hd)
  have lp {k} (p : Tape.Prog k) (hd : p.tbD ≤ 8) : PolyCost (fun n => loop16 p (m n)) 48 :=
    prim.add (((PolyCost.const 16).mul ((prim.add (block p hd)).add (.const 1))).add (.const 2))
  exact (lp (map tCb1 cbP) (by change 6 ≤ 8; decide)).add
    ((lp cinBody (by change 8 ≤ 8; decide)).add (block (.seq c0P cmP) (by change 6 ≤ 8; decide)))

end AdvancedEncryption.ExpLUT.Asymptotic
