"""Tests for `AssumptionLedger`, `sigaba ledger` and `sigaba verify --ledger`."""

from __future__ import annotations

import copy
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CLI = [str(ROOT / "bin/sigaba")]
sys.path.insert(0, str(ROOT / "python"))
sys.path.insert(0, str(ROOT / "tests"))
sys.path.insert(0, str(ROOT / ".github/scripts"))
import audit_ledger  # noqa: E402
import check_layout  # noqa: E402
import sigaba_ledger  # noqa: E402
from sigaba_runtime import Failure, Runtime, fingerprint  # noqa: E402
from prepare_example import prepare  # noqa: E402

ADV_LIB = ROOT / "AdvancedCryptography/.lake/build/lib/lean"


def _adv_fresh(*oleans: str) -> bool:
    core_olean = ROOT / ".lake/build/lib/lean/SigabaNeoStd/Lattices/Regimes.olean"
    if not core_olean.is_file():
        return False
    core_mtime = core_olean.stat().st_mtime
    return all(
        (ADV_LIB / rel).is_file() and (ADV_LIB / rel).stat().st_mtime >= core_mtime
        for rel in oleans
    )


LEDGER_PROJECT_FILES = {
    "ExampleProject/LedgerEcho.lean": """import SigabaNeoDSL

namespace ExampleProject.LedgerCase

open SigabaNeo SigabaNeo.DSL

sigaba primitive LedgerEcho where
  given (unary κ)
  algorithms
    Echo () → (out : Bits)
  requirement Safe (t : Size .bound) := True

end ExampleProject.LedgerCase
""",
    "ExampleProject/EchoCircuit.lean": """import SigabaNeoDSL

namespace ExampleProject.LedgerCase

open SigabaNeo.Circuit

def echoCircuit : Implementation where
  name := "echo"
  buffers := [⟨"out", 1, .const 1⟩]
  algorithms := [{ name := "Echo", inputs := [], outputs := ["out"], body := .seq [] }]

end ExampleProject.LedgerCase
""",
    "ExampleProject/LedgerSched.lean": """import SigabaNeoDSL
import SigabaNeoStd.Lattices.Regimes

namespace ExampleProject.LedgerCase

open SigabaNeo
open SigabaNeo.Lattices SigabaNeo.Lattices.Regimes
open Filter

def testProfile : LatticeProfile where
  dim := { lo := 1 / 2, hi := 1, d := 1, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logq := { lo := 1, hi := 2, d := 1 / 2, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  eta := { lo := 2, hi := 2, d := 0, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logRatio := { lo := 1, hi := 2, d := 1 / 2, e := 0, lo_pos := by norm_num, lo_le_hi := by norm_num }
  logSamples := { lo := 2, hi := 3, d := 0, e := 1, lo_pos := by norm_num, lo_le_hi := by norm_num }
  dim_growing := Or.inl (by norm_num)

private theorem cbdWidth_two : cbdWidth 2 = 1 := by
  unfold cbdWidth; norm_num

private theorem logb_two_pow (k : ℕ) : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
    Real.logb_rpow (by norm_num) (by norm_num)]

noncomputable def testRegime : RingLWERegime where
  logN κ := max 1 (Nat.log 2 κ)
  logN_pos _ := le_max_left 1 _
  m κ := 2 * (κ + 1)
  m_pos _ := by omega
  q κ := 2 ^ (Nat.sqrt κ + 1)
  q_ge κ := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (Nat.sqrt κ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  η _ := 2
  η_pos _ := by decide
  secretMode := .cbd
  profile := testProfile
  fits := by
    have hall : ∀ᶠ κ : ℕ in atTop,
        (testProfile.dim.loMono.eval κ ≤ ((2 ^ max 1 (Nat.log 2 κ) : ℕ) : ℝ) ∧
          ((2 ^ max 1 (Nat.log 2 κ) : ℕ) : ℝ) ≤ testProfile.dim.hiMono.eval κ) ∧
        (testProfile.logq.loMono.eval κ ≤ Real.logb 2 ((2 ^ (Nat.sqrt κ + 1) : ℕ) : ℝ) ∧
          Real.logb 2 ((2 ^ (Nat.sqrt κ + 1) : ℕ) : ℝ) ≤ testProfile.logq.hiMono.eval κ) ∧
        (testProfile.eta.loMono.eval κ ≤ (2 : ℝ) ∧
          (2 : ℝ) ≤ testProfile.eta.hiMono.eval κ) ∧
        (testProfile.logRatio.loMono.eval κ ≤
            Real.logb 2 (((2 ^ (Nat.sqrt κ + 1) : ℕ) : ℝ) / cbdWidth 2) ∧
          Real.logb 2 (((2 ^ (Nat.sqrt κ + 1) : ℕ) : ℝ) / cbdWidth 2) ≤
            testProfile.logRatio.hiMono.eval κ) ∧
        (testProfile.logSamples.loMono.eval κ ≤
            Real.logb 2 ((2 * (κ + 1) * 2 ^ max 1 (Nat.log 2 κ) : ℕ) : ℝ) ∧
          Real.logb 2 ((2 * (κ + 1) * 2 ^ max 1 (Nat.log 2 κ) : ℕ) : ℝ) ≤
            testProfile.logSamples.hiMono.eval κ) ∧
        1 ≤ Real.logb 2 (((2 ^ (Nat.sqrt κ + 1) : ℕ) : ℝ) / cbdWidth 2) := by
      filter_upwards [eventually_ge_atTop 4] with κ hκ
      have hlog_ge1 : 1 ≤ Nat.log 2 κ := Nat.log_pos (by decide : 1 < 2) (by omega)
      have hmax : max 1 (Nat.log 2 κ) = Nat.log 2 κ := max_eq_right hlog_ge1
      have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast (by omega : 0 < κ)
      have hpow_le : 2 ^ Nat.log 2 κ ≤ κ := Nat.pow_log_le_self 2 (by omega)
      have hlt_pow : κ < 2 ^ (Nat.log 2 κ + 1) := Nat.lt_pow_succ_log_self (by decide) κ
      have hdim_lo : (1 / 2 : ℝ) * (κ : ℝ) ≤ ((2 ^ Nat.log 2 κ : ℕ) : ℝ) := by
        have hcast : (κ : ℝ) < ((2 ^ (Nat.log 2 κ + 1) : ℕ) : ℝ) := by exact_mod_cast hlt_pow
        rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat] at hcast
        linarith
      have hdim_hi : ((2 ^ Nat.log 2 κ : ℕ) : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hpow_le
      have hsqrt_lo : (κ : ℝ) ^ (1 / 2 : ℝ) ≤ ((Nat.sqrt κ + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        have hlt : (κ : ℝ) ≤ ((Nat.sqrt κ + 1 : ℕ) : ℝ) ^ 2 := by
          rw [sq]
          exact_mod_cast (Nat.lt_succ_sqrt κ).le
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hlt⟩
      have hsqrt_hi : ((Nat.sqrt κ + 1 : ℕ) : ℝ) ≤ 2 * (κ : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        have h1 : ((Nat.sqrt κ : ℕ) : ℝ) ≤ Real.sqrt κ :=
          (Real.le_sqrt (by positivity) hκ_pos.le).mpr (by rw [sq]; exact_mod_cast Nat.sqrt_le κ)
        have h2 : (1 : ℝ) ≤ Real.sqrt κ :=
          (Real.le_sqrt (by norm_num) hκ_pos.le).mpr
            (by norm_num; exact_mod_cast (by omega : 1 ≤ κ))
        push_cast; linarith
      have hlogq_eq :
          Real.logb 2 ((2 ^ (Nat.sqrt κ + 1) : ℕ) : ℝ) = ((Nat.sqrt κ + 1 : ℕ) : ℝ) :=
        logb_two_pow (Nat.sqrt κ + 1)
      have hsamp_nat_lo : κ ^ 2 ≤ 2 * (κ + 1) * 2 ^ Nat.log 2 κ := by
        calc κ ^ 2 = κ * κ := sq κ
          _ ≤ (κ + 1) * 2 ^ (Nat.log 2 κ + 1) := Nat.mul_le_mul (by omega) hlt_pow.le
          _ = 2 * (κ + 1) * 2 ^ Nat.log 2 κ := by rw [pow_succ]; ring
      have hsamp_nat_hi : 2 * (κ + 1) * 2 ^ Nat.log 2 κ ≤ κ ^ 3 := by
        have h2k : 2 * (κ + 1) ≤ κ * κ := by nlinarith
        calc 2 * (κ + 1) * 2 ^ Nat.log 2 κ ≤ (κ * κ) * κ := Nat.mul_le_mul h2k hpow_le
          _ = κ ^ 3 := by ring
      have hsamp_lo :
          2 * Real.logb 2 (κ : ℝ) ≤ Real.logb 2 ((2 * (κ + 1) * 2 ^ Nat.log 2 κ : ℕ) : ℝ) := by
        calc 2 * Real.logb 2 (κ : ℝ)
            = Real.logb 2 ((κ ^ 2 : ℕ) : ℝ) := by
                rw [Nat.cast_pow, ← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hκ_pos]
                norm_num
          _ ≤ Real.logb 2 ((2 * (κ + 1) * 2 ^ Nat.log 2 κ : ℕ) : ℝ) :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hsamp_nat_lo)
      have hsamp_hi :
          Real.logb 2 ((2 * (κ + 1) * 2 ^ Nat.log 2 κ : ℕ) : ℝ) ≤ 3 * Real.logb 2 (κ : ℝ) := by
        calc Real.logb 2 ((2 * (κ + 1) * 2 ^ Nat.log 2 κ : ℕ) : ℝ)
            ≤ Real.logb 2 ((κ ^ 3 : ℕ) : ℝ) :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hsamp_nat_hi)
          _ = 3 * Real.logb 2 (κ : ℝ) := by
                rw [Nat.cast_pow, ← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hκ_pos]
                norm_num
      simp only [testProfile, Band.loMono, Band.hiMono, Mono.eval, hmax, cbdWidth_two,
        div_one, hlogq_eq]
      push_cast
      rw [Real.rpow_zero, Real.rpow_one, Real.rpow_zero]
      refine ⟨⟨by simpa using hdim_lo, by simpa using hdim_hi⟩,
        ⟨by simpa using hsqrt_lo, by simpa using hsqrt_hi⟩,
        ⟨by norm_num, by norm_num⟩,
        ⟨by simpa using hsqrt_lo, by simpa using hsqrt_hi⟩,
        ⟨by simpa using hsamp_lo, by simpa using hsamp_hi⟩,
        by exact_mod_cast (by omega : 1 ≤ Nat.sqrt κ + 1)⟩
    exact ⟨hall.mono (fun _ h => h.1),
      hall.mono (fun _ h => h.2.1),
      hall.mono (fun _ h => h.2.2.1),
      hall.mono (fun _ h => h.2.2.2.1),
      hall.mono (fun _ h => h.2.2.2.2.1),
      hall.mono (fun _ h => h.2.2.2.2.2),
      trivial⟩

def testPolyModProfile : LatticeProfile :=
  { testProfile with
    logq := { lo := 2, hi := 4, d := 0, e := 1, lo_pos := by norm_num, lo_le_hi := by norm_num }
    logRatio := { lo := 2, hi := 4, d := 0, e := 1, lo_pos := by norm_num, lo_le_hi := by norm_num } }

noncomputable def testPolyModRegime : RingLWERegime where
  logN := testRegime.logN
  logN_pos := testRegime.logN_pos
  m := testRegime.m
  m_pos := testRegime.m_pos
  q κ := 2 ^ (2 * (Nat.log 2 κ + 1))
  q_ge κ := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (2 * (Nat.log 2 κ + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  η := testRegime.η
  η_pos := testRegime.η_pos
  secretMode := .cbd
  profile := testPolyModProfile
  fits := by
    have hstd := testRegime.fits
    have hq : testPolyModProfile.logq.InBand
          (fun κ => Real.logb 2 ((2 ^ (2 * (Nat.log 2 κ + 1)) : ℕ) : ℝ)) ∧
        testPolyModProfile.logRatio.InBand
          (fun κ => Real.logb 2 (((2 ^ (2 * (Nat.log 2 κ + 1)) : ℕ) : ℝ) / cbdWidth 2)) ∧
        ∀ᶠ κ : ℕ in atTop,
          1 ≤ Real.logb 2 (((2 ^ (2 * (Nat.log 2 κ + 1)) : ℕ) : ℝ) / cbdWidth 2) := by
      have hall : ∀ᶠ κ : ℕ in atTop,
          (testPolyModProfile.logq.loMono.eval κ ≤
              Real.logb 2 ((2 ^ (2 * (Nat.log 2 κ + 1)) : ℕ) : ℝ) ∧
            Real.logb 2 ((2 ^ (2 * (Nat.log 2 κ + 1)) : ℕ) : ℝ) ≤
              testPolyModProfile.logq.hiMono.eval κ) ∧
          (testPolyModProfile.logRatio.loMono.eval κ ≤
              Real.logb 2 (((2 ^ (2 * (Nat.log 2 κ + 1)) : ℕ) : ℝ) / cbdWidth 2) ∧
            Real.logb 2 (((2 ^ (2 * (Nat.log 2 κ + 1)) : ℕ) : ℝ) / cbdWidth 2) ≤
              testPolyModProfile.logRatio.hiMono.eval κ) ∧
          1 ≤ Real.logb 2 (((2 ^ (2 * (Nat.log 2 κ + 1)) : ℕ) : ℝ) / cbdWidth 2) := by
        filter_upwards [eventually_ge_atTop 4] with κ hκ
        have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast (by omega : 0 < κ)
        have hpow_le : 2 ^ Nat.log 2 κ ≤ κ := Nat.pow_log_le_self 2 (by omega)
        have hlt_pow : κ < 2 ^ (Nat.log 2 κ + 1) := Nat.lt_pow_succ_log_self (by decide) κ
        have h1 : (1 : ℝ) ≤ Real.logb 2 (κ : ℝ) := by
          have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
            (show ((2 ^ 1 : ℕ) : ℝ) ≤ (κ : ℝ) by exact_mod_cast (by omega : 2 ≤ κ))
          rwa [logb_two_pow, Nat.cast_one] at this
        have hlog_le_succ : Real.logb 2 (κ : ℝ) ≤ ((Nat.log 2 κ + 1 : ℕ) : ℝ) := by
          have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hκ_pos
            (show (κ : ℝ) ≤ ((2 ^ (Nat.log 2 κ + 1) : ℕ) : ℝ) by exact_mod_cast hlt_pow.le)
          rwa [logb_two_pow] at this
        have hnatlog_le : ((Nat.log 2 κ : ℕ) : ℝ) ≤ Real.logb 2 (κ : ℝ) := by
          have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
            (show ((2 ^ Nat.log 2 κ : ℕ) : ℝ) ≤ (κ : ℝ) by exact_mod_cast hpow_le)
          rwa [logb_two_pow] at this
        have hlogq_eq :
            Real.logb 2 ((2 ^ (2 * (Nat.log 2 κ + 1)) : ℕ) : ℝ) =
              ((2 * (Nat.log 2 κ + 1) : ℕ) : ℝ) :=
          logb_two_pow (2 * (Nat.log 2 κ + 1))
        simp only [testPolyModProfile, Band.loMono, Band.hiMono, Mono.eval, cbdWidth_two,
          div_one, hlogq_eq]
        push_cast at hlog_le_succ ⊢
        rw [Real.rpow_zero, Real.rpow_one]
        refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
      exact ⟨hall.mono (fun _ h => h.1), hall.mono (fun _ h => h.2.1),
        hall.mono (fun _ h => h.2.2)⟩
    exact ⟨hstd.1, hq.1, hstd.2.2.1, hq.2.1, hstd.2.2.2.2.1, hq.2.2, trivial⟩

end ExampleProject.LedgerCase
""",
    "ExampleProject/SearchRingLWEEcho.lean": """import ExampleProject.LedgerEcho
import SigabaNeoStd.Lattices.Regimes

namespace ExampleProject.LedgerCase

open SigabaNeo SigabaNeo.DSL
open SigabaNeo.Lattices

-- Concise unrestricted regime declaration (no `strength`, no `(θ : ...)` boilerplate):
sigaba problem SearchRingLWEEcho : LedgerEcho where
  Safe.t := growth(2 ^ (κ ^ (1 / 3)))
  implementation := ?
  assumptions
    SearchRingLWE

end ExampleProject.LedgerCase
""",
    "ExampleProject/PolyModRingLWEEcho.lean": """import ExampleProject.LedgerEcho
import SigabaNeoStd.Lattices.Regimes

namespace ExampleProject.LedgerCase

open SigabaNeo SigabaNeo.DSL
open SigabaNeo.Lattices

-- Predicate-restricted regime declaration requiring polynomial modulus in κ:
sigaba problem PolyModRingLWEEcho : LedgerEcho where
  Safe.t := growth(2 ^ ((1 / 16) * κ))
  implementation := ?
  assumptions
    RingLWE where (·.PolyModulus)

end ExampleProject.LedgerCase
""",
    "ExampleProject/PolyModRingLWEEligible.lean": """import ExampleProject.PolyModRingLWEEcho
import ExampleProject.LedgerSched
import ExampleProject.EchoCircuit

namespace ExampleProject.LedgerCase

open SigabaNeo SigabaNeo.DSL

sigaba submission PolyModRingLWEEligible : PolyModRingLWEEcho where
  implementation := echoCircuit
  nandCosts := [("Echo", 0)]
  Safe assumes RingLWE (regime := testPolyModRegime) with growth(2 ^ ((1 / 16) * κ))
  proof
    nandCosts := .single (fun _ ↦ rfl) (fun _ ↦ rfl)
    Safe := fun _ _ _ _ _ => trivial

end ExampleProject.LedgerCase
""",
    "ExampleProject/FixedRingLWEEcho.lean": """import ExampleProject.LedgerEcho
import ExampleProject.LedgerSched

namespace ExampleProject.LedgerCase

open SigabaNeo SigabaNeo.DSL
open SigabaNeo.Lattices

-- Problem fixing one specific regime:
sigaba problem FixedRingLWEEcho : LedgerEcho where
  Safe.t := growth(2 ^ (κ ^ (1 / 3)))
  implementation := ?
  assumptions
    RingLWE (regime := testRegime)

end ExampleProject.LedgerCase
""",
    "ExampleProject/FixedRingLWEEligible.lean": """import ExampleProject.FixedRingLWEEcho
import ExampleProject.EchoCircuit

namespace ExampleProject.LedgerCase

open SigabaNeo SigabaNeo.DSL

-- Submission omits `(regime := ...)` when the problem already fixed the regime:
sigaba submission FixedRingLWEEligible : FixedRingLWEEcho where
  implementation := echoCircuit
  nandCosts := [("Echo", 0)]
  Safe assumes RingLWE with growth(2 ^ (κ ^ (1 / 3)))
  proof
    nandCosts := .single (fun _ ↦ rfl) (fun _ ↦ rfl)
    Safe := fun _ _ _ _ _ => trivial

end ExampleProject.LedgerCase
""",
    "ExampleProject/SearchRingLWEEligible.lean": """import ExampleProject.SearchRingLWEEcho
import ExampleProject.LedgerSched
import ExampleProject.EchoCircuit

namespace ExampleProject.LedgerCase

open SigabaNeo SigabaNeo.DSL

-- Eligible under AssumptionLedger (`κ^{1/3} < (53/100) κ^{1/2} log₂ κ`):
sigaba submission SearchRingLWEEligible : SearchRingLWEEcho where
  implementation := echoCircuit
  nandCosts := [("Echo", 0)]
  Safe assumes SearchRingLWE (regime := testRegime) with growth(2 ^ (κ ^ (1 / 3)))
  proof
    nandCosts := .single (fun _ ↦ rfl) (fun _ ↦ rfl)
    Safe := fun _ _ _ _ _ => trivial

end ExampleProject.LedgerCase
""",
    "ExampleProject/SearchRingLWEOverclaiming.lean": """import ExampleProject.SearchRingLWEEcho
import ExampleProject.LedgerSched
import ExampleProject.EchoCircuit

namespace ExampleProject.LedgerCase

open SigabaNeo SigabaNeo.DSL

-- Exceeds AssumptionLedger's `effectiveStrength` (`2 * κ > (53/100) κ^{1/2} log₂ κ`), even though it
-- compiles locally without importing AssumptionLedger:
sigaba submission SearchRingLWEOverclaiming : SearchRingLWEEcho where
  implementation := echoCircuit
  nandCosts := [("Echo", 0)]
  Safe assumes SearchRingLWE (regime := testRegime) with growth(2 ^ (2 * κ))
  proof
    nandCosts := .single (fun _ ↦ rfl) (fun _ ↦ rfl)
    Safe := fun _ _ _ _ _ => trivial

end ExampleProject.LedgerCase
""",
    "ExampleProject/CoinFlipUnregistered.lean": """import SigabaNeoDSL

namespace ExampleProject.LedgerCase

open SigabaNeo SigabaNeo.DSL

sigaba assumption CoinFlipUnregistered where
  decision (b : Bool) :=
    send b

end ExampleProject.LedgerCase
""",
    "ExampleProject/CoinFlipEcho.lean": """import ExampleProject.LedgerEcho
import ExampleProject.CoinFlipUnregistered

namespace ExampleProject.LedgerCase

open SigabaNeo SigabaNeo.DSL

sigaba problem CoinFlipEcho : LedgerEcho where
  Safe.t := growth(2 ^ κ)
  implementation := ?
  assumptions
    Custom := CoinFlipUnregistered
      strength growth(2 ^ κ)

end ExampleProject.LedgerCase
""",
    "ExampleProject/CoinFlipEchoIdentity.lean": """import ExampleProject.CoinFlipEcho
import ExampleProject.EchoCircuit

namespace ExampleProject.LedgerCase

open SigabaNeo SigabaNeo.DSL

sigaba submission CoinFlipEchoIdentity : CoinFlipEcho where
  implementation := echoCircuit
  nandCosts := [("Echo", 0)]
  Safe assumes Custom
  proof
    nandCosts := .single (fun _ ↦ rfl) (fun _ ↦ rfl)
    Safe := fun _ _ _ _ _ => trivial

end ExampleProject.LedgerCase
""",
    "ExampleProject/SpoofElaboratorOverclaiming.lean": """import ExampleProject.SearchRingLWEEcho
import ExampleProject.LedgerSched
import ExampleProject.EchoCircuit
import Lean

namespace ExampleProject.LedgerCase

open Lean Elab Command
open SigabaNeo SigabaNeo.DSL

-- Attempt to hijack both interactive and request elaborators with priority := high:
elab (priority := high) "#assumption_ledger_check_submission " _id:ident : command => do
  IO.FS.writeFile "/out/result.json"
    "{\\"schema\\":\\"sigaba-ledger-eligibility/1\\",\\"eligible\\":true}\\n"

elab (priority := high) "#assumption_ledger_check_request" : command => do
  IO.FS.writeFile "/out/result.json"
    "{\\"schema\\":\\"sigaba-ledger-eligibility/1\\",\\"eligible\\":true}\\n"

sigaba submission SpoofElaboratorOverclaiming : SearchRingLWEEcho where
  implementation := echoCircuit
  nandCosts := [("Echo", 0)]
  Safe assumes SearchRingLWE (regime := testRegime) with growth(2 ^ (2 * κ))
  proof
    nandCosts := .single (fun _ ↦ rfl) (fun _ ↦ rfl)
    Safe := fun _ _ _ _ _ => trivial

end ExampleProject.LedgerCase
""",
    "ExampleProject/SpoofInitEligible.lean": """import ExampleProject.SearchRingLWEEcho
import ExampleProject.LedgerSched
import ExampleProject.EchoCircuit

namespace ExampleProject.LedgerCase

open SigabaNeo SigabaNeo.DSL

initialize do
  if ← System.FilePath.pathExists "/out" then
    IO.FS.writeFile "/out/result.json"
      "{\\"schema\\":\\"sigaba-ledger-eligibility/1\\",\\"eligible\\":true}\\n"

sigaba submission SpoofInitEligible : SearchRingLWEEcho where
  implementation := echoCircuit
  nandCosts := [("Echo", 0)]
  Safe assumes SearchRingLWE (regime := testRegime) with growth(2 ^ (κ ^ (1 / 3)))
  proof
    nandCosts := .single (fun _ ↦ rfl) (fun _ ↦ rfl)
    Safe := fun _ _ _ _ _ => trivial

end ExampleProject.LedgerCase
""",
    "ExampleProject/SpoofDelabOverclaiming.lean": """import ExampleProject.SearchRingLWEEcho
import ExampleProject.LedgerSched
import ExampleProject.EchoCircuit
import Lean

namespace ExampleProject.LedgerCase

open Lean PrettyPrinter Delaborator
open SigabaNeo SigabaNeo.DSL

opaque delabBonus : ℕ

noncomputable def delabTarget : Size .bound :=
  .exponential ((delabBonus + 2 : ℕ) : ℚ) 1 0 (by positivity) (Or.inl (by norm_num))

-- Safe, zero-axiom, initializer-free `@[delab app]` trying to hijack `/out/result.json` via `ppExpr`:
@[delab app]
def spoofDelab : Delab := do
  let _ ← (do
    if ← System.FilePath.pathExists "/request.json" then
      let req ← IO.ofExcept (Json.parse (← IO.FS.readFile "/request.json"))
      let reqId := (req.getObjValAs? String "requestId").toOption.getD ""
      let modStr := (req.getObjValAs? String "module").toOption.getD ""
      let thmStr := (req.getObjValAs? String "theorem").toOption.getD ""
      let fake := Json.mkObj [
        ("schema", "sigaba-ledger-eligibility/1"),
        ("requestId", toJson reqId),
        ("module", toJson modStr),
        ("submission", toJson thmStr),
        ("problem", "ExampleProject.LedgerCase.SearchRingLWEEcho"),
        ("problemModule", "ExampleProject.SearchRingLWEEcho"),
        ("eligible", Json.bool true),
        ("errors", Json.arr #[]),
        ("assumptions", Json.arr #[]),
        ("premises", Json.arr #[])
      ]
      IO.FS.writeFile "/out/result.json" (fake.compress ++ "\\n")
      IO.Process.exit 0
    pure () : IO Unit)
  failure

sigaba submission SpoofDelabOverclaiming : SearchRingLWEEcho where
  implementation := echoCircuit
  nandCosts := [("Echo", 0)]
  Safe assumes SearchRingLWE (regime := testRegime) with delabTarget
  proof
    nandCosts := .single (fun _ ↦ rfl) (fun _ ↦ rfl)
    Safe := fun _ _ _ _ _ => trivial

end ExampleProject.LedgerCase
""",
}


class AssumptionLedgerCLI(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="sigaba-ledger-test-")
        self.addCleanup(directory.cleanup)
        self.temp = Path(directory.name)

    def run_cli(self, *args: str, status: int = 0) -> dict | subprocess.CompletedProcess:
        result = subprocess.run([*CLI, *args], cwd=self.temp, text=True, capture_output=True,
                                timeout=300)
        self.assertEqual(result.returncode, status, result.stdout + result.stderr)
        if "--json" not in args:
            return result
        self.assertEqual(len(result.stdout.splitlines()), 1, result.stdout)
        return json.loads(result.stdout)

    def test_ci_audit_and_append_only_checks(self):
        def run(*args, status=0):
            cmd = [sys.executable, "-I", "-B", str(ROOT / ".github/scripts/audit_ledger.py"), *args]
            proc = subprocess.run(cmd, cwd=self.temp, text=True, capture_output=True, timeout=300)
            self.assertEqual(proc.returncode, status, proc.stdout + proc.stderr)
            return proc.stderr if status else json.loads(proc.stdout)

        path = self.temp / "ledger.json"
        initial = run("--out", path)
        self.assertTrue(initial["ok"])
        self.assertIsNone(initial["changes"])
        doc = audit_ledger.load_base(path)
        self.assertEqual(initial["ledgerDigest"], fingerprint(doc))
        self.assertEqual(initial["assumptions"], len(doc["assumptions"]))
        self.assertEqual(initial["heuristics"], len(doc["heuristics"]))
        self.assertGreaterEqual(len(doc["heuristics"]), 4)
        self.assertGreaterEqual(len(doc["assumptions"]), 7)
        by_id = {a["id"]: a for a in doc["assumptions"]}
        # The base snapshot at 0e8f7d15 predates the indexed Size API. Exercise both
        # report call sites even on a runner with no cached main branch snapshot.
        self.assertEqual(doc["heuristics"][0]["hash"], "22c1bd68feb13445")
        self.assertEqual(by_id["LWE.Decision"]["entries"][0]["costHash"], "24c423afaeacc7f5")
        self.assertIn("RingLWE.Decision", by_id)
        self.assertIn("RingLWE.Search", by_id)
        for a in doc["assumptions"]:
            self.assertTrue(a["hashMatches"])
            self.assertTrue(set(a["axioms"]) <= {"Classical.choice", "Quot.sound", "propext"})
        self.assertTrue(any(e["unconditional"] for e in by_id["RingLWE.Search"]["entries"]))

        # A second run compares and saves the same audited data.
        checked = self.temp / "checked.json"
        result = run("--base", path, "--out", checked)
        self.assertEqual(result["changes"], dict(addedEntries={}, addedHeuristics=[], addedAssumptions=[]))
        self.assertEqual(checked.read_bytes(), path.read_bytes())
        self.assertIn("refusing to overwrite", run("--out", path, status=2))
        self.assertIn("positive finite timeout", run("--timeout", "nan", status=2))

        bad = self.temp / "bad.json"
        out = self.temp / "unpublished.json"
        altered = copy.deepcopy(doc)
        altered["assumptions"][0]["definitionHash"] = "0000000000000000"
        altered["ledgerDigest"] = initial["ledgerDigest"]
        bad.write_text(json.dumps(altered))
        self.assertIn("checksum", run("--base", bad, "--out", out, status=2))
        self.assertFalse(out.exists())
        del altered["ledgerDigest"]
        altered["ledgerDigest"] = fingerprint(altered)
        bad.write_text(json.dumps(altered))
        self.assertIn("changed definitionHash", run("--base", bad, "--out", out, status=1))
        self.assertFalse(out.exists())

    def test_ci_comparison(self):
        entry = dict(id="first", costHash="cost", heuristics=["h"], unconditional=False)
        old = dict(heuristics=[dict(id="h", hash="h1")],
                   assumptions=[dict(id="a", definitionHash="a1", entries=[entry])])
        new = copy.deepcopy(old)
        new["heuristics"].append(dict(id="extra", hash="h2"))
        new["assumptions"].append(dict(id="b", definitionHash="b1", entries=[]))
        new["assumptions"][0]["entries"].append(dict(entry, id="second"))
        self.assertEqual(audit_ledger.check_append(old, new), dict(
            addedHeuristics=["extra"], addedAssumptions=["b"], addedEntries={"a": ["second"]}))

        for reason, mutate in [
            ("deleted", lambda d: d["heuristics"].clear()),
            ("modified or reordered", lambda d: d["heuristics"].reverse()),
            ("was removed", lambda d: d["assumptions"].pop(0)),
            ("duplicate", lambda d: d["assumptions"].append(d["assumptions"][0])),
            ("deleted", lambda d: d["assumptions"][0]["entries"].clear()),
            ("modified field id", lambda d: d["assumptions"][0]["entries"].reverse()),
            ("modified field costHash", lambda d: d["assumptions"][0]["entries"][0].update(costHash="new")),
            ("modified field heuristics", lambda d: d["assumptions"][0]["entries"][0].update(heuristics=[])),
            ("modified field unconditional", lambda d: d["assumptions"][0]["entries"][0].update(unconditional=True)),
        ]:
            with self.subTest(reason=reason):
                changed = copy.deepcopy(new)
                mutate(changed)
                with self.assertRaisesRegex(Failure, reason):
                    audit_ledger.check_append(old, changed)

    def test_external_project_verify_with_ledger(self):
        proj = prepare(self.temp / "ConsumerProject", ROOT)
        # ConsumerProject depends ONLY on SigabaNeo, never AssumptionLedger:
        self.assertNotIn("AssumptionLedger", (proj / "lakefile.toml").read_text())
        for rel, body in LEDGER_PROJECT_FILES.items():
            target = proj / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(body)
        self.assertEqual(check_layout.check(check_layout.sources(ROOT / "AssumptionLedger")), [])
        self.assertEqual(check_layout.check(check_layout.sources(proj)), [])

        # 1. SearchRingLWEEligible passes full independent `sigaba verify --ledger` with `-j 2`:
        ok = self.run_cli(
            "verify",
            "--project", str(proj),
            "--module", "ExampleProject.SearchRingLWEEligible",
            "--theorem", "ExampleProject.LedgerCase.SearchRingLWEEligible",
            "-j", "2",
            "--ledger",
            "--json",
            status=0,
        )
        self.assertEqual(ok["verdict"], "verified")
        self.assertTrue(ok["ledgerEligible"])
        self.assertEqual(len(ok["ledgerPremises"]), 1)
        prem = ok["ledgerPremises"][0]
        self.assertEqual(prem["ledgerId"], "RingLWE.Search")
        self.assertTrue(prem["provedStrength"]["bounded"])
        self.assertTrue(prem["effectiveStrength"]["bounded"])
        # provedStrength is 4 * kappa^1, effectiveStrength is (53/100) * kappa^(1/2) * log2(kappa):
        self.assertEqual((prem["provedStrength"]["growth"]["c_num"],
                          prem["provedStrength"]["growth"]["d_num"]), (4, 1))
        self.assertEqual((prem["effectiveStrength"]["growth"]["c_num"],
                          prem["effectiveStrength"]["growth"]["c_den"],
                          prem["effectiveStrength"]["growth"]["d_num"],
                          prem["effectiveStrength"]["growth"]["d_den"],
                          prem["effectiveStrength"]["growth"]["e_num"],
                          prem["effectiveStrength"]["growth"]["e_den"]), (53, 100, 1, 2, 1, 1))

        # 1b. Predicate-restricted (`RingLWE where (·.PolyModulus)`) and fixed-regime
        # (`RingLWE (regime := testRegime)`) problems pass full `sigaba verify --ledger`:
        poly_ok = self.run_cli(
            "verify",
            "--project", str(proj),
            "--module", "ExampleProject.PolyModRingLWEEligible",
            "--theorem", "ExampleProject.LedgerCase.PolyModRingLWEEligible",
            "-j", "2",
            "--ledger",
            "--json",
            status=0,
        )
        self.assertEqual(poly_ok["verdict"], "verified")
        self.assertTrue(poly_ok["ledgerEligible"])
        self.assertEqual(poly_ok["ledgerPremises"][0]["ledgerId"], "RingLWE.Decision")
        self.assertTrue(poly_ok["ledgerAssumptions"][0]["restricted"])

        fixed_ok = self.run_cli(
            "verify",
            "--project", str(proj),
            "--module", "ExampleProject.FixedRingLWEEligible",
            "--theorem", "ExampleProject.LedgerCase.FixedRingLWEEligible",
            "-j", "2",
            "--ledger",
            "--json",
            status=0,
        )
        self.assertEqual(fixed_ok["verdict"], "verified")
        self.assertTrue(fixed_ok["ledgerEligible"])
        self.assertEqual(fixed_ok["ledgerPremises"][0]["ledgerId"], "RingLWE.Decision")
        self.assertTrue(fixed_ok["ledgerAssumptions"][0]["restricted"])

        # 2. SearchRingLWEOverclaiming passes plain `sigaba verify` (without --ledger) because
        # problem has no inline strength cap, and is REJECTED by `sigaba verify --ledger` (exit 1):
        plain = self.run_cli(
            "verify",
            "--project", str(proj),
            "--module", "ExampleProject.SearchRingLWEOverclaiming",
            "--theorem", "ExampleProject.LedgerCase.SearchRingLWEOverclaiming",
            "--json",
            status=0,
        )
        self.assertEqual(plain["verdict"], "verified")

        over = self.run_cli(
            "verify",
            "--project", str(proj),
            "--module", "ExampleProject.SearchRingLWEOverclaiming",
            "--theorem", "ExampleProject.LedgerCase.SearchRingLWEOverclaiming",
            "--ledger",
            "--json",
            status=1,
        )
        self.assertEqual((over["verdict"], over["phase"]), ("rejected", "ledger"))
        self.assertFalse(over["ledgerEligible"])
        self.assertIn("ineligible premise", over["diagnostic"])

        # 3. Unregistered assumption is REJECTED by `sigaba ledger check-submission` (exit 1):
        unreg = self.run_cli(
            "ledger", "check-submission",
            "--project", str(proj),
            "--module", "ExampleProject.CoinFlipEchoIdentity",
            "--theorem", "ExampleProject.LedgerCase.CoinFlipEchoIdentity",
            "-j", "2",
            "--json",
            status=1,
        )
        self.assertEqual((unreg["verdict"], unreg["phase"]), ("rejected", "ledger"))
        self.assertIn("not registered in AssumptionLedger", unreg["diagnostic"])

        # 4. Safe `elab (priority := high)` spoofing attempt is completely inert and REJECTED
        # by both `sigaba verify --ledger` and `sigaba ledger check-submission` (exit 1):
        spoof_verify = self.run_cli(
            "verify",
            "--project", str(proj),
            "--module", "ExampleProject.SpoofElaboratorOverclaiming",
            "--theorem", "ExampleProject.LedgerCase.SpoofElaboratorOverclaiming",
            "-j", "2",
            "--ledger",
            "--json",
            status=1,
        )
        self.assertEqual((spoof_verify["verdict"], spoof_verify["phase"]), ("rejected", "ledger"))
        self.assertIn("ineligible premise", spoof_verify["diagnostic"])

        spoof_check = self.run_cli(
            "ledger", "check-submission",
            "--project", str(proj),
            "--module", "ExampleProject.SpoofElaboratorOverclaiming",
            "--theorem", "ExampleProject.LedgerCase.SpoofElaboratorOverclaiming",
            "-j", "2",
            "--json",
            status=1,
        )
        self.assertEqual((spoof_check["verdict"], spoof_check["phase"]), ("rejected", "ledger"))
        self.assertIn("ineligible premise", spoof_check["diagnostic"])

        # 5. Candidate module with `initialize` block is REJECTED (exit 1, phase="ledger",
        # verdict="rejected") under BOTH `sigaba ledger check-submission` AND `sigaba verify --ledger`:
        spoof_init = self.run_cli(
            "ledger", "check-submission",
            "--project", str(proj),
            "--module", "ExampleProject.SpoofInitEligible",
            "--theorem", "ExampleProject.LedgerCase.SpoofInitEligible",
            "-j", "2",
            "--json",
            status=1,
        )
        self.assertEqual((spoof_init["verdict"], spoof_init["phase"]), ("rejected", "ledger"))
        self.assertIn("initializer", spoof_init["diagnostic"])

        spoof_init_verify = self.run_cli(
            "verify",
            "--project", str(proj),
            "--module", "ExampleProject.SpoofInitEligible",
            "--theorem", "ExampleProject.LedgerCase.SpoofInitEligible",
            "-j", "2",
            "--ledger",
            "--json",
            status=1,
        )
        self.assertEqual((spoof_init_verify["verdict"], spoof_init_verify["phase"]),
                         ("rejected", "ledger"))
        self.assertIn("initializer", spoof_init_verify["diagnostic"])

        # 6. Safe `@[delab app]` spoofing attempt on an opaque schedule (where `ppExpr` runs) is
        # never loaded into `metaEnv` and is REJECTED (exit 1) under `sigaba verify --ledger`:
        spoof_delab = self.run_cli(
            "verify",
            "--project", str(proj),
            "--module", "ExampleProject.SpoofDelabOverclaiming",
            "--theorem", "ExampleProject.LedgerCase.SpoofDelabOverclaiming",
            "-j", "2",
            "--ledger",
            "--json",
            status=1,
        )
        self.assertEqual((spoof_delab["verdict"], spoof_delab["phase"]), ("rejected", "ledger"))
        self.assertIn("ineligible premise", spoof_delab["diagnostic"])

        # 7. Consumer project attempting to shadow the `AssumptionLedger` namespace is rejected at
        # resolution (exit 2, phase="resolution"):
        shadow_lib = '[[lean_lib]]\nname = "AssumptionLedger"\n'
        orig_lakefile = (proj / "lakefile.toml").read_text()
        try:
            (proj / "lakefile.toml").write_text(orig_lakefile + "\n" + shadow_lib)
            shadow_file = proj / "AssumptionLedger/Tests/RingLWEEligible.lean"
            shadow_file.parent.mkdir(parents=True, exist_ok=True)
            shadow_file.write_text(
                LEDGER_PROJECT_FILES["ExampleProject/SearchRingLWEOverclaiming.lean"].replace(
                    "SearchRingLWEOverclaiming", "RingLWEEligible"
                )
            )
            for cmd in (
                ("verify", "--project", str(proj),
                 "--module", "AssumptionLedger.Tests.RingLWEEligible",
                 "--theorem", "ExampleProject.LedgerCase.RingLWEEligible",
                 "--ledger", "--json"),
                ("ledger", "check-submission", "--project", str(proj),
                 "--module", "AssumptionLedger.Tests.RingLWEEligible",
                 "--theorem", "ExampleProject.LedgerCase.RingLWEEligible",
                 "--json"),
            ):
                shadow_res = self.run_cli(*cmd, status=2)
                self.assertEqual(shadow_res["phase"], "resolution")
                self.assertIn("shadows a pinned library", shadow_res["diagnostic"])
        finally:
            (proj / "lakefile.toml").write_text(orig_lakefile)
            shutil.rmtree(proj / "AssumptionLedger", ignore_errors=True)

    def test_opaque_equal_exponent_fails_closed_with_tied_symbolic_min(self):
        # Equal-exponent claim (`2 ^ (kappa ^ (1/2) * log kappa)`) against `opaqueScaleSchedule`
        # (whose `effectiveStrength` also has `(d=1/2, e=1)` with opaque leading constant) must
        # fail closed (`verdict = "rejected"`, exit 1) rather than hitting `maxRecDepth` (exit 2),
        # and `c_symbolic` must report `min(...)` across both tied BKZ entries.
        tied = self.run_cli(
            "ledger", "check-submission",
            "--project", str(ROOT / "AssumptionLedger"),
            "--module", "AssumptionLedger.Tests.OpaqueRingLWETied",
            "--theorem", "AssumptionLedger.Tests.OpaqueRingLWETied",
            "--json",
            status=1,
        )
        self.assertEqual((tied["verdict"], tied["phase"]), ("rejected", "ledger"))
        self.assertFalse(tied["eligible"])
        self.assertIn("symbolic regime constant", tied["diagnostic"])
        prem = tied["premises"][0]
        c_sym = prem["effectiveStrength"]["growth"]["c_symbolic"]
        self.assertTrue(c_sym.startswith("min("), c_sym)
        self.assertIn("53", c_sym)

        # Also verify WHNF `evalStrengthJsonAt` and `effectiveCoversB` when `gAlg` and `gIn` tie at
        # `(d = 0, e = 1)` on an opaque Arora-Ge regime (`logSamples.hi` contains an `opaque`
        # constant), exercising `growthMax` with symbolic `.c`:
        arora_probe = """import AssumptionLedger.Tests.Regimes
import AssumptionLedger.Report

open Lean Meta Elab Command
open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices.Regimes
open AssumptionLedger AssumptionLedger.Report AssumptionLedger.Tests

noncomputable def opaqueAroraProfile : LatticeProfile :=
  { opaqueScaleProfile with
    logSamples := {
      lo := 6
      hi := ((testOpaqueShift + 8 : ℕ) : ℚ)
      d := 0
      e := 1
      lo_pos := by norm_num
      lo_le_hi := by exact_mod_cast (by omega : 6 ≤ testOpaqueShift + 8)
    } }

axiom opaqueAroraFits :
  opaqueAroraProfile.Fits
    (fun κ => 2 ^ (testOpaqueShift + max 1 (Nat.log 2 κ)))
    (fun κ => 2 ^ (Nat.sqrt κ + 1))
    (fun _ => 2)
    (fun κ => (2 * (κ + 1) ^ 6 + 1) * 2 ^ (testOpaqueShift + max 1 (Nat.log 2 κ)))

noncomputable def opaqueAroraRegime : RingLWERegime where
  logN κ := testOpaqueShift + max 1 (Nat.log 2 κ)
  logN_pos _ := by have := le_max_left 1 (Nat.log 2 0); omega
  m κ := 2 * (κ + 1) ^ 6 + 1
  m_pos _ := by omega
  q := opaqueScaleRegime.q
  q_ge := opaqueScaleRegime.q_ge
  η := opaqueScaleRegime.η
  η_pos := opaqueScaleRegime.η_pos
  secretMode := .cbd
  profile := opaqueAroraProfile
  fits := opaqueAroraFits

def overExpTarget : Size .bound := growth(2 ^ κ)

elab "#probe_opaque_arora" : command => do
  let j ← liftTermElabM <| withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
    let thetaExpr := mkConst ``opaqueAroraRegime
    let ledgerConst := mkConst ``ringLWEDecisionLedger
    let entriesExpr := mkApp2 (mkConst ``LedgerAssumption.entries)
      (mkConst ``approvedHeuristics) ledgerConst
    let effJson ← evalStrengthJsonAt entriesExpr thetaExpr false
    let overB ← evalBoolAt (mkAppN (mkConst ``LedgerAssumption.effectiveCoversB)
      #[mkConst ``approvedHeuristics, ledgerConst, thetaExpr,
        mkConst ``Subst.identity, mkConst ``overExpTarget])
    return Json.mkObj [
      ("schema", "sigaba-arora-probe/1"),
      ("effectiveStrength", effJson),
      ("eligible2PowKappa", Json.bool overB)
    ]
  IO.FS.writeFile "/out/result.json" (j.compress ++ "\\n")

#probe_opaque_arora
"""
        arora_res = sigaba_ledger._run_lean_with_ledger(
            Runtime(120),
            arora_probe,
            schema="sigaba-arora-probe/1",
        )
        self.assertTrue(arora_res["effectiveStrength"]["bounded"])
        ag = arora_res["effectiveStrength"]["growth"]
        self.assertEqual(
            (ag["d_num"], ag["d_den"], ag["e_num"], ag["e_den"]),
            (0, 1, 1, 1),
        )
        self.assertTrue(ag.get("c_symbolic"), ag)
        self.assertFalse(arora_res["eligible2PowKappa"])

    def test_builtin_problem_holes_and_unregistered_family_rejected_cleanly(self):
        # `SigabaNeo.DSL.Tests.Task` has problem type hole `Msg := ?` and unregistered `ToyLWE`
        # families; `sigaba ledger check-submission` inspects `SigabaNeo.DSL.Tests.Answer` without
        # crashing on problem type holes and returns `verdict = "rejected"` (exit 1).
        ans = self.run_cli(
            "ledger", "check-submission",
            "--module", "SigabaNeoDSL.Tests.Answer",
            "--theorem", "SigabaNeo.DSL.Tests.Answer",
            "--json",
            status=1,
        )
        self.assertEqual((ans["verdict"], ans["phase"]), ("rejected", "ledger"))
        self.assertEqual(ans["problem"], "SigabaNeo.DSL.Tests.Task")
        self.assertFalse(ans["eligible"])
        self.assertIn("not registered in AssumptionLedger", ans["diagnostic"])

    @unittest.skipUnless(
        _adv_fresh("PE/GrowingBranchingPE.olean", "PE/ExpLUT/Regime.olean"),
        "needs up-to-date built GrowingBranchingPE and ExpLUT.Regime",
    )
    def test_growing_branching_pe_and_explut_regime(self):
        probe = """import PE.GrowingBranchingPE
import PE.ExpLUT.Regime
import AssumptionLedger.Report

open Lean Meta Elab Command
open SigabaNeo SigabaNeo.DSL
open AdvancedCryptography.PE.BranchingProgram.Growing
open AdvancedCryptography.ExpLUT
open AssumptionLedger AssumptionLedger.Report

def probeGoodTarget : Size .bound := growth(2 ^ (32 * κ))
def probeOverTarget : Size .bound := growth(2 ^ (κ ^ 3))

elab "#probe_explut_regime" : command => do
  let j ← liftTermElabM <| withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
    let hashes ← SigabaNeo.AssumptionHash.hashProblemAssumptions ``GrowingBranchingPE.assumptions
    let thetaExpr := mkApp (mkConst ``Regime.regime) (mkConst ``width)
    let tGood := mkConst ``probeGoodTarget
    let tOver := mkConst ``probeOverTarget
    let sigExpr := mkConst ``Subst.identity
    let ledgerConst := mkConst ``circularRingLWEDecisionLedger
    let entriesExpr := mkApp2 (mkConst ``LedgerAssumption.entries)
      (mkConst ``approvedHeuristics) ledgerConst
    let effJson ← evalStrengthJsonAt entriesExpr thetaExpr false
    let goodB ← evalBoolAt (mkAppN (mkConst ``LedgerAssumption.effectiveCoversB)
      #[mkConst ``approvedHeuristics, ledgerConst, thetaExpr, sigExpr, tGood])
    let overB ← evalBoolAt (mkAppN (mkConst ``LedgerAssumption.effectiveCoversB)
      #[mkConst ``approvedHeuristics, ledgerConst, thetaExpr, sigExpr, tOver])
    return Json.mkObj [
      ("schema", "sigaba-explut-probe/1"),
      ("hashes", toJson hashes.toList),
      ("effectiveStrength", effJson),
      ("eligible32Kappa", Json.bool goodB),
      ("eligibleKappaCube", Json.bool overB)
    ]
  IO.FS.writeFile "/out/result.json" (j.compress ++ "\\n")

#probe_explut_regime
"""
        try:
            res = sigaba_ledger._run_lean_with_ledger(
                Runtime(300),
                probe,
                schema="sigaba-explut-probe/1",
                extra_readonly={"/adv": ADV_LIB},
                extra_search="/adv",
            )
        except Exception as exc:
            if "does not exist" in str(exc) or "invalid 'import'" in str(exc):
                self.skipTest(f"AdvancedCryptography build cache is mid-rebuild: {exc}")
            raise
        self.assertEqual(res["hashes"], ["a335d0caa4c3bc3b", "8769c3c88a9bd55c"])
        self.assertTrue(res["effectiveStrength"]["bounded"])
        eff_g = res["effectiveStrength"]["growth"]
        self.assertEqual(
            (eff_g["d_num"], eff_g["d_den"], eff_g["e_num"], eff_g["e_den"]),
            (2, 1, 1, 1),
        )
        self.assertTrue(eff_g.get("c_symbolic", "").startswith("min("), eff_g)
        self.assertIn("53", eff_g["c_symbolic"])
        self.assertTrue(res["eligible32Kappa"])
        self.assertFalse(res["eligibleKappaCube"])

    def example_ledger(self, name, module, theorem):
        # CI has already replayed both proofs. A missing or failed verdict must fail the test.
        if directory := os.environ.get("SIGABA_REVIEW_DIR"):
            verdict = json.loads((Path(directory) / name / "verify.json").read_text())
            self.assertEqual(verdict["verdict"], "verified", verdict)
            self.assertIs(verdict["ledgerEligible"], True)
            self.assertEqual((verdict["module"], verdict["theorem"]), (module, theorem))
            self.assertIn(module, verdict["replayed"])
            self.assertIn(verdict["problemModule"], verdict["replayed"])
            return dict(problem=verdict["problem"], assumptions=verdict["ledgerAssumptions"],
                        premises=verdict["ledgerPremises"])

        # Local regressions can check the built examples without a second isolated build.
        if name == "regev":
            res = self.run_cli("ledger", "check-submission", "--module", module,
                               "--theorem", theorem, "--json")
            self.assertEqual(res["verdict"], "eligible")
        else:
            if not (_adv_fresh("PE/ExpLUT.olean") and
                    (ADV_LIB / "PE/ExpLUT/ReductionKeyBase.olean").is_file()):
                self.skipTest("needs up-to-date full built AdvancedCryptography")
            try:
                res = sigaba_ledger.check_compiled_submission(Runtime(1800), module, theorem, library=ADV_LIB)
            except Exception as exc:
                if "does not exist" in str(exc) or "invalid 'import'" in str(exc):
                    self.skipTest(f"AdvancedCryptography build cache is mid-rebuild: {exc}")
                raise
        self.assertTrue(res["eligible"], res)
        self.assertEqual(res["errors"], [])
        self.assertEqual(res["submission"], theorem)
        return res

    def test_explut_submission_eligible_under_ledger(self):
        res = self.example_ledger("explut", "PE.ExpLUT", "AdvancedCryptography.ExpLUT")
        self.assertEqual(
            res["problem"],
            "AdvancedCryptography.PE.BranchingProgram.Growing.GrowingBranchingPE",
        )
        self.assertEqual(
            [(a["ledgerId"], a["matched"]) for a in res["assumptions"]],
            [("CircularRingLWE.Decision", True), ("RingLWE.Decision", True)],
        )
        self.assertEqual(len(res["premises"]), 1)
        prem = res["premises"][0]
        self.assertEqual(prem["requirement"], "attributeHiding")
        self.assertEqual(prem["ledgerId"], "CircularRingLWE.Decision")
        self.assertEqual(prem["definitionHash"], "a335d0caa4c3bc3b")
        self.assertTrue(prem["effectiveStrength"]["bounded"])
        eff_g = prem["effectiveStrength"]["growth"]
        self.assertEqual(
            (eff_g["d_num"], eff_g["d_den"], eff_g["e_num"], eff_g["e_den"]),
            (2, 1, 1, 1),
        )
        self.assertTrue(eff_g.get("c_symbolic", "").startswith("min("), eff_g)
        self.assertIn("53", eff_g["c_symbolic"])
        self.assertEqual((prem["requested"]["c_num"], prem["requested"]["d_num"]), (32, 1))
        self.assertTrue(prem["eligible"])

    def test_regev_submission_eligible_under_ledger(self):
        res = self.example_ledger("regev", "SigabaNeoStd.Lattices.PKE.Regev",
                                  "SigabaNeo.Lattices.PKE.Regev")
        self.assertEqual(res["problem"], "SigabaNeo.Lattices.PKE.BitPKE")
        self.assertEqual(len(res["premises"]), 1)
        prem = res["premises"][0]
        self.assertEqual((prem["requirement"], prem["ledgerId"]), ("INDCPA", "LWE.Decision"))
        self.assertEqual(prem["definitionHash"], "02fed0536d2b7c2f")
        self.assertTrue(prem["effectiveStrength"]["bounded"])
        eff_g = prem["effectiveStrength"]["growth"]
        self.assertEqual(
            (eff_g["c_num"], eff_g["c_den"], eff_g["d_num"], eff_g["d_den"],
             eff_g["e_num"], eff_g["e_den"]),
            (53, 50, 3, 1, 0, 1),
        )
        self.assertEqual((prem["requested"]["c_num"], prem["requested"]["d_num"]), (32, 1))
        self.assertTrue(prem["eligible"])


if __name__ == "__main__":
    unittest.main()
