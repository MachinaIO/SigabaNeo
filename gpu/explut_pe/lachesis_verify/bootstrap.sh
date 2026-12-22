#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
rev=bf40794a187f21ede9e3550bc983d5f448fa6117
repo=${LACHESIS_REPO:-/home/sora/.gemini/antigravity-cli/brain/a524258b-5d96-492e-a663-c9db8969d32b/scratch/eval_repos/lachesis}
mkdir -p upstream
git -C "$repo" archive "$rev" Lachesis | tar -x -C upstream
export MATHLIB_CACHE_DIR="$PWD/.lake/mathcache"
lake exe cache get Mathlib.Data.Nat.ChineseRemainder Mathlib.Data.ZMod.ValMinAbs \
    Mathlib.Analysis.SpecialFunctions.Pow.Real \
    Mathlib.Analysis.SpecialFunctions.Log.Base Mathlib.Tactic.Ring \
    Mathlib.Tactic.Linarith Mathlib.Tactic.DeriveFintype Mathlib.Data.Fintype.Sum Mathlib.Data.Nat.Sqrt
lake build Front.Prog Model.Step
