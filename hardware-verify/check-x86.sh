#!/usr/bin/env bash
# Run at provisioning time and on pin updates. The submission path is offline.
set -euo pipefail
cd "$(dirname "$0")"
export LAKE_CACHE_DIR="${LAKE_CACHE_DIR:-$PWD/.lake/cache}"
modules=(
  X86 Prelude Elf
  X86Proofs.Instructions.Mov.Step
  X86Proofs.Instructions.Mov.Generated.RM.Step
  X86Proofs.Instructions.Mov.Generated.R8M8.Step
  X86Proofs.Instructions.Mov.Generated.M8R8.Step
  X86Proofs.Instructions.Call.Step
  X86Proofs.Instructions.Movzx.Generated.RM8.Step
  X86Proofs.Program.Execution
)
lake --no-cache build "${modules[@]}"
lake env lean --run ../.lake/packages/x86/tools/check_trust.lean --replay --roots "${modules[@]}"
