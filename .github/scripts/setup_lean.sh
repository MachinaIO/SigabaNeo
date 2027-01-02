#!/usr/bin/env bash
# Prepare a fresh Ubuntu runner. Only the submission job needs isolation and TeX.
set -euo pipefail

sudo apt-get update
sudo apt-get install -y --no-install-recommends elan zstd "$@"

# Large PTX certificates and the ExpLUT replay can exceed physical memory.
swap_dir=/
if [[ -d /mnt && $(df --output=avail /mnt | tail -1) -gt $(df --output=avail / | tail -1) ]]; then
  swap_dir=/mnt
fi
swap=$(sudo mktemp -p "$swap_dir" sigaba-swap.XXXXXXXX)
sudo fallocate -l 16G "$swap"
sudo mkswap "$swap"
sudo swapon "$swap"

elan toolchain install "$(cat lean-toolchain)"
lake exe cache get
free -h
df -h . "$swap_dir"
