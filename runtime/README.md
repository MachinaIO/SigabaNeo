# Native execution

Build with `cargo build` for Linux x86-64 or `cargo build --features gpu` for CUDA.
The CUDA build targets SM 89. Set `SIGABA_GPU_BACKEND=hip` at build time for
the experimental HIP adapter. HIP requires `--allow-unaudited` and HSACO payloads.
Native code runs in process. Use only trusted binaries and trusted audit records.
A digest proves byte identity. It does not authenticate the record issuer.

Run commands from this directory with paths to the matching inputs.

```sh
target/debug/sigaba-runtime plan --graph G.json --kernels K.json --audit-record A.json --out plan.json --profile-nodes --json
target/debug/sigaba-runtime bench --graph G.json --kernels K.json --audit-record A.json --json
target/debug/sigaba-runtime run --graph G.json --kernels K.json --audit-record A.json --backend gpu --plan plan.json --inputs IN --outputs OUT --json
```

Use `--backend cpu` without a GPU plan to execute a host image. Input and output
file names equal the port names. Family ports concatenate members without alignment
padding. Artifact paths start with `_local/<name>` for empty production IDs or
`prod/<production_id>/<name>` otherwise. Append `/single` for a single value
or `/member/<decimal_index>` for a family member.
For repeatable tests pass `--coins-file` with one slice for every possible draw,
including unused retries, grouped by static call path and then traversal order.
The Rust API accepts an oracle callback. The CLI has no built-in oracle registry.

Set `SIGABA_GPU_DEVICES` to comma-separated device ordinals (default 0),
`SIGABA_GPU_CONTROL=host` to force host scheduling, and
`SIGABA_GPU_MEMORY_BYTES` or `SIGABA_GPU_HOST_BACKING` to byte limits.
Mapped spill defaults to zero. Plan identity includes the ordered device mapping.
The executor runs tiles in owner order using host mirrors. Direct parallel calls
share a graph with disjoint lane tables. Single-call CUDA loops can use a device
conditional. Composite bodies use host scheduling. Each replay waits for its stream
before releasing the pinned staging slot. Timings include host dispatch and copies.
I/O estimates use temporary files and up to 8 MiB per transfer sample.
The profiler attributes wall time to opcode nodes in the baseline probe.

Run `cargo test` and `cargo test --features gpu` on a CUDA host. Set
`SIGABA_TEST_LEAN=1` to compare fixture outputs with the standalone Lean interpreter.
Integration fixtures construct synthetic audit records for matching tests.
They do not certify the native fixtures.

## Workspace files

The root contains Cargo.toml, Cargo.lock, .gitignore and README.md.
Each package under crates has its own Cargo.toml.

- sigaba-exec-graph contains src/lib.rs, src/validate.rs, src/audit.rs and tests/audit.rs.
- sigaba-kernel-abi contains build.rs, src/lib.rs, src/gpu.rs and src/status.ptx.
- sigaba-runtime contains src/lib.rs, src/cpu_runner.rs, src/artifact_store.rs,
  src/execution_plan.rs, src/gpu_executor.rs, src/gpu_memory.rs, src/gpu_planner.rs,
  src/gpu_timing_cache.rs, src/profiler_html.rs, src/tile_schedule.rs and tests/structural.rs.
- sigaba-runtime-cli contains src/main.rs, tests/cli.rs, tests/plan_and_audit.rs and tests/Reference.lean.
- gpu contains include/GpuPlatform.h, include/SigabaKernel.h, src/Internal.h,
  src/Runtime.cu, src/Control.cu and src/HipGraphSchedule.cu.
