# Build from the repository root with docker build -f docker/Dockerfile -t sigaba-local .
# Run python3 tests/container_smoke.py sigaba-local to check both verdicts offline.
# See docs/VERIFICATION.md for the container's paths and user namespace requirements.
FROM ubuntu:24.04@sha256:562111b88caa79c71391c0c4d3c2114a7d5c35915c20561fd893cb1e07929e6b AS system

RUN apt-get update \
 && apt-get install -y --no-install-recommends bubblewrap ca-certificates curl git python3 \
 && rm -rf /var/lib/apt/lists/*

ENV ELAN_HOME=/opt/elan PATH=/opt/elan/bin:$PATH HOME=/tmp

FROM system AS toolchain
WORKDIR /core
COPY lean-toolchain ./
RUN curl -fsSL https://raw.githubusercontent.com/leanprover/elan/v4.4.0/elan-init.sh -o /tmp/elan-init.sh \
 && sh /tmp/elan-init.sh -y --no-modify-path --default-toolchain "$(cat lean-toolchain)" \
 && rm /tmp/elan-init.sh \
 && lean --version

FROM toolchain AS dependencies
ENV LEAN_NUM_THREADS=2
COPY lakefile.toml lake-manifest.json ./
# Fetch only during image construction. The pinned source build fills cache misses.
RUN lake exe cache get \
 && (LAKE_CACHE_ARTIFACT_ENDPOINT=https://storage.googleapis.com/complexitylib-lake-cache/a0 \
     LAKE_CACHE_REVISION_ENDPOINT=https://storage.googleapis.com/complexitylib-lake-cache/r0 \
     lake cache get --package=cslib-frontier --repo=cslib-community/complexitylib || true) \
 && rm -rf /tmp/.cache

FROM dependencies AS verifier
COPY SigabaNeo.lean SigabaNeoDSL.lean SigabaNeoStd.lean ./
COPY SigabaNeo ./SigabaNeo
COPY SigabaNeoDSL ./SigabaNeoDSL
COPY SigabaNeoStd ./SigabaNeoStd
RUN --network=none lake --no-cache build SigabaNeo SigabaNeoDSL SigabaNeoStd Cslib CslibFrontier

COPY python/Resolve.lean python/sigaba_cli.py python/sigaba_project.py python/sigaba_runtime.py \
     python/sigaba_statement.py python/sigaba_verify.py python/sigaba_release.py ./python/
COPY --chmod=0755 bin/sigaba /core/bin/sigaba
ENV PATH=/core/bin:$PATH
USER 1000:1000
ENTRYPOINT ["/core/bin/sigaba"]
