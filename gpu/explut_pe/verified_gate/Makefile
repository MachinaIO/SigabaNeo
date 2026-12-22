# The bootstrap installs the pinned Lachesis and FloatLib sources.
CUDA_HOME ?= /usr/local/cuda
CXX ?= c++
CXXFLAGS ?= -O2 -std=c++17 -Wall -Wextra -Werror -pedantic
export LEAN_NUM_THREADS ?= 4
.PHONY: all verify check check-gpu lean prepare ptx
all: verify

build:
	mkdir -p $@

prepare:
	python3 -B prepare.py

lean: prepare
	lake build

build/source.inc: gate.ptx | build
	python3 -c 'from pathlib import Path; src=Path("gate.ptx").read_bytes(); assert src and 0 not in src; Path("$@").write_text(",".join(map(str,src))+",\n")'

build/gate-host: driver.cpp build/source.inc
	$(CXX) $(CXXFLAGS) -Ibuild $< -o $@

build/gate-cuda: driver.cpp build/source.inc
	$(CXX) $(CXXFLAGS) -Ibuild -I$(CUDA_HOME)/include -DGATE_CUDA $< -lcuda -o $@

build/gate.cubin: gate.ptx | build
	$(CUDA_HOME)/bin/ptxas -v -arch=sm_89 $< -o $@

ptx: build/gate.cubin
	sha256sum --check source.sha256

check: lean build/gate-host
	python3 -B test_driver.py build/gate-host
	lake env lean --run DriverChecks.lean build/gate-host

check-gpu: lean ptx build/gate-cuda
	python3 -B test_driver.py build/gate-cuda
	lake env lean --run DriverChecks.lean build/gate-cuda

verify: check
	lake env lean --run Inspect.lean
	lake env lean Audit.lean
