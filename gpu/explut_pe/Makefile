NVCC ?= nvcc
ARCH ?= sm_80
.PHONY: test cuda gpu-test
test: build/check
	./build/check
cuda: build/check-cuda
gpu-test: cuda
	./build/check-cuda
build/vectors.h: vectors.py ../../AdvancedEncryption/PE/ExpLUT/Practical/Params.lean
	mkdir -p build
	python3 vectors.py > $@.tmp && mv $@.tmp $@
build/check: check.cu ring.cuh slots.cuh build/vectors.h
	$(CXX) -x c++ -std=c++17 -O2 -Wall -Wextra -Werror -Ibuild $< -o $@
build/check-cuda: check.cu ring.cuh slots.cuh build/vectors.h
	$(NVCC) -std=c++17 -O2 -arch=$(ARCH) -Ibuild $< -o $@
