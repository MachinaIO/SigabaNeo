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

PREIMAGE := preimage_check.cu preimage.cuh ldl.cuh cdt.cuh fixed_point.cuh build/preimage_tables.h
.PHONY: preimage-test preimage-cuda preimage-ptx preimage-gpu-test
preimage-test: build/preimage-check
	./$<
preimage-cuda: build/preimage-$(ARCH)
preimage-gpu-test: build/preimage-$(ARCH)
	./$<
preimage-ptx: build/preimage-$(ARCH).ptx
	python3 audit_preimage.py $<
build/preimage_tables.h: preimage_tables.py ../../AdvancedEncryption/PE/ExpLUT/Practical/Params.lean
	mkdir -p build
	python3 $< > $@.tmp && mv $@.tmp $@
build/preimage-check: $(PREIMAGE)
	$(CXX) -x c++ -std=c++17 -O2 -Wall -Wextra -Werror -Ibuild $< -o $@
build/preimage-$(ARCH): $(PREIMAGE)
	$(NVCC) -std=c++17 -O2 -arch=$(ARCH) -Ibuild $< -o $@
build/preimage-$(ARCH).ptx: $(PREIMAGE)
	$(NVCC) -std=c++17 -O2 -arch=$(ARCH) -Ibuild -ptx $< -o $@
