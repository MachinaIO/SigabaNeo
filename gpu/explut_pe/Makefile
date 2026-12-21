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

PE := explut_pe_check.cu explut_pe_core.cuh pe_ring.cuh pe_shoup.cuh ring_shoup.cuh slots.cuh $(filter-out preimage_check.cu,$(PREIMAGE))
.PHONY: pe-test pe-cuda pe-gpu-test pe-ptx
pe-test: build/pe-check
	./$<
pe-cuda: build/pe-$(ARCH)
pe-gpu-test: build/pe-$(ARCH)
	./$<
.PHONY: pe-compare pe-stress
pe-compare: build/pe-check build/pe-$(ARCH)
	python3 compare_pe.py $^
pe-stress: build/pe-check build/pe-$(ARCH)
	python3 compare_pe.py $^ --stress
pe-ptx: build/pe-$(ARCH).ptx
	python3 audit_pe.py $<
build/pe-check: $(PE)
	$(CXX) -x c++ -std=c++17 -O2 -Wall -Wextra -Werror -Ibuild $< -o $@
build/pe-$(ARCH): $(PE)
	$(NVCC) -std=c++17 -O2 -arch=$(ARCH) -Ibuild $< -o $@
build/pe-$(ARCH).ptx: $(PE)
	$(NVCC) -std=c++17 -O2 -arch=$(ARCH) -Ibuild -ptx $< -o $@

PE_RING := pe_ring_check.cu pe_ring.cuh pe_shoup.cuh ring_shoup.cuh fixed_point.cuh slots.cuh build/vectors.h
.PHONY: pe-ring-test pe-ring-gpu-test
build/pe-ring.bin: pe_ring_vectors.py ../../AdvancedEncryption/PE/ExpLUT/Practical/Params.lean
	mkdir -p build
	python3 $< > $@.tmp && mv $@.tmp $@
build/pe-ring-check: $(PE_RING)
	$(CXX) -x c++ -std=c++17 -O2 -Wall -Wextra -Werror -Ibuild $< -o $@
build/pe-ring-$(ARCH): $(PE_RING)
	$(NVCC) -std=c++17 -O2 -arch=$(ARCH) -Ibuild $< -o $@
pe-ring-test: build/pe-ring-check build/pe-ring.bin
	./$< <build/pe-ring.bin
pe-ring-gpu-test: build/pe-ring-$(ARCH) build/pe-ring.bin
	./$< <build/pe-ring.bin
