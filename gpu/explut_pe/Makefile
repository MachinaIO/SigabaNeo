NVCC ?= nvcc
ARCH ?= sm_80
.PHONY: test cuda gpu-test
test: build/check
	./build/check
cuda: build/check-cuda
gpu-test: cuda
	./build/check-cuda

.PHONY: verified-gate verified-gate-gpu
verified-gate:
	$(MAKE) -C verified_gate verify
verified-gate-gpu:
	$(MAKE) -C verified_gate check-gpu

.PHONY: pe-ir pe-ir-dense pe-ir-compiler pe-ir-words pe-ir-words-gpu
pe-ir: pe-ir-dense pe-ir-compiler pe-ir-words

IR_WORDS := ir/WordVectors.cu preimage.cuh ldl.cuh cdt.cuh fixed_point.cuh
build/ir-word-host: $(IR_WORDS)
	mkdir -p build
	$(CXX) -x c++ -std=c++17 -O2 -Wall -Wextra -Werror $< -o $@
build/ir-word-$(ARCH): $(IR_WORDS)
	mkdir -p build
	$(NVCC) -std=c++17 -O2 -arch=$(ARCH) $< -o $@

.PHONY: pe-ir-35 pe-ir-36
pe-ir-35:
	cd lachesis_verify && lake build SharedIR ExpLUT.IRSchedule
pe-ir-36:
	cd ../../AdvancedEncryption && lake build PE.ExpLUT.Practical.IR.Accelerator PE.ExpLUT.Practical.IR.WordReliability
pe-ir-dense: pe-ir-35
	cd lachesis_verify && lake env lean --run ../ir/Graph.lean test ../ir/protocol.peir
	cd lachesis_verify && lake env lean --run ../ir/Micro.lean
	cd lachesis_verify && lake env lean --run ../ir/Dense.lean ../ir/protocol.peir
pe-ir-compiler: pe-ir-36
	cd ../../AdvancedEncryption && lake env lean --run ../gpu/explut_pe/ir/Graph.lean test ../gpu/explut_pe/ir/protocol.peir
	cd ../../AdvancedEncryption && lake env lean --run ../gpu/explut_pe/ir/Micro.lean
	cd ../../AdvancedEncryption && lake env lean --run ../gpu/explut_pe/ir/Compile.lean ../gpu/explut_pe/ir/protocol.peir

pe-ir-words: build/ir-word-host pe-ir-35 pe-ir-36
	./build/ir-word-host >build/ir-word-host.txt
	cd lachesis_verify && lake env lean --run ../ir/WordVectors.lean >../build/ir-word-35.txt
	cd ../../AdvancedEncryption && lake env lean --run ../gpu/explut_pe/ir/WordVectors.lean >../gpu/explut_pe/build/ir-word-36.txt
	cmp build/ir-word-host.txt build/ir-word-35.txt
	cmp build/ir-word-host.txt build/ir-word-36.txt
	@echo 'Validated 720 scalar outputs, 21 slots and 4 online draws against both Lean evaluators'
pe-ir-words-gpu: pe-ir-words build/ir-word-$(ARCH)
	./build/ir-word-$(ARCH) >build/ir-word-$(ARCH).txt
	cmp build/ir-word-host.txt build/ir-word-$(ARCH).txt
	@echo 'Validated PEIR word vectors on $(ARCH)'

.PHONY: pe-admission-test
pe-admission-test:
	cd ../../AdvancedEncryption && lake build PE.ExpLUT.Practical.Source.ExactCap.Profiles
	cd ../../AdvancedEncryption && lake env lean --run ../gpu/explut_pe/AdmissionCheck.lean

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

CALENDAR := calendar_check.cu explut_pe_stream.cuh calendar_ring.cuh calendar_sampler.cuh calendar_tape.cuh calendar_tape_check.cuh calendar_vectors.inc $(filter-out explut_pe_check.cu,$(PE))
.PHONY: pe-calendar-vectors
pe-calendar-vectors:
	lake --dir ../../AdvancedEncryption build PE.ExpLUT.Practical.Reliability.CalendarFixtureVectors
	cd ../../AdvancedEncryption && bash -o pipefail -c 'lake env lean --run ../gpu/explut_pe/RegressionCheck.lean | cmp - ../gpu/explut_pe/calendar_vectors.inc'

.PHONY: pe-calendar-tape-test pe-calendar-tape-compare
pe-calendar-tape-test: build/calendar-host
	OMP_NUM_THREADS=$${OMP_NUM_THREADS:-8} ./$< --calendar-tape-check
pe-calendar-tape-compare: build/calendar-host build/calendar-$(ARCH)
	OMP_NUM_THREADS=$${OMP_NUM_THREADS:-8} python3 -c 'from compare_pe import compare; import sys; sys.exit(not compare(*sys.argv[1:]))' $^ --calendar-tape-check
.PHONY: pe-calendar-five-test pe-calendar-five-compare
pe-calendar-five-test: build/calendar-host
	OMP_NUM_THREADS=$${OMP_NUM_THREADS:-8} ./$< --calendar-five-check
pe-calendar-five-compare: build/calendar-host build/calendar-$(ARCH)
	OMP_NUM_THREADS=$${OMP_NUM_THREADS:-8} python3 -c 'from compare_pe import compare; import sys; sys.exit(not compare(*sys.argv[1:]))' $^ --calendar-five-check
.PHONY: pe-calendar-regression-test pe-calendar-regression-compare pe-calendar-five-run
pe-calendar-regression-test: build/calendar-host
	CALENDAR_SPLIT=1 OMP_NUM_THREADS=$${OMP_NUM_THREADS:-8} ./$< --calendar-regression-check
pe-calendar-regression-compare: build/calendar-host build/calendar-$(ARCH)
	CALENDAR_SPLIT=1 OMP_NUM_THREADS=$${OMP_NUM_THREADS:-8} python3 -c 'from compare_pe import compare; import sys; sys.exit(not compare(*sys.argv[1:]))' $^ --calendar-regression-check
pe-calendar-five-run: build/calendar-$(ARCH)
	CALENDAR_SPLIT=1 CALENDAR_TIMING=1 ./$< --calendar-five-run
.PHONY: pe-calendar-columns-test pe-calendar-columns-compare pe-calendar-columns-run
pe-calendar-columns-test: build/calendar-host
	OMP_NUM_THREADS=$${OMP_NUM_THREADS:-8} ./$< --calendar-columns-check
pe-calendar-columns-compare: build/calendar-host build/calendar-$(ARCH)
	OMP_NUM_THREADS=$${OMP_NUM_THREADS:-8} python3 -c 'from compare_pe import compare; import sys; sys.exit(not compare(*sys.argv[1:]))' $^ --calendar-columns-check
pe-calendar-columns-run: build/calendar-$(ARCH)
	CALENDAR_SPLIT=1 CALENDAR_TIMING=1 ./$< --calendar-columns-run 64
.PHONY: pe-calendar-test pe-calendar-cuda pe-calendar-ptx pe-calendar-compare pe-calendar-run pe-calendar-compare-run
build/calendar-host: $(CALENDAR)
	$(CXX) -x c++ -std=c++17 -O3 -fopenmp -Wall -Wextra -Werror -Ibuild $< -o $@
build/calendar-$(ARCH): $(CALENDAR)
	$(NVCC) -std=c++17 -O3 -arch=$(ARCH) -Ibuild $< -o $@
build/calendar-$(ARCH).ptx: $(CALENDAR)
	$(NVCC) -std=c++17 -O3 -arch=$(ARCH) -Ibuild -ptx $< -o $@
pe-calendar-test: build/calendar-host
	OMP_NUM_THREADS=$${OMP_NUM_THREADS:-8} ./$< --calendar-check
pe-calendar-cuda: build/calendar-$(ARCH)
pe-calendar-ptx: build/calendar-$(ARCH).ptx
	python3 audit_pe.py $<
pe-calendar-run: build/calendar-$(ARCH)
	./$< --calendar-run
pe-calendar-compare pe-calendar-compare-run: build/calendar-host build/calendar-$(ARCH)
	OMP_NUM_THREADS=$${OMP_NUM_THREADS:-8} python3 -c 'from compare_pe import compare; import sys; sys.exit(not compare(*sys.argv[1:]))' $^ $(if $(filter pe-calendar-compare,$@),--calendar-check,--calendar-run)
