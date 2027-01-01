import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillArraysCoin
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillCutoff

/-!
# Instructions 2572 to 2577 and 4046 to 4051 of decision_refill_kernel

Each of the two calls to the cutoff returns its six words in six consecutive registers.
The leader stores the cutoff of the upper endpoint in words 22 to 27 of its local frame
and the cutoff of the lower endpoint in words 28 to 33. With the coin of instructions
999 to 1013 in words 16 to 21, the frame then holds both operands of the comparison loop
at instruction 2578 and of the one at instruction 4052. The stores change no register, so
the endpoints, the outcome of the filter and the addresses of the arrays stay where the
later instructions read them.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Arrays
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Bounds (Stack.field Stack.image)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {σ : Shape} {radix width : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc}
variable {r bucket x y L U : ℕ} {m M N : Mem} {R : WriteSet} {s z : Thread}

theorem lowListing (σ : Shape) (radix width : ℕ) :
    Listing σ radix width (σ.pc 2572) 7 (σ.reg 2276) := by
  cases σ <;> exact fun i hi => by interval_cases i <;> rfl

theorem highListing (σ : Shape) (radix width : ℕ) :
    Listing σ radix width (σ.pc 4046) 8 (σ.reg 3637) := by
  cases σ <;> exact fun i hi => by interval_cases i <;> rfl

/-- Instructions 2572 to 2577 store registers 2276 to 2281 in words 22 to 27 of the
frame. -/
private theorem lowStoresBinary (hR : ∀ l, region lowWord l → ¬R l)
    (safe : s.fault = false) (line : s.pc = 2572) (array : s.regs 7 = some lowAddr)
    (vals : ∀ i < 6, s.regs (2276+i) = some (Fixed.word y i)) (hN : Holds lowWord y N) :
    ∃ z, Lane (Shape.binary.machine radix width key draw work k heap) headLane R M N s z
        (region lowWord) ∧
      Stored s z (2578) :=
  stores (v := Fixed.word y) Shape.binary radix width key draw work k heap
      (lowListing Shape.binary radix width) (by decide) hR safe line array
    vals fun i hi => by
      rw [Nat.mod_eq_of_lt (show Fixed.word y i < 2^32 from Nat.mod_lt _ (by decide))]
      exact hN i hi

private theorem lowStoresSplit (hR : ∀ l, region lowWord l → ¬R l)
    (safe : s.fault = false) (line : s.pc = 2641) (array : s.regs 7 = some lowAddr)
    (vals : ∀ i < 6, s.regs (2345+i) = some (Fixed.word y i)) (hN : Holds lowWord y N) :
    ∃ z, Lane (Shape.split.machine radix width key draw work k heap) headLane R M N s z
        (region lowWord) ∧
      Stored s z (2647) :=
  stores (v := Fixed.word y) Shape.split radix width key draw work k heap
      (lowListing Shape.split radix width) (by decide) hR safe line array
    vals fun i hi => by
      rw [Nat.mod_eq_of_lt (show Fixed.word y i < 2^32 from Nat.mod_lt _ (by decide))]
      exact hN i hi

theorem lowStores (hR : ∀ l, region lowWord l → ¬R l)
    (safe : s.fault = false) (line : s.pc = σ.pc 2572) (array : s.regs 7 = some lowAddr)
    (vals : ∀ i < 6, s.regs (σ.reg 2276+i) = some (Fixed.word y i)) (hN : Holds lowWord y N) :
    ∃ z, Lane (σ.machine radix width key draw work k heap) headLane R M N s z (region lowWord) ∧
      Stored s z (σ.pc 2578) := by
  cases σ
  · apply lowStoresBinary <;> assumption
  · apply lowStoresSplit <;> assumption

/-- Instructions 4046 to 4051 store registers 3637 to 3642 in words 28 to 33 of the
frame. -/
private theorem highStoresBinary (hR : ∀ l, region highWord l → ¬R l)
    (safe : s.fault = false) (line : s.pc = 4046) (array : s.regs 8 = some highAddr)
    (vals : ∀ i < 6, s.regs (3637+i) = some (Fixed.word y i)) (hN : Holds highWord y N) :
    ∃ z, Lane (Shape.binary.machine radix width key draw work k heap) headLane R M N s z
        (region highWord) ∧
      Stored s z (4052) :=
  stores (v := Fixed.word y) Shape.binary radix width key draw work k heap
      (highListing Shape.binary radix width) (by decide) hR safe line array
    vals fun i hi => by
      rw [Nat.mod_eq_of_lt (show Fixed.word y i < 2^32 from Nat.mod_lt _ (by decide))]
      exact hN i hi

private theorem highStoresSplit (hR : ∀ l, region highWord l → ¬R l)
    (safe : s.fault = false) (line : s.pc = 4115) (array : s.regs 8 = some highAddr)
    (vals : ∀ i < 6, s.regs (3706+i) = some (Fixed.word y i)) (hN : Holds highWord y N) :
    ∃ z, Lane (Shape.split.machine radix width key draw work k heap) headLane R M N s z
        (region highWord) ∧
      Stored s z (4121) :=
  stores (v := Fixed.word y) Shape.split radix width key draw work k heap
      (highListing Shape.split radix width) (by decide) hR safe line array
    vals fun i hi => by
      rw [Nat.mod_eq_of_lt (show Fixed.word y i < 2^32 from Nat.mod_lt _ (by decide))]
      exact hN i hi

theorem highStores (hR : ∀ l, region highWord l → ¬R l)
    (safe : s.fault = false) (line : s.pc = σ.pc 4046) (array : s.regs 8 = some highAddr)
    (vals : ∀ i < 6, s.regs (σ.reg 3637+i) = some (Fixed.word y i)) (hN : Holds highWord y N) :
    ∃ z, Lane (σ.machine radix width key draw work k heap) headLane R M N s z (region highWord) ∧
      Stored s z (σ.pc 4052) := by
  cases σ
  · apply highStoresBinary <;> assumption
  · apply highStoresSplit <;> assumption

/-- The first call to the cutoff returns to instruction 2572, and the six stores write
its result. Register 7 is the address of the array before the call. -/
private theorem lowReturnBinary (hR : ∀ l, region lowWord l → ¬R l)
    (out : (upperCall Shape.binary).Output s r bucket z)
    (array : s.regs 7 = some lowAddr) (hN : Holds lowWord (Fixed.cutoff r bucket) N) :
    ∃ a, Lane (Shape.binary.machine radix width key draw work k heap) headLane R M N z a
        (region lowWord) ∧
      Stored z a (2578) := by
  obtain ⟨safe,line,frame,words⟩ := out
  exact lowStores hR safe line ((frame 7 (by decide) (by decide)).trans array)
    (fun i hi => (congrArg z.regs (show 2276+i = (upperCall Shape.binary).outReg i from
      Nat.add_assoc 933 1343 i)).trans (words i hi)) hN

private theorem lowReturnSplit (hR : ∀ l, region lowWord l → ¬R l)
    (out : (upperCall Shape.split).Output s r bucket z)
    (array : s.regs 7 = some lowAddr) (hN : Holds lowWord (Fixed.cutoff r bucket) N) :
    ∃ a, Lane (Shape.split.machine radix width key draw work k heap) headLane R M N z a
        (region lowWord) ∧
      Stored z a (2647) := by
  obtain ⟨safe,line,frame,words⟩ := out
  exact lowStores hR safe line ((frame 7 (by decide) (by decide)).trans array)
    (fun i hi => (congrArg z.regs (show 2345+i = (upperCall Shape.split).outReg i from
      Nat.add_assoc 1002 1343 i)).trans (words i hi)) hN

theorem lowReturn (hR : ∀ l, region lowWord l → ¬R l)
    (out : (upperCall σ).Output s r bucket z)
    (array : s.regs 7 = some lowAddr) (hN : Holds lowWord (Fixed.cutoff r bucket) N) :
    ∃ a, Lane (σ.machine radix width key draw work k heap) headLane R M N z a (region lowWord) ∧
      Stored z a (σ.pc 2578) := by
  cases σ
  · apply lowReturnBinary <;> assumption
  · apply lowReturnSplit <;> assumption

/-- The second call to the cutoff returns to instruction 4046, and the six stores write
its result. Register 8 is the address of the array before the call. -/
private theorem highReturnBinary (hR : ∀ l, region highWord l → ¬R l)
    (out : (lowerCall Shape.binary).Output s r bucket z)
    (array : s.regs 8 = some highAddr) (hN : Holds highWord (Fixed.cutoff r bucket) N) :
    ∃ a, Lane (Shape.binary.machine radix width key draw work k heap) headLane R M N z a
        (region highWord) ∧
      Stored z a (4052) := by
  obtain ⟨safe,line,frame,words⟩ := out
  exact highStores hR safe line ((frame 8 (by decide) (by decide)).trans array)
    (fun i hi => (congrArg z.regs (show 3637+i = (lowerCall Shape.binary).outReg i from
      Nat.add_assoc 2294 1343 i)).trans (words i hi)) hN

private theorem highReturnSplit (hR : ∀ l, region highWord l → ¬R l)
    (out : (lowerCall Shape.split).Output s r bucket z)
    (array : s.regs 8 = some highAddr) (hN : Holds highWord (Fixed.cutoff r bucket) N) :
    ∃ a, Lane (Shape.split.machine radix width key draw work k heap) headLane R M N z a
        (region highWord) ∧
      Stored z a (4121) := by
  obtain ⟨safe,line,frame,words⟩ := out
  exact highStores hR safe line ((frame 8 (by decide) (by decide)).trans array)
    (fun i hi => (congrArg z.regs (show 3706+i = (lowerCall Shape.split).outReg i from
      Nat.add_assoc 2363 1343 i)).trans (words i hi)) hN

theorem highReturn (hR : ∀ l, region highWord l → ¬R l)
    (out : (lowerCall σ).Output s r bucket z)
    (array : s.regs 8 = some highAddr) (hN : Holds highWord (Fixed.cutoff r bucket) N) :
    ∃ a, Lane (σ.machine radix width key draw work k heap) headLane R M N z a (region highWord) ∧
      Stored z a (σ.pc 4052) := by
  cases σ
  · apply highReturnBinary <;> assumption
  · apply highReturnSplit <;> assumption

/-- Both calls keep every register below 933 except the carry register 57, and the
second keeps every such register below 2294. -/
private theorem lowKeptBinary (out : (upperCall Shape.binary).Output s r bucket z) {a : Thread}
    (h : Stored z a (2578)) {j : ℕ} (hj : j < 933) (ne : j ≠ 57) : a.regs j = s.regs j := by
  rw [h.regs]
  exact out.2.2.1 j hj fun e => ne (Option.some.inj e).symm

private theorem lowKeptSplit (out : (upperCall Shape.split).Output s r bucket z) {a : Thread}
    (h : Stored z a (2647)) {j : ℕ} (hj : j < 1002) (ne : j ≠ 58) : a.regs j = s.regs j := by
  rw [h.regs]
  exact out.2.2.1 j hj fun e => ne (Option.some.inj e).symm

theorem lowKept (out : (upperCall σ).Output s r bucket z) {a : Thread}
    (h : Stored z a (σ.pc 2578)) {j : ℕ} (hj : j < σ.reg 933) (ne : j ≠ σ.reg 57) :
    a.regs j = s.regs j := by
  cases σ
  · apply lowKeptBinary <;> assumption
  · apply lowKeptSplit <;> assumption

private theorem highKeptBinary (out : (lowerCall Shape.binary).Output s r bucket z) {a : Thread}
    (h : Stored z a (4052)) {j : ℕ} (hj : j < 2294) (ne : j ≠ 57) : a.regs j = s.regs j := by
  rw [h.regs]
  exact out.2.2.1 j hj fun e => ne (Option.some.inj e).symm

private theorem highKeptSplit (out : (lowerCall Shape.split).Output s r bucket z) {a : Thread}
    (h : Stored z a (4121)) {j : ℕ} (hj : j < 2363) (ne : j ≠ 58) : a.regs j = s.regs j := by
  rw [h.regs]
  exact out.2.2.1 j hj fun e => ne (Option.some.inj e).symm

theorem highKept (out : (lowerCall σ).Output s r bucket z) {a : Thread}
    (h : Stored z a (σ.pc 4052)) {j : ℕ} (hj : j < σ.reg 2294) (ne : j ≠ σ.reg 57) :
    a.regs j = s.regs j := by
  cases σ
  · apply highKeptBinary <;> assumption
  · apply highKeptSplit <;> assumption

/-- The memory `m` with the two endpoint arrays and the three comparison arrays of the
frame: the lower endpoint `L`, the value `y`, the coin `x` and the cutoffs `lo` of the
upper endpoint and `hi` of the lower endpoint. -/
def image (L y x lo hi : ℕ) (m : Mem) : Mem :=
  Stack.image L y (six coinWord x (six lowWord lo (six highWord hi m)))

variable {lo hi : ℕ}

theorem image_last (L y x lo hi : ℕ) (m : Mem) :
    Word 7 (Fixed.word L 7) (image L y x lo hi m) := last_image L y _

theorem image_coin (L y x lo hi : ℕ) (m : Mem) : Holds coinWord x (image L y x lo hi m) :=
  (holds coinWord x _).image (by decide) L y

theorem image_low (L y x lo hi : ℕ) (m : Mem) : Holds lowWord lo (image L y x lo hi m) :=
  ((holds lowWord lo _).six (by decide) x).image (by decide) L y

theorem image_high (L y x lo hi : ℕ) (m : Mem) : Holds highWord hi (image L y x lo hi m) :=
  (((holds highWord hi m).six (by decide) lo).six (by decide) x).image (by decide) L y

/-- Outside the five arrays the image is the memory it extends. -/
theorem image_outside (L y x lo hi : ℕ) (m : Mem) (l : Loc)
    (e : ¬(Bounds.Stack.both l ∨ region coinWord l ∨ region lowWord l ∨ region highWord l)) :
    image L y x lo hi m l = m l := by
  rw [image,Bounds.Stack.outside _ _ _ _ (fun h => e (.inl h)),
    outside _ _ _ _ (fun h => e (.inr (.inl h))),
    outside _ _ _ _ (fun h => e (.inr (.inr (.inl h)))),
    outside _ _ _ _ (fun h => e (.inr (.inr (.inr h))))]

/-- On arrival at instruction 2578 the frame holds the operands of the first exact
comparison: the coin and the cutoff of the upper endpoint. -/
theorem lowReady (σ : Shape) (radix width : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc)
    {a : Thread}
    (h : Stored z a (σ.pc 2578)) (coin : z.regs 6 = some coinAddr) (array : z.regs 7 = some lowAddr)
    (hx : Holds coinWord x M) (hy : Holds lowWord y M)
    (hR : ∀ l, region coinWord l ∨ region lowWord l → R l) :
    Lex.Arrays (lowSite σ) ((σ.machine radix width key draw work k heap).env headLane) R M x y
        coinAddr lowAddr ∧
      a.fault = false ∧ a.pc = (lowSite σ).pc ∧ a.regs (lowSite σ).left = some coinAddr ∧
      a.regs (lowSite σ).right = some lowAddr :=
  ⟨low σ radix width key draw work k heap hx hy hR,h.safe,h.line,(congrFun h.regs 6).trans coin,
    (congrFun h.regs 7).trans array⟩

/-- On arrival at instruction 4052 the frame holds the operands of the second exact
comparison: the coin and the cutoff of the lower endpoint. -/
theorem highReady (σ : Shape) (radix width : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc)
    {a : Thread}
    (h : Stored z a (σ.pc 4052)) (coin : z.regs 6 = some coinAddr)
        (array : z.regs 8 = some highAddr)
    (hx : Holds coinWord x M) (hy : Holds highWord y M)
    (hR : ∀ l, region coinWord l ∨ region highWord l → R l) :
    Lex.Arrays (highSite σ) ((σ.machine radix width key draw work k heap).env headLane) R M x y
        coinAddr highAddr ∧
      a.fault = false ∧ a.pc = (highSite σ).pc ∧ a.regs (highSite σ).left = some coinAddr ∧
      a.regs (highSite σ).right = some highAddr :=
  ⟨high σ radix width key draw work k heap hx hy hR,h.safe,h.line,(congrFun h.regs 6).trans coin,
    (congrFun h.regs 8).trans array⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Arrays
