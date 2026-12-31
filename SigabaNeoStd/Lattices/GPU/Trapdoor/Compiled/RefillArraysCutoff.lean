import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillArraysCoin
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffCalls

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

variable {key draw work : Buffer} {k : ℕ} {heap : List Alloc}
variable {r bucket x y L U : ℕ} {m M N : Mem} {R : WriteSet} {s z : Thread}

theorem lowListing : Listing 2572 7 2276 := fun i hi => by interval_cases i <;> rfl

theorem highListing : Listing 4046 8 3637 := fun i hi => by interval_cases i <;> rfl

/-- Instructions 2572 to 2577 store registers 2276 to 2281 in words 22 to 27 of the
frame. -/
theorem lowStores (hR : ∀ l, region lowWord l → ¬R l)
    (safe : s.fault = false) (line : s.pc = 2572) (array : s.regs 7 = some lowAddr)
    (vals : ∀ i < 6, s.regs (2276+i) = some (Fixed.word y i)) (hN : Holds lowWord y N) :
    ∃ z, Lane (machine key draw work k heap) headLane R M N s z (region lowWord) ∧
      Stored s z 2578 :=
  stores (v := Fixed.word y) key draw work k heap lowListing (by decide) hR safe line array
    vals fun i hi => by
      rw [Nat.mod_eq_of_lt (show Fixed.word y i < 2^32 from Nat.mod_lt _ (by decide))]
      exact hN i hi

/-- Instructions 4046 to 4051 store registers 3637 to 3642 in words 28 to 33 of the
frame. -/
theorem highStores (hR : ∀ l, region highWord l → ¬R l)
    (safe : s.fault = false) (line : s.pc = 4046) (array : s.regs 8 = some highAddr)
    (vals : ∀ i < 6, s.regs (3637+i) = some (Fixed.word y i)) (hN : Holds highWord y N) :
    ∃ z, Lane (machine key draw work k heap) headLane R M N s z (region highWord) ∧
      Stored s z 4052 :=
  stores (v := Fixed.word y) key draw work k heap highListing (by decide) hR safe line array
    vals fun i hi => by
      rw [Nat.mod_eq_of_lt (show Fixed.word y i < 2^32 from Nat.mod_lt _ (by decide))]
      exact hN i hi

/-- The first call to the cutoff returns to instruction 2572, and the six stores write
its result. Register 7 is the address of the array before the call. -/
theorem lowReturn (hR : ∀ l, region lowWord l → ¬R l)
    (out : Cutoff.decisionRefill0Call.Output s r bucket z)
    (array : s.regs 7 = some lowAddr) (hN : Holds lowWord (Fixed.cutoff r bucket) N) :
    ∃ a, Lane (machine key draw work k heap) headLane R M N z a (region lowWord) ∧
      Stored z a 2578 := by
  obtain ⟨safe,line,frame,words⟩ := out
  exact lowStores hR safe line ((frame 7 (by decide) (by decide)).trans array)
    (fun i hi => by
      rw [show 2276+i = Cutoff.decisionRefill0Call.outReg i from Nat.add_assoc 933 1343 i]
      exact words i hi) hN

/-- The second call to the cutoff returns to instruction 4046, and the six stores write
its result. Register 8 is the address of the array before the call. -/
theorem highReturn (hR : ∀ l, region highWord l → ¬R l)
    (out : Cutoff.decisionRefill1Call.Output s r bucket z)
    (array : s.regs 8 = some highAddr) (hN : Holds highWord (Fixed.cutoff r bucket) N) :
    ∃ a, Lane (machine key draw work k heap) headLane R M N z a (region highWord) ∧
      Stored z a 4052 := by
  obtain ⟨safe,line,frame,words⟩ := out
  exact highStores hR safe line ((frame 8 (by decide) (by decide)).trans array)
    (fun i hi => by
      rw [show 3637+i = Cutoff.decisionRefill1Call.outReg i from Nat.add_assoc 2294 1343 i]
      exact words i hi) hN

/-- Both calls keep every register below 933 except the carry register 57, and the
second keeps every such register below 2294. -/
theorem lowKept (out : Cutoff.decisionRefill0Call.Output s r bucket z) {a : Thread}
    (h : Stored z a 2578) {j : ℕ} (hj : j < 933) (ne : j ≠ 57) : a.regs j = s.regs j := by
  rw [h.regs]
  exact out.2.2.1 j hj fun e => ne (Option.some.inj e).symm

theorem highKept (out : Cutoff.decisionRefill1Call.Output s r bucket z) {a : Thread}
    (h : Stored z a 4052) {j : ℕ} (hj : j < 2294) (ne : j ≠ 57) : a.regs j = s.regs j := by
  rw [h.regs]
  exact out.2.2.1 j hj fun e => ne (Option.some.inj e).symm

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
theorem lowReady (key draw work : Buffer) (k : ℕ) (heap : List Alloc) {a : Thread}
    (h : Stored z a 2578) (coin : z.regs 6 = some coinAddr) (array : z.regs 7 = some lowAddr)
    (hx : Holds coinWord x M) (hy : Holds lowWord y M)
    (hR : ∀ l, region coinWord l ∨ region lowWord l → R l) :
    Lex.Arrays Lex.refillLow ((machine key draw work k heap).env headLane) R M x y
        coinAddr lowAddr ∧
      a.fault = false ∧ a.pc = Lex.refillLow.pc ∧ a.regs Lex.refillLow.left = some coinAddr ∧
      a.regs Lex.refillLow.right = some lowAddr :=
  ⟨low key draw work k heap hx hy hR,h.safe,h.line,(congrFun h.regs 6).trans coin,
    (congrFun h.regs 7).trans array⟩

/-- On arrival at instruction 4052 the frame holds the operands of the second exact
comparison: the coin and the cutoff of the lower endpoint. -/
theorem highReady (key draw work : Buffer) (k : ℕ) (heap : List Alloc) {a : Thread}
    (h : Stored z a 4052) (coin : z.regs 6 = some coinAddr) (array : z.regs 8 = some highAddr)
    (hx : Holds coinWord x M) (hy : Holds highWord y M)
    (hR : ∀ l, region coinWord l ∨ region highWord l → R l) :
    Lex.Arrays Lex.refillHigh ((machine key draw work k heap).env headLane) R M x y
        coinAddr highAddr ∧
      a.fault = false ∧ a.pc = Lex.refillHigh.pc ∧ a.regs Lex.refillHigh.left = some coinAddr ∧
      a.regs Lex.refillHigh.right = some highAddr :=
  ⟨high key draw work k heap hx hy hR,h.safe,h.line,(congrFun h.regs 6).trans coin,
    (congrFun h.regs 8).trans array⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Arrays
