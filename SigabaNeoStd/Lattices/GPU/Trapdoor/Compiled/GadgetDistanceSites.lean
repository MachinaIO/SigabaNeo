import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDistanceWords

/-!
# The two distance sites of gadget_kernel

`GadgetStream::sample` forms the scaled distance `|(z - f) * D - rem|` once at the lift
centre and once at the digit centres. Instructions 259 to 287 of the compiled kernel are the
lift site: the denominator is the immediate 2013265921 and the high word of the product is
one signed multiplication. Instructions 2713 to 2744 are the digit site: the denominator is
register 2256 and the high word is the unsigned high word corrected by the sign mask. Both
sites end with the shared suffix of `GadgetDistanceWords`.

This file fixes the two instruction lists, reads them from the compiled kernel, names the
registers each one writes and evaluates each list on natural-number registers.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Distance
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open LiftFix (Words word exec targets Holds Yields Covers lo hi widen narrow sub_words)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## Reading registers and instructions -/

/-- A register that a register list holds is one of its pairs. -/
theorem word_mem : ∀ {ρ : Words} {r v : ℕ}, word ρ r = some v → (r,v) ∈ ρ
  | [], _, _, h => by cases h
  | (a,x)::ρ, r, v, h => by
    unfold word at h
    cases e : Nat.beq a r <;> rw [e] at h
    · exact List.mem_cons_of_mem _ (word_mem h)
    · obtain rfl := Nat.eq_of_beq_eq_true e
      cases h
      exact List.mem_cons_self

/-- A thread that holds every pair of a register list holds the list. -/
theorem holds {s : Thread} {pc : ℕ} {ρ : Words} (safe : s.fault = false) (line : s.pc = pc)
    (h : ∀ e ∈ ρ, s.regs e.1 = some e.2) : Holds s pc ρ :=
  ⟨safe,line,fun r v k => h (r,v) (word_mem k)⟩

/-- Read a window of an instruction list one instruction at a time. -/
theorem window {C seg : List PInstr} {a n : ℕ} (K : (C.drop a).take n = seg) :
    ∀ j (hj : j < seg.length), C[a+j]? = some seg[j] := by
  intro j hj
  subst K
  have hn : j < n := by
    rw [List.length_take] at hj
    omega
  rw [← List.getElem?_eq_getElem hj,List.getElem?_take,ite_eq_left hn,List.getElem?_drop]

/-! ## The words of the suffix -/

/-- The low word that the suffix computes from the product words `p` and `q` and the
remainder word `y`. -/
def magnitudeLow (p q y : ℕ) : ℕ :=
  (AluOp.xor 64).apply [narrow.apply [(AluOp.add 128).apply
      [widen.apply [narrow.apply [(AluOp.sub 128).apply [widen.apply [p],widen.apply [y]]]],
        widen.apply [(AluOp.shr 64 true).apply [narrow.apply [(AluOp.sub 128).apply
          [widen.apply [q],(AluOp.add 128).apply [widen.apply [0],(AluOp.sub 128).apply
            [1,(AluOp.setp .ge 128 false).apply [widen.apply [p],widen.apply [y]]]]]],63]]]],
    (AluOp.shr 64 true).apply [narrow.apply [(AluOp.sub 128).apply
      [widen.apply [q],(AluOp.add 128).apply [widen.apply [0],(AluOp.sub 128).apply
        [1,(AluOp.setp .ge 128 false).apply [widen.apply [p],widen.apply [y]]]]]],63]]

/-- The high word that the suffix computes from the product words `p` and `q` and the
remainder word `y`. -/
def magnitudeHigh (p q y : ℕ) : ℕ :=
  (AluOp.xor 64).apply [narrow.apply [(AluOp.add 128).apply
      [widen.apply [narrow.apply [(AluOp.sub 128).apply
          [widen.apply [q],(AluOp.add 128).apply [widen.apply [0],(AluOp.sub 128).apply
            [1,(AluOp.setp .ge 128 false).apply [widen.apply [p],widen.apply [y]]]]]]],
        (AluOp.add 128).apply [widen.apply [(AluOp.shr 64 true).apply [narrow.apply
            [(AluOp.sub 128).apply [widen.apply [q],(AluOp.add 128).apply [widen.apply [0],
              (AluOp.sub 128).apply [1,(AluOp.setp .ge 128 false).apply
                [widen.apply [p],widen.apply [y]]]]]],63]],
          (AluOp.setp .ge 128 false).apply [(AluOp.add 128).apply
            [widen.apply [narrow.apply [(AluOp.sub 128).apply
              [widen.apply [p],widen.apply [y]]]],
             widen.apply [(AluOp.shr 64 true).apply [narrow.apply [(AluOp.sub 128).apply
               [widen.apply [q],(AluOp.add 128).apply [widen.apply [0],(AluOp.sub 128).apply
                 [1,(AluOp.setp .ge 128 false).apply [widen.apply [p],widen.apply [y]]]]]],
               63]]],18446744073709551616]]]],
    (AluOp.shr 64 true).apply [narrow.apply [(AluOp.sub 128).apply
      [widen.apply [q],(AluOp.add 128).apply [widen.apply [0],(AluOp.sub 128).apply
        [1,(AluOp.setp .ge 128 false).apply [widen.apply [p],widen.apply [y]]]]]],63]]

/-- The suffix on the two words of a product `X` and a one-word remainder: the two words of
`|X - y|`. -/
theorem magnitude {p q y : ℕ} {X : ℤ} (hp : p = lo X) (hq : q = hi X) (hy : y < 2^64)
    (hB : -2^127 < X - y ∧ X - y < 2^127) :
    magnitudeLow p q y = (X - y).natAbs % 2^64 ∧
    magnitudeHigh p q y = (X - y).natAbs / 2^64 := by
  have s := sub_words hp hq hy
  unfold magnitudeLow magnitudeHigh
  rw [s.1,s.2]
  exact magnitude_words hB

/-- The difference of the product and the remainder fits in two words with room to spare. -/
theorem room {x : ℤ} {D rem : ℕ} (hx : -2^63 ≤ x ∧ x < 2^63) (hD : D < 2^63) (hr : rem < D) :
    -2^127 < x * D - rem ∧ x * D - rem < 2^127 := by
  have up : x * D ≤ 2^63 * (D:ℤ) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have down : -2^63 * (D:ℤ) ≤ x * D := Int.mul_le_mul_of_nonneg_right hx.1 (by omega)
  omega

/-- The low word of a distance is a word. -/
theorem distance_low_lt (x : ℤ) (D rem : ℕ) : distance x D rem % 2^64 < 2^64 :=
  Nat.mod_lt _ (by decide)

/-- The high word of the distance of a 64-bit difference has a clear top bit. -/
theorem distance_high_lt {x : ℤ} {D rem : ℕ} (hx : -2^63 ≤ x ∧ x < 2^63) (hD : D < 2^63)
    (hr : rem < D) : distance x D rem / 2^64 < 2^63 := by
  have := distance_lt hx hD hr
  omega

/-! ## The lift site -/

/-- Instructions 259 to 287 of gadget_kernel. The candidate is in register 210, the centre
floor in register 148 and the remainder in registers 150 and 154. -/
def liftSegment : List PInstr :=
  [(none,.alu (.sub 64) 222 [.reg 210,.reg 148]),
   (none,.alu (.mulLo 64) 223 [.reg 222,.imm 2013265921]),
   (none,.alu (.mulHi 64 true) 224 [.reg 222,.imm 2013265921])] ++
  suffix 223 224 150 154 225

/-- The instruction list carries the lift site at instructions 259 to 287. -/
def LiftCode (C : List PInstr) : Prop := (C.drop 259).take 29 = liftSegment

/-- The compiled gadget_kernel carries its own lift site. -/
theorem lift_code : LiftCode gadget_kernel.body := rfl

/-- The lift site writes register 40 and registers 222 to 243. -/
def liftWritten (r : ℕ) : Bool := r == 40 || (decide (222 ≤ r) && decide (r ≤ 243))

theorem lift_length : liftSegment.length = 29 := rfl

theorem lift_targets : (targets liftSegment).all liftWritten = true := rfl

/-- The lift site leaves the two words of the distance in registers 242 and 243. -/
theorem lift_yields {z f : ℤ} {rem : ℕ} (hx : -2^63 ≤ z - f ∧ z - f < 2^63)
    (hr : rem < 2013265921) :
    Yields liftSegment [(210,lo z),(148,lo f),(150,rem),(154,0)]
      [(242,distance (z - f) 2013265921 rem % 2^64),
       (243,distance (z - f) 2013265921 rem / 2^64)] := by
  have hD : 2013265921 < 2^63 := by decide
  have m := magnitude (X := (z - f) * (2013265921:ℕ)) (y := rem)
    (p := (AluOp.mulLo 64).apply [(AluOp.sub 64).apply [lo z,lo f],2013265921])
    (q := (AluOp.mulHi 64 true).apply [(AluOp.sub 64).apply [lo z,lo f],2013265921])
    (by rw [difference,product_low hx]) (by rw [difference,product_high hx hD]) (by omega)
    (room hx hD hr)
  exact ⟨_,rfl,congrArg some m.1,congrArg some m.2,trivial⟩

/-! ## The digit site -/

/-- Instructions 2713 to 2744 of gadget_kernel. The candidate is in register 2402, the
centre floor in register 2371, the denominator in register 2256 and the remainder in
registers 2373 and 2377. -/
def digitSegment : List PInstr :=
  [(none,.alu (.sub 64) 2427 [.reg 2402,.reg 2371]),
   (none,.alu (.shr 64 true) 2428 [.reg 2427,.imm 63]),
   (none,.alu (.mulHi 64 false) 2429 [.reg 2427,.reg 2256]),
   (none,.alu (.mulLo 64) 2430 [.reg 2428,.reg 2256]),
   (none,.alu (.add 64) 2431 [.reg 2429,.reg 2430]),
   (none,.alu (.mulLo 64) 2432 [.reg 2427,.reg 2256])] ++
  suffix 2432 2431 2373 2377 2433

/-- The instruction list carries the digit site at instructions 2713 to 2744. -/
def DigitCode (C : List PInstr) : Prop := (C.drop 2713).take 32 = digitSegment

/-- The compiled gadget_kernel carries its own digit site. -/
theorem digit_code : DigitCode gadget_kernel.body := rfl

/-- The digit site writes register 40 and registers 2427 to 2451. -/
def digitWritten (r : ℕ) : Bool := r == 40 || (decide (2427 ≤ r) && decide (r ≤ 2451))

theorem digit_length : digitSegment.length = 32 := rfl

theorem digit_targets : (targets digitSegment).all digitWritten = true := rfl

/-- The digit site leaves the two words of the distance in registers 2450 and 2451. -/
theorem digit_yields {z f : ℤ} {D rem : ℕ} (hx : -2^63 ≤ z - f ∧ z - f < 2^63)
    (hD : D < 2^63) (hr : rem < D) :
    Yields digitSegment [(2402,lo z),(2371,lo f),(2256,D),(2373,rem),(2377,0)]
      [(2450,distance (z - f) D rem % 2^64),(2451,distance (z - f) D rem / 2^64)] := by
  have m := magnitude (X := (z - f) * D) (y := rem)
    (p := (AluOp.mulLo 64).apply [(AluOp.sub 64).apply [lo z,lo f],D])
    (q := (AluOp.add 64).apply [(AluOp.mulHi 64 false).apply
        [(AluOp.sub 64).apply [lo z,lo f],D],
      (AluOp.mulLo 64).apply [(AluOp.shr 64 true).apply
        [(AluOp.sub 64).apply [lo z,lo f],63],D]])
    (by rw [difference,product_low hx]) (by rw [difference,product_split hx hD]) (by omega)
    (room hx hD hr)
  exact ⟨_,rfl,congrArg some m.1,congrArg some m.2,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Distance
