import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBlocks
/-!
# Distance from the proposed value to the rational center

The sampler computes the signed product, subtracts the remainder and
takes its absolute value. The common block leaves the two magnitude
words for both the filter and the optional exact test.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Distance
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open LiftFix (word exec targets Holds Yields Covers lo hi widen sub_words)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## Reading registers and instructions -/

/-- A register that a register list holds is one of its pairs. -/
theorem word_mem : ∀ {ρ : LiftFix.Words} {r v : ℕ}, word ρ r = some v → (r,v) ∈ ρ
  | [], _, _, h => by cases h
  | (a,x)::ρ, r, v, h => by
    unfold word at h
    cases e : Nat.beq a r <;> rw [e] at h
    · exact List.mem_cons_of_mem _ (word_mem h)
    · obtain rfl := Nat.eq_of_beq_eq_true e
      cases h
      exact List.mem_cons_self

/-- A thread that holds every pair of a register list holds the list. -/
theorem holds {s : Thread} {pc : ℕ} {ρ : LiftFix.Words} (safe : s.fault = false) (line : s.pc = pc)
    (h : ∀ e ∈ ρ, s.regs e.1 = some e.2) : Holds s pc ρ :=
  ⟨safe,line,fun r v k => h (r,v) (word_mem k)⟩

/-! ## The words of the suffix -/

/-- The low word that the suffix computes from the product words `p` and `q` and the
remainder word `y`. -/
def magnitudeLow (p q y : ℕ) : ℕ :=
  (AluOp.xor 64).apply [LiftFix.narrow.apply [(AluOp.add 128).apply
      [widen.apply [LiftFix.narrow.apply [(AluOp.sub 128).apply [widen.apply [p],widen.apply [y]]]],
        widen.apply [(AluOp.shr 64 true).apply [LiftFix.narrow.apply [(AluOp.sub 128).apply
          [widen.apply [q],(AluOp.add 128).apply [widen.apply [0],(AluOp.sub 128).apply
            [1,(AluOp.setp .ge 128 false).apply [widen.apply [p],widen.apply [y]]]]]],63]]]],
    (AluOp.shr 64 true).apply [LiftFix.narrow.apply [(AluOp.sub 128).apply
      [widen.apply [q],(AluOp.add 128).apply [widen.apply [0],(AluOp.sub 128).apply
        [1,(AluOp.setp .ge 128 false).apply [widen.apply [p],widen.apply [y]]]]]],63]]

/-- The high word that the suffix computes from the product words `p` and `q` and the
remainder word `y`. -/
def magnitudeHigh (p q y : ℕ) : ℕ :=
  (AluOp.xor 64).apply [LiftFix.narrow.apply [(AluOp.add 128).apply
      [widen.apply [LiftFix.narrow.apply [(AluOp.sub 128).apply
          [widen.apply [q],(AluOp.add 128).apply [widen.apply [0],(AluOp.sub 128).apply
            [1,(AluOp.setp .ge 128 false).apply [widen.apply [p],widen.apply [y]]]]]]],
        (AluOp.add 128).apply [widen.apply [(AluOp.shr 64 true).apply [LiftFix.narrow.apply
            [(AluOp.sub 128).apply [widen.apply [q],(AluOp.add 128).apply [widen.apply [0],
              (AluOp.sub 128).apply [1,(AluOp.setp .ge 128 false).apply
                [widen.apply [p],widen.apply [y]]]]]],63]],
          (AluOp.setp .ge 128 false).apply [(AluOp.add 128).apply
            [widen.apply [LiftFix.narrow.apply [(AluOp.sub 128).apply
              [widen.apply [p],widen.apply [y]]]],
             widen.apply [(AluOp.shr 64 true).apply [LiftFix.narrow.apply [(AluOp.sub 128).apply
               [widen.apply [q],(AluOp.add 128).apply [widen.apply [0],(AluOp.sub 128).apply
                 [1,(AluOp.setp .ge 128 false).apply [widen.apply [p],widen.apply [y]]]]]],
               63]]],18446744073709551616]]]],
    (AluOp.shr 64 true).apply [LiftFix.narrow.apply [(AluOp.sub 128).apply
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

/-- Only these registers can change during the common distance block. -/
def written (r : ℕ) : Bool := r == 145 || (decide (312 ≤ r) && decide (r ≤ 336))

theorem yields {z f : ℤ} {D rem : ℕ} (hx : -2^63 ≤ z - f ∧ z - f < 2^63)
    (hD : D < 2^63) (hr : rem < D) :
    Yields (Trace.block 364 32) [(279,lo z),(223,lo f),(311,D),(225,rem),(229,0)]
      [(335,distance (z - f) D rem % 2^64),(336,distance (z - f) D rem / 2^64)] := by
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
