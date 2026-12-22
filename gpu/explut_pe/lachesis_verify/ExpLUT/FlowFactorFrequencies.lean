import ExpLUT.FlowFactorGramLaunch

/-! Root selection and all local reads of one transform term. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

/-- The footprint of one slot of the private stack contains only the
    populated bytes at offsets 0 through 17. -/
theorem factor_stack_read (f : Factor) (i k n off a : Nat)
    (ha : a = stack+24*i+off) (hi : i < 16) (he : off + k*n ≤ 18) (width : k*n ∣ 8) (alignment : k*n ∣ off) :
    f.port.read 384 (.sp .local) k n a := by
  subst a
  have stride : k*n ∣ 24 := width.trans (by decide)
  refine ⟨width.trans (by decide),Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_add (width.trans (by decide))
    (dvd_mul_of_dvd_left stride i)) alignment),?_⟩
  simp only [stack,populated]
  exact ⟨by omega,by omega,by intro j lo ub; omega⟩

macro "fcstack " f:term:max " at " i:term:max " + " off:term:max : tactic => `(tactic|
  (fcload
   · refine factor_stack_read $f $i _ _ $off _ ?_ (by omega) (by decide)
       (by decide) (by decide)
     simp [value,put,ofInt,stack] <;> omega))

theorem factor_frequency (f : Factor) (x : File) (i j b fuel : Nat)
    (h : TopVars f x) (hi : i < 16) (pi : x 24 = i) (pj : x 16 = j)
    (hb : 210+b ≤ fuel)
    (tail : ∀ y, TopVars f y → y 24 = i → y 16 = j → f.cost 357 y 384 b) :
    f.cost 147 x 384 fuel := by
  let v := (x 24 * x 15) % 2^64
  let d := (v &&& 31) % 2^64
  have lim : v &&& 31 ≤ 31 := Nat.and_le_right
  have hd : d < 32 := by unfold d; omega
  have src := f.root_span d hd
  have room := src.bound
  have h6 := h.localBase
  have h7 := h.handle
  unfold Factor.cost
  fcput v
  · rfl
  fcput d
  · rfl
  fcput (24*i)
  · fcindex
  fcput (stack+24*i)
  · simp [value,put,AluOp.apply,h6,stack]; omega
  fcstack f at i + 16
  fcput (d*48)
  · fcindex
  fcput (f.base + d*48)
  · fcindex
  fcput (f.base + froots f.wide + d*48 + 17)
  · fcindex
  fcpeek src + 17
  fcpeek src + 0
  fcstack f at i + 0
  fcpeek src + 8
  fcstack f at i + 8
  fcpeek src + 16
  fcpeek src + 41
  fcpeek src + 24
  fcpeek src + 32
  fcpeek src + 40
  apply Safe.more (b:=b)
  · apply tail
    · fctop h
    · simpa [put] using pi
    · simpa [put] using pj
  · fcbudget

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_stack_read
#print axioms Flow.factor_frequency
end ExpLUT
