import ExpLUT.FlowFactorReflection

/-! Paired trapdoor reads for one Gram coefficient. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

structure GramVars (f : Factor) (x : File) : Prop extends Fixed f x where
  traps : x 282 = f.slot * frect f.wide
  zero : x 285 = 0

macro "fcgram " h:term:max : tactic => `(tactic|
  (constructor
   · fcfixed (GramVars.toFixed $h)
   · simpa [put] using GramVars.traps $h
   · simpa [put] using GramVars.zero $h))

macro "fctrap" : tactic => `(tactic|
  (simp [value,put,AluOp.apply,Factor.trap, *] <;> omega))

theorem Factor.columns (f : Factor) : 1 ≤ fcolumns f.wide ∧ fcolumns f.wide ≤ 21 := by
  cases f.wide <;> decide

theorem rect_bounds {u : Bool} {i k : Nat} (hi : i < frows u) (hk : k < fcolumns u) :
    i * fcolumns u + k < frect u := by
  cases u <;> simp [frows,fcolumns,frect] at * <;> omega

theorem factor_trap_pair (f : Factor) (x : File) (w i j k b fuel : Nat)
    (h : GramVars f x) (hi : i < frows f.wide) (hj : j < frows f.wide) (hk : k < fcolumns f.wide)
    (pi : x 286 = i) (pj : x 287 = j) (pk : x 288 = k)
    (hb : 400 + b ≤ fuel)
    (tail : ∀ y, GramVars f y → y 286 = i → y 287 = j → y 288 = k → f.cost 793 y w b) :
    f.cost 396 x w fuel := by
  have h7 := h.handle
  have h282 := h.traps
  have il := rect_bounds hi hk
  have jl := rect_bounds hj hk
  have left := f.trap_span _ il
  have right := f.trap_span _ jl
  have rl := left.bound
  have rr := right.bound
  have group := f.traps_bound
  unfold Factor.trap at rl rr
  unfold Factor.cost
  fcput (i * fcolumns f.wide)
  · fctrap
  fcput (i * fcolumns f.wide + f.slot * frect f.wide)
  · fctrap
  fcput (j * fcolumns f.wide)
  · fctrap
  fcput (j * fcolumns f.wide + f.slot * frect f.wide)
  · fctrap
  fcput (f.slot * frect f.wide + (j * fcolumns f.wide + k))
  · fctrap
  fcput (48*(f.slot * frect f.wide + (j * fcolumns f.wide + k)))
  · fctrap
  fcput (f.base + ftraps f.wide)
  · fctrap
  fcput (f.trap (j * fcolumns f.wide + k))
  · fctrap
  fcpeek right + 16
  fcpeek right + 40
  fcpeek right + 32
  fcpeek right + 24
  fcput (f.slot * frect f.wide + (i * fcolumns f.wide + k))
  · fctrap
  fcput (48*(f.slot * frect f.wide + (i * fcolumns f.wide + k)))
  · fctrap
  fcput (f.trap (i * fcolumns f.wide + k))
  · fctrap
  fcput (f.trap (i * fcolumns f.wide + k) + 17)
  · fctrap
  fcpeek left + 17
  fcpeek left + 0
  fcpeek right + 0
  fcpeek left + 8
  fcpeek right + 8
  fcpeek left + 16
  fcpeek left + 41
  fcpeek left + 24
  fcpeek left + 32
  fcpeek left + 40
  apply Safe.more (b:=b)
  · apply tail
    · fcgram h
    · simpa [put] using pi
    · simpa [put] using pj
    · simpa [put] using pk
  · fcbudget

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.Factor.columns
#print axioms Flow.rect_bounds
#print axioms Flow.factor_trap_pair
end ExpLUT
