import ExpLUT.FlowFactorSpan

/-! Matrix index and byte-interval bounds across both supported limb counts. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

/-- Values fixed throughout the lower-matrix factorization. -/
structure Fixed (f : Factor) (x : File) : Prop where
  threads : x 0 = 32
  group : x 1 = 0
  lane : x 2 = f.slot
  handle : x 7 = f.base
  start : x 284 = f.slot * fsquare f.wide

theorem Fixed.keep {f : Factor} {x y : File} (h : Fixed f x)
    (eq : ∀ i, i ≤ 284 → y i = x i) : Fixed f y :=
  ⟨(eq _ (by decide)).trans h.threads,(eq _ (by decide)).trans h.group,
   (eq _ (by decide)).trans h.lane,(eq _ (by decide)).trans h.handle,
   (eq _ (by decide)).trans h.start⟩

def fpos (u : Bool) (i j : Nat) := i * frows u + j

theorem matrix_bounds {u : Bool} {i j : Nat} (hi : i < frows u) (hj : j < frows u) :
    fpos u i j < fsquare u := by
  cases u <;> simp [fpos,frows,fsquare] at * <;> omega

theorem diag_bounds {u : Bool} {i : Nat} (hi : i < frows u) :
    i * fdiag u < fsquare u := by
  cases u <;> simp [fdiag,frows,fsquare] at * <;> omega

theorem fdiag_eq (u : Bool) (i : Nat) :
    i * fdiag u = fpos u i i := by
  cases u <;> simp [fdiag,fpos,frows] <;> omega

theorem Factor.group_bound (f : Factor) :
    f.slot*fsquare f.wide + fsquare f.wide ≤ 254016 := by
  have h := f.active
  cases hw : f.wide <;> simp [fsquare] <;> omega

theorem Factor.traps_bound (f : Factor) :
    f.slot*frect f.wide + frect f.wide ≤ 42336 := by
  have h := f.active
  cases hw : f.wide <;> simp [frect] <;> omega

theorem Factor.minimum (f : Factor) : 1 ≤ frows f.wide := by
  cases f.wide <;> decide

theorem Factor.maximum (f : Factor) : frows f.wide ≤ 126 := by
  cases f.wide <;> decide

theorem Factor.state_end {f : Factor} {x : File} (w b : Nat)
    (h : Fixed f x) (hb : 8 ≤ b) : f.cost 2257 x w b :=
  factor_status f x w b hb h.threads h.group h.lane h.handle

macro "fcfixed " h:term:max : tactic => `(tactic|
  (constructor
   · simpa [put] using Fixed.threads $h
   · simpa [put] using Fixed.group $h
   · simpa [put] using Fixed.lane $h
   · simpa [put] using Fixed.handle $h
   · simpa [put] using Fixed.start $h))

macro "fcget " h:term:max " + " off:term:max : tactic => `(tactic|
  (fcload
   · refine Span.read $h $off ?_ (by decide) (by decide) (by decide)
     have hh := Span.bound $h
     simp [put,value,ofInt, *] <;> omega))

macro "fcset " h:term:max " + " off:term:max : tactic => `(tactic|
  (refine Safe.write rfl (Span.write $h $off ?_ (by decide) (by decide) (by decide)) (by fpay) ?_
   · have hh := Span.bound $h
     simp [put,value,ofInt, *] <;> omega))

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.Fixed.keep
#print axioms Flow.matrix_bounds
#print axioms Flow.diag_bounds
#print axioms Flow.fdiag_eq
#print axioms Flow.Factor.group_bound
#print axioms Flow.Factor.traps_bound
#print axioms Flow.Factor.minimum
#print axioms Flow.Factor.maximum
#print axioms Flow.Factor.state_end
end ExpLUT
