import SigabaNeoStd.Circuit.Unsigned.Iterate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Arithmetic

/-!
# Directed exponential bounds

The comparison uses the same two guarded coefficient words at each
of five Horner steps. The last fourteen products square the respective
bounds, with a binding at every level to avoid duplicating the circuit
that supplies the two identical operands.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates.Binary

open Double
open SigabaNeo.Fixed.Unsigned (Word Context)

set_option exponentiation.threshold 2400

abbrev Pair (C : Context) := Value C × Value C
def Tracks {C : Context} (r : C.Input) (a : Pair C) (x : ℝ × ℝ) :=
  Has r a.1 x.1 ∧ Has r a.2 x.2

variable {C : Context} {r : C.Input} {a : Pair C} {lo hi : ℝ}

theorem has_share {n m : ℕ} (v : Word C n) (w : Word C m)
    (f : {D : Context} → Word D n → Word D m → Value D) (r : C.Input) (x : ℝ)
    (step : ∀ {D : Context} (s : D.Input) (a : Word D n) (b : Word D m),
      a.bits s = v.bits r → b.bits s = w.bits r → Has s (f a b) x) :
    Has r (v.share w f) x :=
  step (D := C.extend n m) ((v.bits r,w.bits r),r) (Word.first C n m) (Word.second C n m) rfl rfl

def stepNet (a : Pair C) (k : ℕ) (s : Pair C) : Pair C :=
  (fused false (times true a.2 (publicValue (coeffUp k))) s.2,
   fused true (times false a.1 (publicValue (coeffDown k))) s.1)

def start (a : Pair C) : Pair C :=
  let f := stepNet a
  f 1 (f 2 (f 3 (f 4 (f 5 (.constant _ 0,.constant _ (2^576))))))

def power (n : ℕ) (u : Bool) (a : Value C) : Value C :=
  a.iterate (.constant 0 0) n fun x _ ↦ times u x x

private theorem power_succ (n : ℕ) (u : Bool) (a : Value C) :
    power (n+1) u a = (power n u a).share (.constant 0 0) (fun x _ ↦ times u x x) :=
  Word.iterate_last ..

def expNet (a : Pair C) : Pair C :=
  let s := start a
  (power 14 false s.1, power 14 true s.2)

variable (hp : Tracks r a (lo,hi)) (hl : Separated lo) (hh : Separated hi)
  (hle : lo ≤ 64) (hu : hi ≤ 64)

include hp hl hh hle hu

theorem stepNet_eq {k : ℕ} (h : 1 ≤ k) (h' : k ≤ 5)
    {w : Pair C} {s : ℝ × ℝ} (hs : Tracks r w s ∧ Band 0 (11/10) s) :
    Tracks r (stepNet a k w) (step lo hi k s) ∧ Band 0 (11/10) (step lo hi k s) := by
  obtain ⟨d,u⟩ := factors h h'
  have cd := coefficient_eq (by interval_cases k <;> decide)
    (by interval_cases k <;> decide) d r
  have cu := coefficient_eq (by interval_cases k <;> decide)
    (by interval_cases k <;> decide) u r
  obtain ⟨bd,bu,_,_⟩ := products_inRange hl hh hle hu h h'
  have stepRange := step_inRange hl hh hle hu h h' hs.2.1 hs.2.2
  have sr := horner hl hh hle hu h h' hs.2
  refine ⟨⟨fused_eq false (times_eq true hp.2 cu bu) hs.1.2 stepRange.1,
    fused_eq true (times_eq false hp.1 cd bd) hs.1.1 stepRange.2.1⟩, ?_⟩
  unfold Band at sr ⊢
  constructor <;> constructor <;> linarith only [sr.1.1,sr.1.2,sr.2.1,sr.2.2]

theorem start_eq : Tracks r (start a) (taylor lo hi) := by
  have z : Tracks r (.constant _ 0, .constant _ (2^576)) (0,1) ∧ Band 0 (11/10) (0,1) := by
    norm_num [Tracks, Has, Band]
  have a₅ := stepNet_eq hp hl hh hle hu (k := 5) (by decide) (by decide) z
  have a₄ := stepNet_eq hp hl hh hle hu (k := 4) (by decide) (by decide) a₅
  have a₃ := stepNet_eq hp hl hh hle hu (k := 3) (by decide) (by decide) a₄
  have a₂ := stepNet_eq hp hl hh hle hu (k := 2) (by decide) (by decide) a₃
  exact (stepNet_eq hp hl hh hle hu (k := 1) (by decide) (by decide) a₂).1

theorem expNet_eq : Tracks r (expNet a) (expBounds lo hi) := by
  suffices h : ∀ n ≤ 14, Tracks r (power n false (start a).1, power n true (start a).2)
      (square^[n] (taylor lo hi)) from h 14 le_rfl
  intro n hn
  induction n with
  | zero => exact start_eq hp hl hh hle hu
  | succ n ih =>
    have h := ih (by omega)
    have e := square_inputs hl hh hle hu hn
    rw [Function.iterate_succ_apply', power_succ, power_succ]
    constructor
    · apply has_share
      intro D s v _ hv _
      exact times_eq false (h.1.copy hv) (h.1.copy hv) e.1
    · apply has_share
      intro D s v _ hv _
      exact times_eq true (h.2.copy hv) (h.2.copy hv) e.2

end SigabaNeo.Lattices.GPU.Trapdoor.Gates.Binary
