import SigabaNeoStd.Circuit.Unsigned.Share

/-! Fixed-width iteration. Build the transition once with independent state
and parameter pins, then connect one copy per tick. Each copy is charged. -/
namespace SigabaNeo.Fixed.Unsigned.Word

set_option autoImplicit false
variable {C : Context} {n m : ℕ}

private def chain (b : Word C m) (body : Word (C.extend n m) n) : ℕ → Word C n → Word C n
  | 0, x => x
  | k+1, x => chain b body k (x.bindBody b body)

def iterate (a : Word C n) (b : Word C m) (k : ℕ)
    (step : {D : Context} → Word D n → Word D m → Word D n) :=
  chain b (step (first C n m) (second C n m)) k a

theorem iterate_succ (a : Word C n) (b : Word C m) (k : ℕ)
    (step : {D : Context} → Word D n → Word D m → Word D n) :
    a.iterate b (k+1) step = (a.share b step).iterate b k step := by
  rw [iterate,chain]
  rfl

theorem iterate_last (a : Word C n) (b : Word C m) (k : ℕ)
    (step : {D : Context} → Word D n → Word D m → Word D n) :
    a.iterate b (k+1) step = (a.iterate b k step).share b step := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ,ih,iterate_succ a]

theorem iterate_work (a : Word C n) (b : Word C m) (k : ℕ)
    (step : {D : Context} → Word D n → Word D m → Word D n) :
    (a.iterate b k step).net.schedule.count = a.net.schedule.count +
      k * (b.net.schedule.count + (step (first C n m) (second C n m)).net.schedule.count) := by
  induction k generalizing a with
  | zero => rw [Nat.zero_mul,Nat.add_zero]; rfl
  | succ k ih =>
    rw [iterate_succ,ih,Nat.succ_mul]
    change a.net.schedule.count + b.net.schedule.count + 0 +
      (step (first C n m) (second C n m)).net.schedule.count + _ = _
    omega

end SigabaNeo.Fixed.Unsigned.Word
