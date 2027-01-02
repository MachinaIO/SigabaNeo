import SigabaNeoStd.Circuit.Unsigned.Operations

/-! Share a pair of subexpressions in both the net and its mathematical page. In
particular the accumulated result of a loop can be used several times by a step
without copying the entire circuit for the preceding iterations. -/
namespace SigabaNeo.Fixed.Unsigned

open Paper

def Context.extend (C : Context) (n m : ℕ) : Context :=
  ⟨.pair (.pair (.vec n) (.vec m)) C.wires, (.i, ℕ × ℕ) :: C.scope,
    fun x => ((x.1.1.toNat, x.1.2.toNat), C.bind x.2)⟩

namespace Word
variable {C : Context} {n m l : ℕ}

private def slot (C : Context) : Term ((.i, ℕ × ℕ) :: C.scope) (ℕ × ℕ) := .ref .i (by simp)

def first (C : Context) (n m : ℕ) : Word (C.extend n m) n :=
  ⟨.seq .fst .fst, .fst (slot C), fun _ => rfl⟩

def second (C : Context) (n m : ℕ) : Word (C.extend n m) m :=
  ⟨.seq .fst .snd, .snd (slot C), fun _ => rfl⟩

def bindBody (a : Word C n) (b : Word C m) (body : Word (C.extend n m) l) : Word C l :=
  { net := .seq (.pair (.pair a.net b.net) .id) body.net
    term := .app (.family .i body.term) (.pair a.term b.term)
    exact := by
      intro x
      simp only [Term.eval, a.exact, b.exact]
      exact body.exact ((a.net.eval x, b.net.eval x), x) }

def share (a : Word C n) (b : Word C m)
    (f : {D : Context} → Word D n → Word D m → Word D l) : Word C l :=
  bindBody a b (f (first C n m) (second C n m))

theorem share_work (a : Word C n) (b : Word C m)
    (f : {D : Context} → Word D n → Word D m → Word D l) :
    (a.share b f).net.schedule.count = a.net.schedule.count + b.net.schedule.count +
      (f (first C n m) (second C n m)).net.schedule.count := rfl

theorem first_work (C : Context) (n m : ℕ) : (first C n m).net.schedule.count = 0 := rfl

theorem second_work (C : Context) (n m : ℕ) : (second C n m).net.schedule.count = 0 := rfl

theorem bits_share {n m k : ℕ} (a : Word C n) (b : Word C m)
    (f : {D : Context} → Word D n → Word D m → Word D k) (x : C.Input) :
    (a.share b f).bits x =
      (f (first C n m) (second C n m)).bits ((a.bits x,b.bits x),x) := rfl

def inputs (a b : U64 C) (x : C.Input) : (C.extend 64 64).Input := ((a.bits x, b.bits x), x)

theorem value_share (a b : U64 C) (f : {D : Context} → U64 D → U64 D → U64 D)
    (x : C.Input) : (a.share b f).value x =
      (f (first C 64 64) (second C 64 64)).value (inputs a b x) := rfl

theorem value_first (a b : U64 C) (x : C.Input) :
    (first C 64 64).value (inputs a b x) = a.value x := rfl

theorem value_second (a b : U64 C) (x : C.Input) :
    (second C 64 64).value (inputs a b x) = b.value x := rfl

end Word
end SigabaNeo.Fixed.Unsigned
