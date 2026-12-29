import SigabaNeoStd.Circuit.Direct.Compiler.Wiring

/-! A cursor for the transcript. Each draw consumes exactly one reply
per bit; an insufficient prefix issues the next request instead. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Cslib Block
set_option autoImplicit false

variable {ops : Nat}

theorem sample_ok (test : Result → Prop) (rs : Replies) (n : Nat)
    (f : List Bool → Process ops) (ask : rs.length < n → test none)
    (go : n ≤ rs.length → Responds test (rs.drop n) (f ((rs.take n).map coinValue))) :
    Responds test rs (ProbOracleComp.sample (Program.coins n) >>= f) := by
  induction n generalizing rs f with
  | zero =>
    simpa [Ops.coins_zero,ProbOracleComp.sample_pure] using go (Nat.zero_le _)
  | succ n ih =>
    have hc : Program.coins (n+1) =
        ProbComp.uniform Bool >>= fun b => Program.coins n >>= fun bs => pure (b :: bs) := by
      simp [Program.coins,List.replicate_succ,List.mapM_cons]
    rw [hc,ProbOracleComp.sample_bind,bind_assoc]
    have eq (f : Bool → Process ops) : (ProbOracleComp.sample (ProbComp.uniform Bool) >>= f) =
        .liftBind (.inl 1 : Query ops) (fun i => f (coinValue i)) := rfl
    rw [eq]
    cases rs with
    | nil => exact .ask (ask (Nat.succ_pos _))
    | cons a rs =>
      apply Responds.next
      simp only [ProbOracleComp.sample_bind,ProbOracleComp.sample_pure,bind_assoc,pure_bind]
      exact ih rs _ (fun h => ask (by simpa using h)) (fun h => by simpa using go (by simpa using h))

structure Cursor where
  width : Nat
  counter : Route
  spent : Nat
  data : Route

namespace Cursor

def Live (c : Cursor) (x : Bus) (rs : Replies) : Prop :=
  c.spent+rs.length < 2^c.width ∧
  (∀ i < c.width, Pin.read x (c.counter i) = (c.spent+rs.length).testBit i) ∧
  ∀ i < rs.length, Pin.read x (c.data i) = stream (rs.map coinValue) i

def shift (c : Cursor) (n : Nat) : Cursor :=
  { c with counter := movePin n ∘ c.counter, data := movePin n ∘ c.data }

def skip (c : Cursor) (n : Nat) : Cursor :=
  { c with spent := c.spent+n, data := fun i => c.data (n+i) }

def take (c : Cursor) (n : Nat) := append n c.data (literal 0)

def wait (c : Cursor) (n : Nat) (p : Packet) :=
  if n = 0 then p else p.check (via c.counter (before c.width (c.spent+n-1))) true

variable {x : Bus} {rs : Replies} {c : Cursor}

theorem Live.shift (h : c.Live x rs) (n : Nat) (y : Bus) :
    (c.shift n).Live (append n y x) rs := by
  simpa only [Live,Cursor.shift,Function.comp_apply,move_read] using! h

theorem Live.skip (h : c.Live x rs) (n : Nat) (hn : n ≤ rs.length) :
    (c.skip n).Live x (rs.drop n) := by
  have e : c.spent+n+(rs.drop n).length = c.spent+rs.length := by rw [List.length_drop];omega
  simp only [Live,Cursor.skip,e]
  refine ⟨h.1,h.2.1,?_⟩
  intro i hi
  rw [List.map_drop,stream_drop,h.2.2 _ (by rw [List.length_drop] at hi;omega)]

theorem Live.take (h : c.Live x rs) (n : Nat) (hn : n ≤ rs.length) :
    Pin.read x ∘ c.take n = stream ((rs.take n).map coinValue) := by
  funext i
  rw [Cursor.take,Function.comp_apply,List.map_take,stream_take]
  by_cases hi : i<n
  · rw [append_left hi,ite_eq_left hi,h.2.2 _ (by omega)]
  · simp [append,hi,literal,Pin.read]

theorem Live.sample (h : c.Live x rs) (n : Nat) (p : Packet)
    (f : List Bool → Process ops)
    (go : n ≤ rs.length → p.Realizes x (rs.drop n) (f ((rs.take n).map coinValue))) :
    (c.wait n p).Realizes x rs (ProbOracleComp.sample (Program.coins n) >>= f) := by
  have b (hp : n ≠ 0) :
      (via c.counter (before c.width (c.spent+n-1))).run x 0 = decide (n ≤ rs.length) := by
    rw [via_run,before_bit (Pin.read x ∘ c.counter) h.1 h.2.1]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    omega
  apply sample_ok
  · intro hs
    rw [wait,ite_eq_right (by omega)]
    exact Packet.stopped _ true ((b (by omega)).trans (decide_eq_false (by omega)))
  · intro hn
    rw [wait]
    split
    · exact go hn
    · exact Packet.proceed true ((b (by assumption)).trans (decide_eq_true hn)) (go hn)

end Cursor

abbrev Cont := Cursor → Heap → Packet

def Agrees (cont : Cont) (next : Store → Process ops) : Prop :=
  ∀ (c : Cursor) (s : Heap) (x : Bus) (rs : Replies), c.Live x rs →
    (cont c s).Realizes x rs (next (s.read x))

end SigabaNeo.Circuit.Direct.Compiler
