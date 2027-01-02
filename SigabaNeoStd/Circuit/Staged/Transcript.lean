import SigabaNeo.Trusted.Circuit.Controller
import SigabaNeoStd.Circuit.Ops.Framing

/-!
# Replaying an interaction from the framed transcript

A step reads the original input followed by all previous replies. The parser is
total so that a device also has semantics on malformed bit strings. The replay
theorem covers every reply to every reachable request, without a depth bound.
-/

namespace SigabaNeo.Circuit.Staged
open Cslib
set_option autoImplicit false
variable {ops : Nat}

def answer : (q : Query ops) → List Bool → Answer ops q
  | .inl n, bs =>
    ⟨(BitVec.ofBoolListLE bs).toNat % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  | .inr _, bs => bs

theorem word_roundtrip {n : Nat} (x : BitVec n) :
    (BitVec.ofBoolListLE (Fixed.word x)).toNat = x.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (BitVec.ofBoolListLE _).getLsbD i = x.getLsbD i
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  by_cases h : i < n
  · simp [Fixed.word, h]
  · simp [Fixed.word, Nat.le_of_not_gt h, BitVec.getLsbD_of_ge]

@[simp] theorem answer_reply (q : Query ops) (r : Answer ops q) :
    answer q (reply q r) = r := by
  cases q with
  | inr => rfl
  | inl n =>
    change Fin (n+1) at r
    apply Fin.ext
    have lt : r.val < 2^(n.log2+1) := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ r.isLt) Nat.lt_log2_self
    change (BitVec.ofBoolListLE (Fixed.word _)).toNat % (n+1) = r.val
    rw [word_roundtrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt r.isLt]

def next : Process ops → List (List Bool) → Event ops
  | .pure y, _ => .inl y
  | .liftBind q _, [] => .inr q
  | .liftBind q k, b :: bs => next (k (answer q b)) bs

/-- The parser discards only the padding bit, irrespective of its value. -/
def history {n : Nat} (x : BitVec (n+1)) : List (List Bool) :=
  (Ops.parseTuple (List.ofFn fun i : Fin n => x.getLsbD i.val)).getD []

theorem history_framed (h : List (List Bool)) :
    history ((BitVec.ofBoolListLE (encodeTuple h)).setWidth ((encodeTuple h).length+1)) = h := by
  have read (bs : List Bool) :
      (List.ofFn fun i : Fin bs.length =>
        ((BitVec.ofBoolListLE bs).setWidth (bs.length+1)).getLsbD i.val) = bs := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    rw [List.getElem_ofFn]
    simp only [BitVec.getLsbD, BitVec.toNat_setWidth_of_le (Nat.le_succ _)]
    change (BitVec.ofBoolListLE bs).getLsbD i = _
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  rw [history, read, Ops.parseTuple_encodeTuple]
  rfl

def signal (p : List Bool → Process ops) (n : Nat) (x : BitVec (n+1)) : Nat :=
  let h := history x
  eventCode (next (p (h.headD [])) h.tail)

theorem executes {c : Controller ops} {h : List (List Bool)} {p : Process ops}
    (correct : ∀ replies, c.read (h ++ replies) = eventCode (next p replies)) :
    c.Executes h p := by
  induction p generalizing h with
  | pure x =>
    exact .done (by simpa only [List.append_nil, next] using correct [])
  | liftBind q k ih =>
    refine .ask (by simpa only [List.append_nil, next] using correct []) ?_
    intro r
    apply ih
    intro rs
    simpa only [List.append_assoc, List.singleton_append, next, answer_reply] using
      correct (reply q r :: rs)

theorem executes_signal (c : Controller ops) (p : List Bool → Process ops)
    (correct : ∀ n (x : BitVec (n+1)),
      (((c.logic n).run (.cons ⟨x⟩ .nil) 0).get .here).data.toNat = signal p n x)
    (x : List Bool) : c.Executes [x] (p x) := by
  apply executes
  intro rs
  unfold Controller.read Fixed.framed
  dsimp only
  rw [correct, signal, history_framed]
  rfl

end SigabaNeo.Circuit.Staged
