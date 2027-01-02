import SigabaNeoStd.Lattices.GPU.Runtime.SampleLaw
import SigabaNeoStd.Lattices.GPU.Runtime.SampleStatus
import SigabaNeoStd.Lattices.GPU.Runtime.SampleFormat
import SigabaNeoStd.Lattices.GPU.Runtime.ScalarGates

namespace SigabaNeo.Lattices.GPU.Runtime.Sample
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open NatWire Network
local notation "B" => (2^64 : ℕ)
variable {C : Context}

/-- The high bit is independent of the word, in particular failure is
distinguishable from a successful zero. Each lane is computed once. -/
def packed (x : ℕ) (bad : Bool) := if bad then B+x else x

def failures (z : Bus C) : ℕ → Flag C
  | 0 => .lit false
  | i+1 => (failures z i).or ((z i).lt (.lit B)).inv

theorem failures_eq (z : Bus C) (r : C.Input) (n : ℕ) (bad : ℕ → Bool)
    (eq : ∀ i < n, decide (B ≤ (z i).read r) = bad i) :
    (failures z n).test r = (List.range n).any bad := by
  induction n with
  | zero => simp [failures]
  | succ i ih =>
    rw [failures,Flag.test_or,ih (fun j h ↦ eq j (by omega)),Flag.test_inv,test_lt,
      read_lit,List.range_succ,List.any_append]
    simp only [← decide_not,not_lt,eq i (by omega)]
    simp

def publish (n w count : ℕ) (x : Bus C)
    (out : {D : Context} → Bus D → Bus D) : Word C (32+8*(w*count)) :=
  feed 9 n (lit 0) x fun _ z ↦
    reply w count (out (fun i ↦ (z i).clip 64)) (bit (failures z n))

theorem publish_eq {n w count : ℕ} (x : Bus C)
    (out : {D : Context} → Bus D → Bus D) (r : C.Input)
    (word : Words) (bad : ℕ → Bool) (f : Words)
    (data : ∀ i < n, (x i).read r = packed (word i) (bad i))
    (bound : ∀ i < n, word i < B)
    (finish : ∀ {D : Context} (s : D.Input) (y : Bus D),
      (∀ i < n, (y i).read s = word i) → ∀ j < count, (out y j).read s = f j) :
    (publish n w count x out).bits r =
      ReplyCodec.join (w*count) (.single (status n bad) (Buffer.mk w count f).encode) := by
  apply feed_eq
  intro D s _ z _ hz
  have lane_eq (i : ℕ) (hi : i < n) : (z i).read s = packed (word i) (bad i) := by
    rw [hz i hi,values,data i hi,Nat.mod_eq_of_lt]
    have := bound i hi
    unfold packed; split <;> omega
  apply reply_eq
  · rw [read_bit,failures_eq z s n bad,status]
    · cases (List.range n).any bad <;> rfl
    · intro i hi
      rw [lane_eq i hi,packed]
      have := bound i hi
      cases bad i <;> simp; omega
  · apply finish
    intro i hi
    rw [read_clip,lane_eq i hi,packed]
    split
    · rw [Nat.add_mod_left,Nat.mod_eq_of_lt (bound i hi)]
    · exact Nat.mod_eq_of_lt (bound i hi)

def format (p : Format) (x : Bus C) :=
  publish p.work p.width p.count x fun y j ↦
    if p.compact then y j else Network.signed (y (p.owner j)) (p.s.q j)

theorem format_eq (p : Format) (h : p.s.Valid) (x : Bus C) (r : C.Input)
    (word : Words) (bad : ℕ → Bool)
    (data : ∀ i < p.work, (x i).read r = packed (word i) (bad i))
    (bound : ∀ i, word i < B) :
    (format p x).bits r =
      ReplyCodec.join (p.width*p.count) (.single (status p.work bad)
        (p.call.output (p.value word)).encode) := by
  apply publish_eq _ _ _ word bad (p.value word) data (fun i _ ↦ bound i)
  intro D s y hy i hi
  have b := Format.total (p:=p) h i hi
  rw [Format.value]
  split
  · rename_i yes
    rw [Format.owner,ite_eq_left yes] at b
    exact hy _ b
  · rw [read_signed,hy _ b]

theorem success (n : ℕ) : status n (fun _ ↦ false) = 0 := by simp [status]

end SigabaNeo.Lattices.GPU.Runtime.Sample
