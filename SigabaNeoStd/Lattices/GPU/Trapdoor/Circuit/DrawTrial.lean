import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.DrawOffer

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.StreamDraw
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled Compiled.Gadget Offers Screening
set_option exponentiation.threshold 1024

variable {C : Context} {r : C.Input} {p : Plan} {a : Draw p} {j : ℕ}
  {x : Source p C} {v : Ticket C} {d : Word C 192} {z : Word C 2}

private theorem threshold (a : Draw p) (j : ℕ) :
    Geometric.resolve ((shape p a.state.i).argument (a.distance j 0)) (a.offer j 0).b =
      (a.test j 0).threshold := by
  have sq : a.distance j 0 * a.distance j 0 < 2^384 := by
    have e := Nat.mul_lt_mul_of_lt_of_lt (a.distance_lt j 0) (a.distance_lt j 0)
    exact e
  simp only [shape,Gates.Shape.argument,Geometric.resolve,Argument.numerator,
    Nat.mod_eq_of_lt sq,Argument.denominator,Draw.test,Resolve.Test.threshold,
    Resolve.Test.ratio,two_mul,pow_add]
  rw [Nat.mul_comm ((config p a.state.i).left * (config p a.state.i).right)]
  rfl

def decideTie (p : Plan) (i : ℕ) (x : Source p C) (j : ℕ) (v : Ticket C)
    (d : Word C 192) :=
  let u := j+(config p i).step
  if u+3 ≤ p.limit then
    exactTest (shape p i) d (group v) (top v)
      (ofWord (get p x (u+0))) (ofWord (get p x (u+1))) (ofWord (get p x (u+2)))
  else Flag.lit false

private theorem tie_test (h : a.Valid) (hx : x.bits r = argument a)
    (hv : v.bits r = code (a.offer j 0)) (hd : (d.bits r).toNat = a.distance j 0)
    (ht : (a.quick j 0).isNone = true) (room : nextPos a j ≤ p.limit) :
    (decideTie p a.state.i x j v d).test r = resolve a j := by
  have hi : (a.offer j 0).b < 16 :=
    lt_of_le_of_ne (a.bucket_le ..) (full (Option.isNone_iff_eq_none.mp ht))
  rw [nextPos,ite_eq_left ht] at room
  obtain ⟨b,_,t⟩ := fields hv (a.bucket_le ..) (a.value_lt ..)
  have e : j+(config p a.state.i).step = after a j := rfl
  rw [decideTie,e,ite_eq_left room,exactTest_eq hd b hi t (fits h j),threshold]
  simp only [read_ofWord,get_eq (j:=after a j+0) hx (by omega),
    get_eq (j:=after a j+1) hx (by omega),get_eq (j:=after a j+2) hx (by omega)]
  rfl

/-- A step records the next cursor whether the candidate was accepted or not.
A tie without enough words moves past the end with the success bit clear. -/
abbrev Reply (C : Context) := Word C (1+(64+38))
def reply (yes : Flag C) (v : U64 C) (u : NatWire C) : Reply C :=
  ((NatWire.bit yes).low 1).cat (v.cat (u.low 38))

def record (b : Bool) (v j : ℕ) := BitVec.ofNat 1 b.toNat ++
  (BitVec.ofNat 64 v ++ BitVec.ofNat 38 j)

def packStep (a : Draw p) (j : ℕ) :=
  record (if nextPos a j ≤ p.limit then keep a j else false) (a.offer j 0).value (nextPos a j)

def conclude (p : Plan) (i : ℕ) (j : ℕ) (x : Source p C) (v : Ticket C)
    (d : Word C 192) (z : Word C 2) : Reply C :=
  let u := j+(config p i).step
  let endPos := mux (tie z) (lit (u+3)) (lit u)
  let accept := Screening.choose z (decideTie p i x j v d)
  reply ((endPos.lt (lit (p.limit+1))).and accept) (value v) endPos

theorem conclude_eq (h : a.Valid) (hx : x.bits r = argument a)
    (hv : v.bits r = code (a.offer j 0)) (hd : (d.bits r).toNat = a.distance j 0)
    (hz : z.bits r = Gates.Binary.code (a.quick j 0)) :
    (conclude p a.state.i j x v d z).bits r = packStep a j := by
  obtain ⟨_,f,_⟩ := fields hv (a.bucket_le ..) (a.value_lt ..)
  have e : (value v).bits r = BitVec.ofNat 64 (a.offer j 0).value := by
    simp [← f]
  have g : (mux (tie z) (lit (j+(config p a.state.i).step+3))
      (lit (j+(config p a.state.i).step))).read r = nextPos a j := by
    rw [read_mux,tie_eq hz,read_lit,read_lit];rfl
  rw [conclude,reply,Word.bits_cat,Word.bits_cat,bits_low,bits_low,read_bit,
    Flag.test_and,test_lt,g,read_lit,e,packStep,record]
  by_cases room : nextPos a j ≤ p.limit
  · rw [choose_eq hz (fun ht ↦ tie_test h hx hv hd ht room),ite_eq_left room,
      decide_eq_true (Nat.lt_succ_of_le room),Bool.true_and]
    rfl
  · rw [ite_eq_right room,decide_eq_false (show ¬nextPos a j < p.limit+1 by omega),
      Bool.false_and]

def step (p : Plan) (i : ℕ) (x : Source p C) (j : ℕ) : Reply C :=
  x.share (offer p i x j) fun b t ↦
    b.shareThree t (distance p i b t) fun u v d ↦
      (u.cat v).shareThree d (preview p i v d) fun y w z ↦
        conclude p i j (Word.upper _ 95 y) (Word.lower _ 95 y) w z

theorem step_eq (h : a.Valid) (hx : x.bits r = argument a) (hj : after a j ≤ p.limit) :
    (step p a.state.i x j).bits r = packStep a j := by
  unfold step
  apply Word.share_eq
  intro D s b t hb ht
  rw [hx] at hb
  rw [offer_eq h hx hj] at ht
  apply Word.shareThree_eq
  intro E e u v d hu hv hd
  rw [hb] at hu
  rw [ht] at hv
  have hd' : (d.bits e).toNat = a.distance j 0 := by rw [hd,distance_eq h hb ht]
  apply Word.shareThree_eq
  intro F f y w z hy hw hz
  rw [Word.bits_cat,hu,hv] at hy
  obtain ⟨m,n⟩ := Word.split_bits (m:=192+64*p.limit) (n:=95) hy
  rw [preview_eq h hv hd'] at hz
  exact conclude_eq h m n (by rw [hw,hd']) hz

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.StreamDraw
