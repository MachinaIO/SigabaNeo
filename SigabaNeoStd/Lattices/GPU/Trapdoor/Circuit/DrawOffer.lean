import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Serial
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Offers
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Screening
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Batch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Recovery

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.StreamDraw
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled Compiled.Gadget Offers Screening

variable {C : Context} {r : C.Input} {p : Plan} {a : Draw p} {j : ℕ}

/-- Only the public digit index and modulus affect these coefficients. -/
def config (p : Plan) (i : ℕ) : Stage p := ⟨0,i,0,0,0⟩

def shape (p : Plan) (i : ℕ) : Gates.Shape :=
  let s := config p i
  .gadget s.divisor s.left s.right p.s.logG

abbrev Buffer (p : Plan) (C : Context) := Word C (64*p.limit)
def contents (p : Plan) (k : ℕ) (t : WordTape) :=
  Unsigned.pack p.limit (fun j ↦ BitVec.ofFin (t (p.localWord k j)))

abbrev Source (p : Plan) (C : Context) := Word C ((64+128)+64*p.limit)
def argument (a : Draw p) := (BitVec.ofNat 64 a.floor ++ BitVec.ofNat 128 a.rem) ++
  contents p a.state.row a.tape
def params (p : Plan) (x : Source p C) := Word.upper 192 (64*p.limit) x
def buffer (p : Plan) (x : Source p C) := Word.lower 192 (64*p.limit) x
def floor (p : Plan) (x : Source p C) := ofWord (Word.upper 64 128 (params p x))
def rest (p : Plan) (x : Source p C) := ofWord (Word.lower 64 128 (params p x))
def get (p : Plan) (x : Source p C) (j : ℕ) := block 64 (buffer p x) j

variable {x : Source p C}
theorem params_eq (h : a.Valid) (hx : x.bits r = argument a) :
    (floor p x).read r = a.floor ∧ (rest p x).read r = a.rem := by
  have hv := (Word.split_bits (m:=192) (n:=64*p.limit) hx).1
  obtain ⟨e,f⟩ := Word.split_bits (m:=64) (n:=128) hv
  exact ⟨Word.scalar e h.floor,Word.scalar f h.rem⟩

theorem get_eq (hx : x.bits r = argument a) (hj : j < p.limit) :
    ((get p x j).bits r).toNat = a.word j := by
  have hw := (Word.split_bits (m:=192) (n:=64*p.limit) hx).2
  rw [get,buffer,block_eq hw j hj];rfl

def offer (p : Plan) (i : ℕ) (x : Source p C) (j : ℕ) :=
  let e := if (config p i).step = 2 then get p x (j+1) else Word.constant 64 0
  issue (floor p x) (config p i).half (get p x j) e

theorem offer_eq (h : a.Valid) (hx : x.bits r = argument a) (hj : after a j ≤ p.limit) :
    (offer p a.state.i x j).bits r = code (a.offer j 0) := by
  have := pace a
  have idx : a.index j 0 = j := by rw [Draw.index,mul_zero,add_zero]
  have ok : a.fits j 0 := by rw [Draw.fits,idx];exact hj
  unfold after at hj
  rw [offer,issue_eq,(params_eq h hx).1,get_eq hx (by omega),Draw.offer,Draw.first,
    ite_eq_left ok,Draw.extra,ite_and,ite_eq_left ok,idx]
  by_cases e : a.pace = 2
  · have u : (config p a.state.i).step = 2 := e
    rw [ite_eq_left u,ite_eq_left e,get_eq hx (by omega)]
    rfl
  · have u : (config p a.state.i).step ≠ 2 := e
    rw [ite_eq_right u,ite_eq_right e,Word.bits_constant]
    rfl

def distance (p : Plan) (i : ℕ) (x : Source p C) (v : Ticket C) :=
  let delta := (((ofWord (value v)).add (lit (2^64))).sub (floor p x)).low 64
  delta.share (rest p x).wire fun z b ↦
    let u := ofWord z
    let d := (config p i).divisor
    let l := ((mulConst d u).add (lit (2^192))).sub (ofWord b)
    let m := (mulConst d (((lit (2^64)).sub u).clip 64)).add (ofWord b)
    (mux ((IntWire.const 0).lt (IntWire.signed 64 u)) l m).low 192

theorem distance_eq {v : Ticket C} (h : a.Valid) (hx : x.bits r = argument a)
    (hv : v.bits r = code (a.offer j 0)) :
    ((distance p a.state.i x v).bits r).toNat = a.distance j 0 := by
  obtain ⟨_,e,_⟩ := fields hv (a.bucket_le ..) (a.value_lt ..)
  obtain ⟨b,c⟩ := params_eq h hx
  unfold distance
  apply Gates.share_nat
  intro D s z t hz ht
  rw [bits_low,BitVec.toNat_ofNat,read_sub,read_add,read_lit,b,read_ofWord,e] at hz
  have ht' : (t.bits s).toNat = a.rem := ht.trans c
  simp only [bits_low,BitVec.toNat_ofNat,read_mux,IntWire.test_lt,IntWire.read_const,
    Scratch.signed_eq,read_clip,read_sub,read_add,read_lit,read_mulConst,read_ofWord,
    hz,ht',decide_eq_true_eq]
  rw [Draw.distance]
  change (if 0 < Lachesis.toInt 64 (a.delta j 0) then _ else _)%2^192 = _
  split <;> rfl

theorem fits (h : a.Valid) (j : ℕ) :
    Double.PTX.Fits ((shape p a.state.i).argument (a.distance j 0)) :=
  ⟨a.distance_lt ..,h.state.left_range,h.state.right_range,p.s.logG,
    h.state.plan.shape.exponent_bound,rfl⟩

def preview (p : Plan) (i : ℕ) (v : Ticket C) (d : Word C 192) :=
  fast ((shape p i).operands d) (group v) (top v)

theorem preview_eq {v : Ticket C} {d : Word C 192} (h : a.Valid)
    (hv : v.bits r = code (a.offer j 0)) (hd : (d.bits r).toNat = a.distance j 0) :
    (preview p a.state.i v d).bits r = Gates.Binary.code (a.quick j 0) := by
  obtain ⟨b,_,t⟩ := fields hv (a.bucket_le ..) (a.value_lt ..)
  have k : p.s.logG < 64 := h.state.plan.shape.exponent_bound.trans_lt (by decide)
  have l := h.state.left_range
  have u := h.state.right_range
  exact fast_eq (Gates.Shape.operands_eq hd (fits h j))
    (Double.PTX.gadget_eq (a.distance_lt j 0) l u k)
    (Screen.gadgetEnds k (a.distance_lt j 0) l u) b (a.bucket_le ..) t

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.StreamDraw
