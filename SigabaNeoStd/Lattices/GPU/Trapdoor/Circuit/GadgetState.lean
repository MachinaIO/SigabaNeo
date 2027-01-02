import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.GadgetDigit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Modular
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetNext

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Columns
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled Compiled.Gadget StreamDraw
variable {C : Context} {r : C.Input} {p : Plan} {s : Stage p} {j : ℕ} {v : ℕ → ℕ}
  {t : WordTape} {x : U64 C} {z : Word C 128} {y : U64 C} {n : ℕ}

/-- The changing fields of a column. The digit index, powers, and scale are
public, so the compiler propagates them without arithmetic gates. -/
abbrev Values (p : Plan) (C : Context) := Word C (64*p.digits)
def encoded (p : Plan) (v : ℕ → ℕ) := Unsigned.pack p.digits (fun i ↦ BitVec.ofNat 64 (v i))
abbrev State (p : Plan) (C : Context) :=
  Word C ((64+(128+38))+(64*p.digits+64*p.limit))

def pack (p : Plan) (v : U64 C) (z : Word C 128) (j : Word C 38)
    (a : Values p C) (w : Buffer p C) : State p C :=
  (v.cat (z.cat j)).cat (a.cat w)

def state (s : Stage p) (j : ℕ) (v : ℕ → ℕ) (t : WordTape) :=
  (BitVec.ofNat 64 s.v ++ (BitVec.ofNat 128 s.height ++ BitVec.ofNat 38 j)) ++
    (encoded p v ++ contents p s.row t)

def header (p : Plan) (a : State p C) := Word.upper 230 (64*p.digits+64*p.limit) a
def current (p : Plan) (a : State p C) := Word.upper 64 166 (header p a)
def height (p : Plan) (a : State p C) := Word.upper 128 38 (Word.lower 64 166 (header p a))
def position (p : Plan) (a : State p C) := Word.lower 128 38 (Word.lower 64 166 (header p a))
def payload (p : Plan) (a : State p C) := Word.lower 230 (64*p.digits+64*p.limit) a
def values (p : Plan) (a : State p C) := Word.upper (64*p.digits) (64*p.limit) (payload p a)
def coins (p : Plan) (a : State p C) := Word.lower (64*p.digits) (64*p.limit) (payload p a)

theorem unpack {a : State p C} (ha : a.bits r = state s j v t) :
    (current p a).bits r = BitVec.ofNat 64 s.v ∧
    (height p a).bits r = BitVec.ofNat 128 s.height ∧
    (position p a).bits r = BitVec.ofNat 38 j ∧
    (values p a).bits r = encoded p v ∧
    (coins p a).bits r = contents p s.row t := by
  obtain ⟨b,c⟩ := Word.split_bits (m:=230) (n:=64*p.digits+64*p.limit) ha
  obtain ⟨d,e⟩ := Word.split_bits (m:=64) (n:=166) b
  obtain ⟨f,g⟩ := Word.split_bits (m:=128) (n:=38) e
  exact ⟨d,f,g,Word.split_bits (m:=64*p.digits) (n:=64*p.limit) c⟩

def bounded (p : Plan) (w : ℕ) (a : NatWire C) :=
  let y := IntWire.signed w a
  ((y.lt (.const (-(p.radius:ℤ)))).or ((IntWire.const p.radius).lt y)).inv

theorem bounded_eq (p : Plan) (w : ℕ) (a : NatWire C) (r : C.Input) :
    (bounded p w a).test r = true ↔
    -(p.radius:ℤ) ≤ Lachesis.toInt w (a.read r) ∧ Lachesis.toInt w (a.read r) ≤ p.radius := by
  simp only [bounded,Flag.test_inv,Flag.test_or,IntWire.test_lt,Scratch.signed_eq,
    IntWire.read_const,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not,not_lt]

def allowed (p : Plan) (i : ℕ) (y : U64 C) :=
  if i ≤ p.extras then Flag.lit true else bounded p 64 (ofWord y)

theorem allowed_eq (s : Stage p) (hy : (y.bits r).toNat = n) :
    (allowed p s.i y).test r = true ↔ s.allowed n := by
  rw [allowed,Stage.allowed]
  split
  · simp [*]
  · rw [bounded_eq,read_ofWord,hy,or_iff_right ‹_›]

def adjusted (p : Plan) (scale : ℕ) (x y : U64 C) :=
  let a := ofWord y
  let m := mux (a.lt (lit (2^63))) a ((lit (2^64)).sub a)
  let d := (m.mul (lit scale)).rem p.prime
  ofWord (x.shareThree y (d.low 64) fun v w u ↦
    let sign := (IntWire.signed 64 (ofWord w)).lt (.const 0)
    (mux sign (Modular.add64 (ofWord v) (ofWord u) p.prime)
      (Modular.subWord (2^64) p.prime (ofWord v) (ofWord u))).low 64)

theorem adjusted_eq (h : s.Valid) (hx : (ofWord x).read r = s.v) (hy : (y.bits r).toNat = n) :
    (adjusted p s.scale x y).read r = s.adjusted n := by
  have hd := (h.correction n).trans h.plan.prime.2
  rw [adjusted,read_ofWord]
  have e : (BitVec.ofNat 64 (s.adjusted n)).toNat = s.adjusted n :=
    Nat.mod_eq_of_lt (s.adjusted_lt n)
  apply Eq.trans _ e
  apply congrArg BitVec.toNat
  apply Word.shareThree_eq
  intro D d v w u hv hw hu
  simp only [bits_low,read_rem,read_mul,read_mux,test_lt,read_lit,read_sub,read_ofWord,
    hy,decide_eq_true_eq] at hu
  have du : (ofWord u).read d = s.correction n := Word.scalar hu hd
  have vx : (ofWord v).read d = s.v := by rw [read_ofWord,hv];exact hx
  rw [bits_low,read_mux,IntWire.test_lt,Scratch.signed_eq,IntWire.read_const,
    Modular.add64_eq,Modular.subWord_eq,vx,du,read_ofWord,hw,hy]
  simp only [decide_eq_true_eq]
  rfl

def product (y : U64 C) (w : ℕ) :=
  ((((IntWire.signed 64 (ofWord y)).unsigned 128).mul (lit w)).clip 128)

theorem product_eq (hy : (y.bits r).toNat = n) (w : ℕ) :
    (product y w).read r = Stage.product n w := by
  rw [product,read_clip,read_mul,IntWire.read_unsigned,Scratch.signed_eq,read_ofWord,hy,read_lit]
  rfl

def carry (p : Plan) (i scale : ℕ) (x y : U64 C) :=
  if i < p.extras then (adjusted p scale x y).low 64 else x

def lift (p : Plan) (i : ℕ) (x y : U64 C) (z : Word C 128) :=
  if i < p.extras then z
  else if i = p.extras then ((product y p.prime).add (ofWord x)).low 128
  else (((ofWord z).add (lit (2^128))).sub (product y (config p i).weight)).low 128

def scaleAfter (p : Plan) (i scale : ℕ) :=
  if i < p.extras then scale*p.s.base%p.prime else scale

theorem carry_eq (hx : x.bits r = BitVec.ofNat 64 s.v) (h : s.Valid)
    (hy : (y.bits r).toNat = n) :
    (carry p s.i s.scale x y).bits r = BitVec.ofNat 64 (s.next n).v := by
  rw [carry,Stage.next]
  split
  · rw [bits_low,adjusted_eq h (Word.scalar hx h.v) hy]
  · split <;> exact hx

theorem lift_eq (hx : x.bits r = BitVec.ofNat 64 s.v) (hz : z.bits r = BitVec.ofNat 128 s.height)
    (h : s.Valid) (hy : (y.bits r).toNat = n) :
    (lift p s.i x y z).bits r = BitVec.ofNat 128 (s.next n).height := by
  have mod (x : ℕ) : BitVec.ofNat 128 (x%2^128) = BitVec.ofNat 128 x := by
    apply BitVec.eq_of_toNat_eq; simp
  simp only [lift,Stage.next]
  split_ifs
  · exact hz
  · rw [bits_low,read_add,product_eq hy,Word.scalar hx h.v,mod]
  · rw [bits_low,read_sub,read_add,read_lit,product_eq hy,Word.scalar hz h.height,mod]
    rfl

theorem scale_eq (s : Stage p) (n : ℕ) :
    scaleAfter p s.i s.scale = (s.next n).scale := by
  unfold Stage.next scaleAfter
  split_ifs <;> rfl

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Columns
