import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.DecisionSum
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Screening

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Judge
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled Compiled.Sum Gates Double
variable {C : Context} {r : C.Input} (p : Decide.Plan)

def low (x : NatWire C) := (x.shr (32*p.skip+p.bits)).clip 256
def lower (x : NatWire C) := (low p x).sub (lit 256)
def upper (x y : NatWire C) := (((low p x).add y).add (lit 256)).clip 256

@[simp] theorem low_eq (x : NatWire C) (r : C.Input) :
    (low p x).read r = p.low (x.read r) := by rw [low,read_clip,read_shr]; rfl

@[simp] theorem lower_eq (x : NatWire C) (r : C.Input) :
    (lower p x).read r = p.lower (x.read r) := by rw [lower,read_sub,low_eq,read_lit]; rfl

@[simp] theorem upper_eq (x y : NatWire C) (r : C.Input) :
    (upper p x y).read r = p.hiBound (x.read r) (y.read r) := by
  rw [upper,read_clip,read_add,read_add,low_eq,read_lit]; rfl

def cap (a : Ram C) (x : NatWire C) :=
  let b := a.word 7 p.s.bound 8
  if p.mode = .first then (low p x).mul ((b.shl 1).clip 64)
  else (natural a p.baseTail 8).mul b

theorem cap_eq (a : Ram C) (x : NatWire C) (r : C.Input) :
    (cap p a x).read r = p.cap (Sample.inputs p (a.read r)) (x.read r) := by
  rw [cap,Decide.Plan.cap]
  cases p.mode <;> simp [Decide.Mode.atSite,Sample.inputs,mul_comm _ (2:ℕ)]

def roundUp (x : NatWire C) (k : ℕ) :=
  x.share (lit 0) fun y z ↦
    (y.shr k).add (mux ((y.clip k).eq z) (lit 0) (lit 1))

theorem roundUp_eq (x : NatWire C) (k : ℕ) (r : C.Input) :
    (roundUp x k).read r = Decide.Round.ceil (x.read r) k := by
  apply read_share
  intro D s y z hy hz
  simp only [read_add,read_shr,read_mux,test_eq,read_clip,hy,hz,read_lit,decide_eq_true_eq,
    Decide.Round.ceil]

def tail (a : Ram C) (x : NatWire C) := (roundUp (cap p a x) p.s.gap).low 256

theorem tail_eq (a : Ram C) (x : NatWire C) (r : C.Input) :
    ((tail p a x).bits r).toNat = p.tail (Sample.inputs p (a.read r)) (x.read r) := by
  rw [tail,bits_low,BitVec.toNat_ofNat,roundUp_eq,cap_eq]; rfl

def top (a : Ram C) := (a.raw p.coinSlot (p.coinStart+8*0) 8).slice 38 26

theorem top_eq (a : Ram C) (r : C.Input) :
    ((top p a).bits r).toNat = (Sample.inputs p (a.read r)).prefix.val := by
  rw [top,Gates.slice_nat,Ram.raw_eq]; rfl

/-- The upward-rounded endpoint may wrap to zero. This circuit and its
proof include that case, even for a corrupted comparison buffer. -/
def endpoints (l h : U64 C) : Binary.Pair C :=
  ((Binary.fromWord false l).slice 32 1152,(Binary.fromWord true h).slice 32 1152)

theorem check_eq {l h : U64 C} {v : Word C 26} {x y : ℕ} {t : PrefixBits}
    (hl : (l.bits r).toNat = x) (hh : (h.bits r).toNat = y) (ht : (v.bits r).toNat = t.val) :
    (Screening.fast (endpoints l h) (.constant 64 0) v).bits r =
      Binary.code (Double.PTX.test (Double.PTX.shr (Double.PTX.fromWord .rm x) 32)
        (Double.PTX.shr (Double.PTX.fromWord .rp y) 32) 0 t) := by
  have a : x < 2^64 := hl ▸ (l.bits r).isLt
  have b : y < 2^64 := hh ▸ (h.bits r).isLt
  have wa := (Double.PTX.fromWord_eq a).1
  have wb := (Double.PTX.fromWord_eq b).2
  have sa := (Double.PTX.word_value a).1
  have sb := (Double.PTX.word_value b).2
  refine Screening.fast_eq (lo:=down x / 2^32) (hi:=up y / 2^32) ?_
    ⟨(Double.PTX.shrink wa sa (by decide)).1,(Double.PTX.shrink wb sb (by decide)).1⟩
    (Screen.decisionEnds a b) (by rw [Word.bits_constant]; rfl) (by decide) ht
  exact ⟨Binary.shrink (Binary.fromWord_eq hl).1 wa (sa.imp_right And.left) (by decide),
    Binary.shrink (Binary.fromWord_eq hh).2 wb (sb.imp_right And.left) (by decide)⟩

def quick (a : Ram C) (x y : NatWire C) :=
  let l := ((lower p x).shr 192).low 64
  let h := ((((upper p x y).shr 192).clip 64).add (lit 1)).low 64
  Screening.fast (endpoints l h) (.constant 64 0) (top p a)

theorem quick_eq (a : Ram C) (x y : NatWire C) (r : C.Input) :
    (quick p a x y).bits r = Binary.code
      (p.quick (Sample.inputs p (a.read r)) (x.read r) (y.read r)) := by
  apply check_eq _ _ (top_eq p a r)
  · rw [bits_low,BitVec.toNat_ofNat,read_shr,lower_eq]; rfl
  · rw [bits_low,BitVec.toNat_ofNat,read_add,read_clip,read_shr,upper_eq,read_lit]; rfl

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Judge
