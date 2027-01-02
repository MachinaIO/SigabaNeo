import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Assess
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Pass
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterInputs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveCoin

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Screening
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled Gates Double Geometric
variable {C : Context} {r : C.Input} {i l h x k : ℕ} {p : PrefixBits}
  {q : Option Bool} {z : Word C 2} {v : Word C 192} {b : U64 C} {t : Word C 26}

private theorem unique {w : ℕ} {a b : ℝ} (ha : Represents false w a)
    (hb : Represents false w b) : a = b := by
  obtain ⟨s,e,f,rfl⟩ := ha
  obtain ⟨s',e',g,rfl⟩ := hb
  rw [f] at g
  cases g
  rfl

def fast (a : Binary.Pair C) (b : U64 C) (t : Word C 26) : Word C 2 :=
  Word.choose (b.lt (.constant 64 16)) (Binary.compare a b t) (.constant 2 0)

theorem fast_eq {a : Binary.Pair C} {lo hi : ℝ}
    (hp : Binary.Tracks r a (lo,hi)) (hw : Double.PTX.Pair (l,h) (lo,hi))
    (he : Screen.Endpoints l h)
    (hb : (b.bits r).toNat = i) (hi' : i ≤ 16) (ht : (t.bits r).toNat = p.val) :
    (fast a b t).bits r = Binary.code (Double.PTX.test l h i p) := by
  obtain ⟨x,y,u,sx,sy⟩ := he
  have ex : lo = x := unique hw.1 u.1
  have ey : hi = y := unique hw.2 u.2
  subst x y
  rw [fast,Word.bits_choose,Word.test_lt,hb,Word.bits_constant]
  change (if decide (i < 16) then _ else _) = _
  rcases hi'.eq_or_lt with rfl|lt
  · rw [ite_eq_right (by decide),Double.PTX.test,ite_eq_left (.inl rfl),Word.bits_constant]
    rfl
  · rw [ite_eq_left (decide_eq_true lt),Binary.compare_eq hp sx sy hb lt ht,
      Double.PTX.test_eq hw sx sy hi' p]

def tie (z : Word C 2) := z.eq (.constant 2 2)
def refused (z : Word C 2) := z.eq (.constant 2 0)
def choose (z : Word C 2) (f : Flag C) : Flag C :=
  (z.eq (.constant 2 1)).or ((tie z).and f)

theorem tie_eq (hz : z.bits r = Binary.code q) : (tie z).test r = q.isNone := by
  rw [tie,Word.test_eq,hz,Word.bits_constant]
  cases q with
  | none => rfl
  | some b => cases b <;> rfl

theorem refused_eq (hz : z.bits r = Binary.code q) :
    (refused z).test r = decide (q = some false) := by
  rw [refused,Word.test_eq,hz,Word.bits_constant]
  cases q with
  | none => rfl
  | some b => cases b <;> rfl

theorem choose_eq (hz : z.bits r = Binary.code q) {f : Flag C} {c : Bool}
    (hc : q.isNone = true → f.test r = c) : (choose z f).test r = q.getD c := by
  rw [choose,Flag.test_or,Flag.test_and,tie_eq hz,Word.test_eq,hz,Word.bits_constant]
  cases q with
  | none => rw [hc rfl]; rfl
  | some b => cases b <;> rfl

theorem full {i : ℕ} (h : Double.PTX.test l h i p = none) : i ≠ 16 := by
  rintro rfl
  simp [Double.PTX.test] at h

theorem den {a : Argument} (hf : Double.PTX.Fits a) :
    0 < a.denominator ∧ a.denominator ≤ 2^326 := by
  cases a with
  | white d w =>
    obtain ⟨_,j,hj,rfl⟩ := hf
    rw [Argument.denominator,← pow_add]
    exact ⟨Nat.two_pow_pos _,Nat.pow_le_pow_right (by decide) (by omega)⟩
  | gadget d a b w =>
    obtain ⟨_,⟨al,au⟩,⟨bl,bu⟩,j,hj,rfl⟩ := hf
    rw [Argument.denominator,← pow_add]
    refine ⟨by positivity,?_⟩
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul au.le bu.le)).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The remaining 166 bits come from three successive tape words. -/
def coin (p : Word C 26) (a b d : NatWire C) :=
  ((((ofWord p).shl 166).add ((a.shr 26).shl 128)).add (b.shl 64)).add d

theorem coin_eq (a b d : NatWire C) (ht : (t.bits r).toNat = p.val) :
    (coin t a b d).read r = Resolve.Coin.value p.val (a.read r) (b.read r) (d.read r) := by
  simp only [coin,read_add,read_shl,read_shr,read_ofWord,ht,Resolve.Coin.value]

def exactTest (e : Gates.Shape) (v : Word C 192) (b : U64 C) (t : Word C 26)
    (a c d : NatWire C) : Flag C :=
  (coin t a c d).lt (ofWord (e.exactCut v b))

theorem exactTest_eq {e : Gates.Shape}
    (hv : (v.bits r).toNat = x) (hb : (b.bits r).toNat = i) (hi : i < 16)
    (ht : (t.bits r).toNat = p.val) (hf : Double.PTX.Fits (e.argument x))
    (a c d : NatWire C) :
    (exactTest e v b t a c d).test r =
      decide (Resolve.Coin.value p.val (a.read r) (c.read r) (d.read r) <
        Geometric.resolve (e.argument x) i) := by
  rw [exactTest,test_lt,coin_eq a c d ht,read_ofWord,Gates.Shape.exactCut_eq hv hb hi (den hf)]

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Screening
