import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Exponential

/-!
# Inputs of the directed comparison

White coordinates and the final correction use a 64-bit cast.
Gadget distances use the three-limb conversion before squaring.
The denominator factors are public and the distance is a wire.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates.Binary

open Double
open SigabaNeo.Fixed.Unsigned (Word Context U64)

set_option exponentiation.threshold 2400

variable {C : Context} {r : C.Input}

def fromWord (u : Bool) (v : U64 C) : Value C :=
  round u ((v.cat (.constant 1152 0)).slice 0 2304)

theorem fromWord_eq {v : U64 C} {n : ℕ} (h : (v.bits r).toNat = n) :
    Tracks r (fromWord false v, fromWord true v) (down n,up n) := by
  have hh : n < 2^64 := h ▸ (v.bits r).isLt
  have e : Exact r ((v.cat (.constant 1152 0)).slice 0 2304) n := by
    have hd : n * 2^1152 < 2^2304 := by
      exact (Nat.mul_lt_mul_of_pos_right hh (by positivity : 0 < 2^1152)).trans (by decide)
    rw [Exact, slice_nat, Word.bits_cat, BitVec.toNat_append_eq_mul_add, h, Word.bits_constant,
      BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero, pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt hd, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact ⟨round_eq false e (PTX.inRange_nat _ hh), round_eq true e (PTX.inRange_nat _ hh)⟩

def joined (n : ℕ) (u : Bool) (a b : Value C) : Value C :=
  let h := (a.slice 0 2304).shiftLeft (576+n)
  let l := (b.slice 0 2304).shiftLeft 576
  round u (h.add l)

private theorem displaced (v : Value C) (k : ℕ) (hk : k ≤ 704) :
    ((((v.slice 0 2304).shiftLeft k).bits r).toNat) = (v.bits r).toNat * 2^k := by
  have hv : (v.bits r).toNat < 2^1152 := (v.bits r).isLt
  have hl : (v.bits r).toNat * 2^k < 2^2304 := by
    refine (Nat.mul_lt_mul_of_pos_right hv (by positivity : 0 < 2^k)).trans ?_
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [shift_nat, slice_nat, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (hv.trans (by decide)),
    Nat.mod_eq_of_lt hl]

theorem joined_eq {n : ℕ} (hn : n ≤ 128) (u : Bool) {a b : Value C} {x y : ℝ} (ha : Has r a x) (hb : Has r b y)
    (hx : InRange (x*2^n+y)) :
    Has r (joined n u a b) (if u then up (x*2^n+y) else down (x*2^n+y)) := by
  apply round_eq _ _ hx
  have hu : (a.bits r).toNat * 2^(576+n) + (b.bits r).toNat * 2^576 < 2^2304 := by
    have := (a.bits r).isLt
    have := (b.bits r).isLt
    have := Nat.mul_le_mul_left (a.bits r).toNat (show 2^(576+n) ≤ 2^704 from
      Nat.pow_le_pow_right (by decide) (by omega))
    omega
  rw [Exact, Word.bits_add, BitVec.toNat_add, displaced _ _ (by omega), displaced _ _ (by decide),
    Nat.mod_eq_of_lt hu, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ha, hb,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, add_mul, mul_assoc, mul_assoc, mul_assoc,
    ← pow_add, ← pow_add, ← pow_add, show 576+(576+n) = n+1152 by omega]

def splitValue (u : Bool) (v : Word C 128) :=
  joined 64 u (fromWord u (v.slice 64 64)) (fromWord u (v.slice 0 64))

theorem splitValue_eq {v : Word C 128} {d : ℕ} (h : (v.bits r).toNat = d) :
    Tracks r (splitValue false v, splitValue true v) (Double.split down d,Double.split up d) := by
  have hd : d < 2^128 := h ▸ (v.bits r).isLt
  have e := PTX.split_inputs hd
  have hu : ((v.slice 64 64).bits r).toNat = d / 2^64 := by
    rw [slice_nat, h]
    exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hd)
  have hl : ((v.slice 0 64).bits r).toNat = d % 2^64 := by
    rw [slice_nat, h, pow_zero, Nat.div_one]
  exact ⟨joined_eq (n:=64) (by decide) false (fromWord_eq hu).1 (fromWord_eq hl).1 e.1,
    joined_eq (n:=64) (by decide) true (fromWord_eq hu).2 (fromWord_eq hl).2 e.2⟩

def tripleValue (u : Bool) (v : Word C 192) :=
  joined 128 u (fromWord u (v.slice 128 64)) (splitValue u (v.slice 0 128))

theorem tripleValue_eq {v : Word C 192} {d : ℕ} (h : (v.bits r).toNat = d) :
    Tracks r (tripleValue false v, tripleValue true v) (Double.triple down d,Double.triple up d) := by
  have hd : d < 2^192 := h ▸ (v.bits r).isLt
  have e := PTX.triple_inputs hd
  have hu : ((v.slice 128 64).bits r).toNat = d / 2^128 := by
    rw [slice_nat, h]
    exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hd)
  have hl : ((v.slice 0 128).bits r).toNat = d % 2^128 := by
    rw [slice_nat, h, pow_zero, Nat.div_one]
  exact ⟨joined_eq (n:=128) (by decide) false (fromWord_eq hu).1 (splitValue_eq hl).1 e.1,
    joined_eq (n:=128) (by decide) true (fromWord_eq hu).2 (splitValue_eq hl).2 e.2⟩

def scaledSquare (u : Bool) (k : ℕ) (a : Value C) :=
  a.share (.constant 0 0) fun x _ ↦ times u (x.slice k 1152) (x.slice k 1152)

theorem scaledSquare_eq {k : ℕ} (hk : k ≤ 64) {a : Pair C} {w : ℕ × ℕ} {x y : ℝ}
    (h : Tracks r a (x,y)) (p : PTX.Pair w (x,y)) (hl : PTX.Span 1 193 x)
    (hu : PTX.Span 1 193 y) :
    let l := x/2^k
    let u := y/2^k
    Tracks r (scaledSquare false k a.1,scaledSquare true k a.2) (down (l*l),up (u*u)) ∧
      PTX.Span 131 387 (down (l*l)) ∧ PTX.Span 131 387 (up (u*u)) := by
  have l := (PTX.shrink p.1 hl hk).2
  have u := (PTX.shrink p.2 hu hk).2
  refine ⟨⟨?_,?_⟩,(l.prod l).rnd.1,(u.prod u).rnd.2⟩
  · apply has_share
    intro D s v _ hv _
    have hs := shrink (h.1.copy hv) p.1 (hl.imp_right And.left) hk
    exact times_eq false hs hs ((l.prod l).range (by decide) (by decide))
  · apply has_share
    intro D s v _ hv _
    have hs := shrink (h.2.copy hv) p.2 (hu.imp_right And.left) hk
    exact times_eq true hs hs ((u.prod u).range (by decide) (by decide))

def white (v : U64 C) (k : ℕ) : Pair C :=
  (scaledSquare false k (fromWord false v),scaledSquare true k (fromWord true v))

def gadget (v : Word C 192) (a b k : ℕ) : Pair C :=
  let c := PTX.denominator a b
  (times false (scaledSquare false k (tripleValue false v)) (publicValue c.1),
   times true (scaledSquare true k (tripleValue true v)) (publicValue c.2))

theorem white_eq {v : U64 C} {d k : ℕ} (h : (v.bits r).toNat = d) (hk : k ≤ 64) :
    let t := (Argument.white d (2^k)).data
    Tracks r (white v k) (t.lo,t.hi) := by
  have hd : d < 2^64 := h ▸ (v.bits r).isLt
  simp only [Argument.data, bounds, Nat.cast_pow, Nat.cast_ofNat]
  have e := PTX.word_value hd
  exact (scaledSquare_eq hk (fromWord_eq h) (PTX.fromWord_eq hd) e.1 e.2).1

theorem gadget_eq {v : Word C 192} {d a b k : ℕ} (h : (v.bits r).toNat = d) (hk : k ≤ 64)
    (ha : 0 < a ∧ a < 2^128) (hb : 0 < b ∧ b < 2^128) :
    let t := (Argument.gadget d a b (2^k)).data
    Tracks r (gadget v a b k) (t.lo,t.hi) := by
  have hd : d < 2^192 := h ▸ (v.bits r).isLt
  have sp := PTX.Span.triple hd
  obtain ⟨hv,l,u⟩ := scaledSquare_eq hk (tripleValue_eq h) (PTX.tripleWord_eq hd) sp.1 sp.2
  obtain ⟨cw,p,q⟩ := PTX.denominator_eq ha hb
  have cp := publicValue_eq cw.1 (p.range (by decide) (by decide)) r
  have cq := publicValue_eq cw.2 (q.range (by decide) (by decide)) r
  simp only [Argument.data, bounds, Nat.cast_pow, Nat.cast_ofNat]
  exact ⟨times_eq false hv.1 cp ((l.prod p).range (by decide) (by decide)),
    times_eq true hv.2 cq ((u.prod q).range (by decide) (by decide))⟩

def endpoints (l h : Word C 256) : Pair C :=
  let a := fromWord false (l.slice 192 64)
  let b := fromWord true ((h.slice 192 64).add (.constant 64 1))
  (a.slice 32 1152,b.slice 32 1152)

theorem endpoints_eq {l h : Word C 256} {x : Decision.Bounds}
    (hl : (l.bits r).toNat = x.lo) (hh : (h.bits r).toNat = x.hi)
    (hu : x.hi / 2^192 + 1 < 2^64) :
    Tracks r (endpoints l h) ((Decision.data x).lo,(Decision.data x).hi) := by
  have hd : x.lo / 2^192 < 2^64 :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (hl ▸ (l.bits r).isLt)
  have ha : ((l.slice 192 64).bits r).toNat = x.lo / 2^192 := by
    rw [slice_nat, hl, Nat.mod_eq_of_lt hd]
  have hb : (((h.slice 192 64).add (.constant 64 1)).bits r).toNat = x.hi / 2^192 + 1 := by
    rw [Word.bits_add, BitVec.toNat_add, slice_nat, hh, Word.bits_constant, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : x.hi / 2^192 < 2^64), Nat.mod_eq_of_lt (by decide : 1 < 2^64),
      Nat.mod_eq_of_lt hu]
  exact ⟨shrink (fromWord_eq ha).1 (PTX.fromWord_eq hd).1
      ((PTX.word_value hd).1.imp_right And.left) (by decide),
    shrink (fromWord_eq hb).2 (PTX.fromWord_eq hu).2 ((PTX.word_value hu).2.imp_right And.left)
      (by decide)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Gates.Binary
