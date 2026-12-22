import ExpLUT.InitRingMath

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def signedWord (v : Nat) : Int := if v < 2^63 then v else (v : Int) - B

theorem residue_as_int (v q : Nat) (hv : v < B) :
    Codegen.residue v q = (signedWord v % (q : Int)).toNat := by
  unfold Codegen.residue Codegen.mag signedWord
  by_cases h : v < 2^63
  · simp only [h,show ¬2^63 ≤ v by omega,ite_true,false_and,ite_false,← Int.natCast_emod,Int.toNat_natCast]
  have neg : (v : Int) - B = -((B-v : Nat) : Int) := by omega
  simp only [h,ite_false,neg,Int.neg_emod,Int.natCast_dvd_natCast,← Int.natCast_emod,
    Nat.dvd_iff_mod_eq_zero, Int.natAbs_natCast]
  split_ifs <;> omega

theorem signed_match {v : T} {e : Env} {a : Tables} {l t : Nat}
    (h : Encoded l e.z.words a) (ht : t < 2*l) (hv : T.val e v < B) :
    Matches e a t (Codegen.signed v (Codegen.q t))
      ((signedWord (T.val e v) % (a.q t : Int)).toNat) := by
  have mod : T.val e (Codegen.q t) = a.q t := h.modulus _ ht
  have hp := h.size _ ht
  rw [← residue_as_int _ _ hv]
  constructor
  · rw [Codegen.signed_val e _ _ hv (by omega) (by omega),mod]
  unfold Codegen.residue
  have := Nat.mod_lt (Codegen.mag (T.val e v)) hp.1
  dsimp only; split <;> omega

def PolyAt (a : Tables) (w : Words) (b : Bank) (base n : Nat) (p : Poly Nat) :=
  ∀ t < n, ∀ j < 16, w b (base + Layout.index t j) % B = p t j ∧ p t j < a.q t

theorem PolyAt.load {a : Tables} {e : Env} {b : Bank} {base n : Nat} {p : Poly Nat}
    (h : PolyAt a e.z.words b base n p) :
    PolyAgree (Matches e a) n (Codegen.load b base) p := by
  intro t ht j hj
  simp only [Codegen.load,memo_eq]
  exact h t ht j hj

structure Raw where
  anchor : Nat → Poly Nat
  left : Nat → Poly Nat
  trap : Nat → Nat → Nat → Int

def Tables.aux (a : Tables) (l : Nat) := ((List.range l).map fun j => a.q (l+j)).prod

def injection (l : Nat) (a : Tables) : Poly Nat :=
  memo 0 fun t => memo 0 fun j => if t < l ∧ j = 0 then a.aux l % a.q t else 0

def gadget (k : Nat) : Poly Nat :=
  memo 0 fun t => memo 0 fun j => if k/3 = t ∧ j = 0 then 2^(10*(k%3)) else 0

def Raw.data (r : Raw) (l : Nat) (a : Tables) : SetupData Nat where
  anchor := r.anchor
  left := r.left
  trap i k := memo 0 fun t => memo 0 fun j => (r.trap i k j % (a.q t : Int)).toNat
  gadget := gadget
  p := injection l a

/-- Only input words are constrained. No restriction is made on the
unused upper halves of left columns, or on the size of a trapdoor entry
beyond its two's complement representation. -/
structure Inputs (l m : Nat) (w : Words) (a : Tables) (r : Raw) : Prop extends Encoded l w a where
  anchor : ∀ i < m+3*l, PolyAt a w .pk (i*Layout.poly l) (2*l) (r.anchor i)
  left : ∀ i < m, PolyAt a w .fourth (i*Layout.poly l) l (r.left i)
  trap : ∀ i < m, ∀ k < 3*l, ∀ j < 16,
    signedWord (w .third (Layout.trap l i k j) % B) = r.trap i k j
  gadgetAt : ∀ k < 3*l, PolyAt a w .cfg (Layout.gadget l k) l (gadget k)
  injAt : PolyAt a w .cfg (Layout.p l) (2*l) (injection l a)

theorem Inputs.match_data {l m : Nat} {e : Env} {a : Tables} {r : Raw}
    (h : Inputs l m e.z.words a r) :
    DataMatch (Matches e a) l m (Codegen.data l) (r.data l a) where
  anchor i hi := (h.anchor i hi).load
  left i hi := (h.left i hi).load
  trap i hi k hk := by
    intro t ht j hj
    simp only [Codegen.data,Raw.data,memo_eq,← h.trap i hi k hk j hj]
    exact signed_match (e := e) (v := .cell .third (Layout.trap l i k j))
      h.toEncoded (by omega) (Nat.mod_lt _ (by decide))
  gadget k hk := (h.gadgetAt k hk).load
  p := h.injAt.load

def expected (l m : Nat) (a : Tables) (r : Raw) (i : Nat) :=
  (r.data l a).setup a.modular l m i

theorem Inputs.transfer {l m : Nat} {e : Env} {a : Tables} {r : Raw} {i : Nat}
    (h : Inputs l m e.z.words a r) (hi : i < m+3*l) :
    PolyAgree (Matches e a) (2*l) ((Codegen.data l).setup (Codegen.ops l) l m i)
      (expected l m a r i) :=
  h.toEncoded.hom.setup h.match_data hi
end ExpLUT.InitPTX.Ring
