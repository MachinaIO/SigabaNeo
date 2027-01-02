import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.WhiteTicket
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Routing
import SigabaNeoStd.Lattices.GPU.Runtime.Network

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.WhiteNoise
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled Compiled.White Compiled.Ballot Offers Screening Routing
variable {C : Context} {r : C.Input} {p : Plan} {a : Round p} {i : ℕ}
  {w : Buffer p C} {cards : ℕ → Card C} {used : NatWire C}

def Supplied (r : C.Input) (cards : ℕ → Card C) (a : Round p) :=
  ∀ i < 32, (cards i).bits r = cardCode a i

theorem Supplied.ticket (hc : Supplied r cards a) (hi : i < 32) :
    (ticket (cards i)).bits r = code (a.offer i) :=
  (Word.split_bits (m:=95) (n:=2) (hc i hi)).1

theorem Supplied.early (hc : Supplied r cards a) (hi : i < 32) :
    (early (cards i)).bits r = Gates.Binary.code (a.quick i) :=
  (Word.split_bits (m:=95) (n:=2) (hc i hi)).2

def pending (cards : ℕ → Card C) (i : ℕ) := tie (early (cards i))
def cursor (cards : ℕ → Card C) (used : NatWire C) (i : ℕ) :=
  used.add (prefixCount (pending cards) i)

theorem cursor_eq (hc : Supplied r cards a) (hu : used.read r = a.used) (hi : i ≤ 32) :
    (cursor cards used i).read r = a.used+rank a.ties i := by
  rw [cursor,read_add,hu,prefixCount_eq (g:=a.ties) (n:=32) _ hi]
  exact fun j hj ↦ tie_eq (hc.early hj)

/-- Address the suffix pool only. Its size is the public tie budget. -/
def fetch (p : Plan) (w : Buffer p C) (k : NatWire C) (j : ℕ) :=
  Runtime.Network.gather p.s.sampling.whiteTies 64 k fun u ↦
    ofWord (bank p w (3*u+p.reserve+j))

theorem fetch_eq (hw : w.bits r = contents p a.row a.tape) (hc : Supplied r cards a)
    (hu : used.read r = a.used) (hi : i < 32) (ht : a.ties i = true)
    (hs : a.spent ≤ p.s.sampling.whiteTies) (j : ℕ) (hj : j < 3) :
    (fetch p w (cursor cards used i) j).read r = a.coin i j := by
  have h := rank_lt_rank ht hi
  have room : a.used+rank a.ties i < p.s.sampling.whiteTies :=
    lt_of_lt_of_le (Nat.add_lt_add_left h _) hs
  have bound : a.suffix i+j < p.start a.row+p.s.warpWords := by
    rw [p.rowSize,Round.suffix]
    omega
  have lower : p.start a.row ≤ a.suffix i+j := by rw [Round.suffix]; omega
  have sub : 3*(a.used+rank a.ties i)+p.reserve+j = a.suffix i+j-p.start a.row := by
    rw [Round.suffix]; omega
  rw [fetch,Runtime.Network.read_gather,cursor_eq hc hu hi.le,ite_eq_left room,
    read_ofWord,sub,access (a:=a) hw lower bound,Nat.mod_eq_of_lt (Fin.isLt _)]
  rfl

def vote (p : Plan) (w : Buffer p C) (cards : ℕ → Card C) (used : NatWire C) (i : ℕ) :=
  let v := ticket (cards i)
  let more := fetch p w (cursor cards used i)
  Screening.choose (early (cards i))
    (exactTest (.white p.exponent) (magnitude (value v)) (group v) (top v)
      (more 0) (more 1) (more 2))

theorem vote_eq (h : p.s.Valid) (hw : w.bits r = contents p a.row a.tape)
    (hc : Supplied r cards a) (hu : used.read r = a.used)
    (hs : a.spent ≤ p.s.sampling.whiteTies) (hi : i < 32) :
    (vote p w cards used i).test r = a.accept i := by
  apply choose_eq (hc.early hi)
  intro ht
  have hb : (a.offer i).b < 16 := by
    refine lt_of_le_of_ne (bound a i) ?_
    have hq : a.quick i = none := Option.isNone_iff_eq_none.mp ht
    exact full hq
  obtain ⟨bg,v,t⟩ := fields (hc.ticket hi) (bound a i) (a.value_lt i)
  rw [exactTest_eq (magnitude_eq v) bg hb t (fits h a i),
    fetch_eq hw hc hu hi ht hs 0 (by decide),fetch_eq hw hc hu hi ht hs 1 (by decide),
    fetch_eq hw hc hu hi ht hs 2 (by decide)]
  simp only [Gates.Shape.argument,Round.exactTest,Round.distance,p.sigma_eq]
  rfl

/-- Each ballot carries the candidate to its new output position.
The expensive test is shared before the ranks are computed. -/
def ballot (p : Plan) (w : Buffer p C) (cards : ℕ → Card C) (used : NatWire C) (i : ℕ) :=
  ((bit (vote p w cards used i)).low 1).cat (value (ticket (cards i)))

def ballotCode (a : Round p) (i : ℕ) :=
  BitVec.ofNat 1 (a.accept i).toNat ++ BitVec.ofNat 64 (a.offer i).value

theorem ballot_eq (h : p.s.Valid) (hw : w.bits r = contents p a.row a.tape)
    (hc : Supplied r cards a) (hu : used.read r = a.used)
    (hs : a.spent ≤ p.s.sampling.whiteTies) (hi : i < 32) :
    (ballot p w cards used i).bits r = ballotCode a i := by
  rw [ballot,Word.bits_cat,bits_low,read_bit,vote_eq h hw hc hu hs hi,ballotCode]
  have f := (fields (hc.ticket hi) (bound a i) (a.value_lt i)).2.1
  have e : (value (ticket (cards i))).bits r = BitVec.ofNat 64 (a.offer i).value := by
    apply BitVec.eq_of_toNat_eq
    rw [f,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (a.value_lt i)]
  rw [e]

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.WhiteNoise
