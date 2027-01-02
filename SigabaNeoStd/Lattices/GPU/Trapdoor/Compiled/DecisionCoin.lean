import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionSlack
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterInputs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Filter
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Candidate

/-! # The three comparison words and directed endpoint conversion -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX

set_option maxRecDepth 49152
set_option maxHeartbeats 6700000


def Data.ticket (d : Data) := d.comparison 0*2^128 + d.comparison 1*2^64 + d.comparison 2

def Data.prefix (d : Data) := Candidate.prefixOf (d.comparison 0)

namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


theorem Link.coin_lt (b : p.Link heap d) (i : ℕ) (hi : i < 3) :
    d.comparison i < 2^64 := (b.input.coins i hi).1

theorem Link.ticket_lt (b : p.Link heap d) : d.ticket < 2^192 := by
  have a := b.coin_lt 0 (by decide)
  have h := b.coin_lt 1 (by decide)
  have c := b.coin_lt 2 (by decide)
  unfold Data.ticket
  omega

theorem Link.loadCoin (b : p.Link heap d) (h : p.Same heap M) (i : ℕ) (hi : i < 3)
    (inc : ∀ l, stable l → R l) :
    Load ((p.prog heap).env lead) R M (.sp .global) 8
      (ofInt 64 ((p.coin:ℤ)+(↑(8*i:ℕ):ℤ))) (d.comparison i) := by
  have loc := b.layout.coin.locate b.adm p.mode.regular lead.1 lead.2 (by decide) hi
  rw [← Int.natCast_add,asNat,Nat.mod_eq_of_lt (b.layout.coin.lt b.placed (by decide) hi)]
  exact h.load ((b.input.coins i hi).load loc (resident _ _ _)) inc

theorem Link.ticketPair (b : p.Link heap d) (i : ℕ) (hi : i < 3) :
    d.comparison i%2^32 = Fixed.word d.ticket (4-2*i) ∧
    Product.up (d.comparison i)%2^32 = Fixed.word d.ticket (5-2*i) := by
  have a := b.coin_lt 0 (by decide)
  have h := b.coin_lt 1 (by decide)
  have c := b.coin_lt 2 (by decide)
  rw [Product.up_eq (b.coin_lt i hi)]
  unfold Data.ticket Fixed.word
  interval_cases i <;> constructor <;> norm_num <;> omega

def leading (x : ℕ) := x/2^192%2^64
def headUp (x : ℕ) := (leading x+1)%2^64
def firstLo (x : ℕ) :=
  (((Fixed.word x 7 <<< 32)%2^64)+Fixed.word x 6)%2^64
def secondLo (x : ℕ) :=
  Discard.join (extend (Fixed.word x 7)) (extend (Fixed.word x 6))
def above (m : Mode) (x y : ℕ) :=
  (Discard.join (extend (Fixed.word (Endpoints.upper x y) 7))
    (Window.low (Endpoints.add m x y 6))+1)%2^64

theorem leading_lt (x : ℕ) : leading x < 2^64 := Nat.mod_lt _ (by decide)
theorem headUp_lt (x : ℕ) : headUp x < 2^64 := Nat.mod_lt _ (by decide)

theorem firstLo_eq (x : ℕ) : firstLo x = leading x := by
  rw [firstLo,Nat.shiftLeft_eq,Nat.mod_add_mod,Nat.mul_comm,Window.two x 6,Nat.mod_mod];rfl

theorem secondLo_eq (x : ℕ) : secondLo x = leading x := by
  rw [secondLo,Discard.pair x 6,Window.pair_eq];rfl

theorem above_eq (m : Mode) (x y : ℕ) :
    above m x y = headUp (Endpoints.upper x y) := by
  rw [above,Endpoints.sixth,← extend_eq (Fixed.word_lt (Endpoints.upper x y) 6),
    Discard.pair (Endpoints.upper x y) 6,Window.pair_eq];rfl

def screenLo (x : ℕ) := PTX.shr (fromWord .rm (leading x)) 32
def screenHi (x : ℕ) := PTX.shr (fromWord .rp (headUp x)) 32

def quick (p : Plan) (d : Data) (x y : ℕ) :=
  PTX.test (screenLo (p.lower x)) (screenHi (p.hiBound x y)) 0 d.prefix

open Lachesis.Float

theorem scaleDown {a : ℕ} (ha : a < 2^64) :
    (PTX.alu .mul .rn).unspec [fromWord .rm a,4463067230724161536] = none :=
  Screen.alu_defined (shrink (fromWord_eq ha).1 (word_value ha).1 (k:=32) (by decide)).1

theorem scaleUp {a : ℕ} (ha : a < 2^64) :
    (PTX.alu .mul .rn).unspec [fromWord .rp a,4463067230724161536] = none :=
  Screen.alu_defined (shrink (fromWord_eq ha).2 (word_value ha).2 (k:=32) (by decide)).1
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
