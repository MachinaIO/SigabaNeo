import SigabaNeoStd.Lattices.GPU.Runtime.GaussianCircuit.Registers
import SigabaNeoStd.Lattices.GPU.Runtime.LanesCircuit
import SigabaNeoStd.Circuit.Unsigned.Barrel

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Sample
local notation "B" => (2^64 : ℕ)
local notation "D" => (B*B)


open NatWire Network

variable {C : Context} {v : Input} {r : C.Input} {i n : ℕ} {c : Cursor}

abbrev TapeWord (C : Context) (words : ℕ) := Word C (8*(8*words))

def TapeOk (v : Input) (i : ℕ) (z : TapeWord C v.words) (r : C.Input) : Prop :=
  ∀ j < v.words, (lane 8 z j).read r = v.xs i j

theorem TapeOk.copy {E : Context} {s : E.Input} {a : TapeWord C v.words}
    {b : TapeWord E v.words} (ok : TapeOk v i a r) (e : b.bits s = a.bits r) :
    TapeOk v i b s := by
  intro j hj
  rw [read_lane,e,← read_lane,ok j hj]

def budgetGates (words : ℕ) (p : Position C) :=
  (((lit words).sub p.used).shl 6).add p.avail

theorem budget_eq (v : Input) (p : Position C) (r : C.Input) :
    (budgetGates v.words p).read r = v.budget (p.view r) := by
  rw [budgetGates,read_add,read_shl,read_sub,read_lit,Nat.mul_comm]
  rfl

private def lowBits (x n : NatWire C) :=
  x.share n fun a w ↦ a.sub ((a.shrBy w 64).shlBy w 64)

private theorem lowBits_eq (x n : NatWire C) (r : C.Input) (b : n.read r ≤ 64) :
    (lowBits x n).read r = x.read r % 2^(n.read r) := by
  apply read_share
  intro E s a w ha hw
  have l : w.read s ≤ 64 := hw ▸ b
  rw [read_sub,read_shlBy l,read_shrBy l,ha,hw,Nat.mod_eq_sub_div_mul]

private def takeMore (p : Position C) (w y : NatWire C) : Fetch C :=
  let t := w.sub p.avail
  let src := (y.shlBy p.avail 64).add p.buffer
  ⟨lowBits src w,⟨p.used.add (lit 1),(lit 64).sub t,y.shrBy t 64⟩,.lit true⟩

private def buffered (p : Position C) (w : NatWire C) : Fetch C :=
  ⟨lowBits p.buffer w,⟨p.used,p.avail.sub w,p.buffer.shrBy w 64⟩,.lit true⟩

private def takeGates (words : ℕ) (p : Position C) (w y : NatWire C) :=
  Word.choose ((budgetGates words p).lt w) (Fetch.pack ⟨lit 0,p,.lit false⟩)
    (Word.choose (p.avail.lt w) (takeMore p w y).pack (buffered p w).pack)

private theorem take_eq (v : Input) (i : ℕ) (p : Position C) (w y : NatWire C)
    (r : C.Input) (ok : (p.view r).Valid v.words) (b : w.read r ≤ 64)
    (hy : p.used.read r < v.words → y.read r = v.xs i (p.used.read r)) :
    (takeGates v.words p w y).bits r =
      drawBits (v.read i (p.view r) (w.read r)) := by
  simp only [takeGates,Word.bits_choose,test_lt,budget_eq,decide_eq_true_eq,
    Fetch.pack_eq,Input.read]
  by_cases f : w.read r ≤ v.budget (p.view r)
  · rw [ite_eq_right (Nat.not_lt.mpr f),ite_eq_left f]
    by_cases e : p.avail.read r < w.read r
    · have yEq := hy (ok.more f e)
      have l : (w.sub p.avail).read r ≤ 64 := by rw [read_sub]; omega
      have a : p.avail.read r ≤ 64 := ok.avail.le
      simp only [e,ite_true,takeMore,Fetch.view,Position.view,Cursor.take,Cursor.source,
        Cursor.after,lowBits_eq _ _ r b,read_add,read_shlBy a,read_lit,read_shrBy l,read_sub,
        yEq,Nat.mul_comm (v.xs i _),Flag.test_lit]
    · simp only [e,ite_false,buffered,Fetch.view,Position.view,Cursor.take,Cursor.source,
        Cursor.after,lowBits_eq _ _ r b,read_shrBy b,read_sub,Flag.test_lit]
  · rw [ite_eq_left (Nat.lt_of_not_ge f),ite_eq_right f]
    simp only [Fetch.view,read_lit,Flag.test_lit]

/-- Share both the variable read length and the selected tape word. The
selector never inspects another coefficient's allocation. -/
def pull (words : ℕ) (t : TapeWord C words) (p : Position C) (w : NatWire C) :=
  let y := gather words 64 p.used (lane 8 t)
  p.pack.shareThree (w.low 7) (y.low 64) fun z a b ↦
    takeGates words (position z) (ofWord a) (ofWord b)

theorem pull_eq {t : TapeWord C v.words} (h : Valid v) (tape : TapeOk v i t r)
    (p : Position C) (w : NatWire C) (ok : (p.view r).Valid v.words) (b : w.read r ≤ 64) :
    (pull v.words t p w).bits r =
      drawBits (v.read i (p.view r) (w.read r)) := by
  apply Word.shareThree_eq
  intro E s z a y hz ha hy
  rw [Position.pack_eq] at hz
  rw [bits_low] at ha hy
  have hp := position_eq h ok hz
  have hw := Word.scalar ha (by omega)
  have select : (position z).used.read s < v.words →
      (ofWord y).read s = v.xs i ((position z).used.read s) := by
    have key : (position z).used.read s = p.used.read r := congrArg Cursor.used hp
    rw [key]
    intro ht
    have l : v.xs i (p.used.read r) < B := coin_lt ..
    rw [read_ofWord,hy,BitVec.toNat_ofNat,read_gather,ite_eq_left ht,tape _ ht,
      Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt l]
  rw [take_eq v i (position z) _ _ s (by rw [hp]; exact ok) (by rw [hw]; exact b) select,hp,hw]

theorem read_fits (v : Input) (i : ℕ) (ok : c.Valid v.words) (b : n ≤ 64) :
    FitsDraw v (v.read i c n) := by
  have z := read_ok v i ok b
  exact ⟨z.1,z.2.2.2.2.trans_le ((Cursor.lower n b).trans (by decide))⟩

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
