import SigabaNeoStd.Lattices.GPU.Runtime.GaussianCircuit.Quotient
import SigabaNeoStd.Lattices.GPU.Runtime.GaussianCircuit.Loops

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Sample
local notation "B" => (2^64 : ℕ)
local notation "D" => (B*B)


open NatWire
variable {C : Context} {v : Input} {r : C.Input} {i : ℕ} {t : TapeWord C v.words}
  {c : Cursor} {q : Ratio} {k : ℕ}

def count (v : Input) (k : ℕ) (c : Cursor) (q : Ratio) :=
  min q.whole (v.budget c+k+1)+1-k

private def countGates (words : ℕ) (k : NatWire C) (p : Position C) (z : Quot C) :=
  let top := ((budgetGates words p).add k).add (lit 1)
  let a := whole z
  ((mux (a.lt top) a top).add (lit 1)).sub k

private theorem count_eq {z : Quot C} (h : Valid v) (u : q.Valid v)
    (hk : NatWire C) (p : Position C) (hz : z.bits r = quotBits q) :
    (countGates v.words hk p z).read r = count v (hk.read r) (p.view r) q := by
  simp only [countGates,read_sub,read_add,read_mux,test_lt,decide_eq_true_eq,
    read_lit,budget_eq v,(split_quot h u hz).1,count,min_def]
  split_ifs <;> omega

def finishTests (v : Input) (i : ℕ) (d : Draw) (a : ℕ) :=
  if d.value = 0 then d else v.exponential i a d.cur

private def finishGates (v : Input) (t : TapeWord C v.words) (z : Word C drawWidth)
    (a : Word C 128) :=
  z.shareThree t a fun u y b ↦
    Word.choose ((fetch u).value.eq (lit 0)) u (sampleExp v y (fetch u).cur (ofWord b))

private theorem finish_eq {z : Word C drawWidth} {d : Draw} {a : Word C 128} {n : ℕ}
    (h : Valid v) (tape : TapeOk v i t r) (fit : FitsDraw v d) (hn : n < v.denom)
    (hz : z.bits r = drawBits d) (ha : (a.bits r).toNat = n) :
    (finishGates v t z a).bits r = drawBits (finishTests v i d n) := by
  apply Word.shareThree_eq
  intro E s u y b hu hy hb
  have e := fetch_eq h fit (hu.trans hz)
  have ev : (fetch u).value.read s = d.value := congrArg Draw.value e
  have ec : (fetch u).cur.view s = d.cur := congrArg Draw.cur e
  have eb : (ofWord b).read s = n := (congrArg BitVec.toNat hb).trans ha
  simp only [Word.bits_choose,NatWire.test_eq,ev,read_lit,decide_eq_true_eq,finishTests]
  split
  · exact hu.trans hz
  · rw [sampleExp_eq h (tape.copy hy) _ (by rw [ec];exact fit.1) _
      (by rw [eb];exact hn),ec,eb]

private def testsGates (v : Input) (t : TapeWord C v.words) (z : Quot C) (k : NatWire C)
    (p : Position C) :=
  let n := countGates v.words k p z
  finishGates v t (sampleUnits v t p n) (Word.lower 128 128 z)

private theorem tests_eq {z : Quot C} (h : Valid v) (tape : TapeOk v i t r)
    (p : Position C) (hp : p.view r = c) (ok : c.Valid v.words)
    (a : NatWire C) (ha : a.read r = k) (b : k ≤ 2^63) (u : q.Valid v)
    (hz : z.bits r = quotBits q) :
    (testsGates v t z a p).bits r =
      drawBits (finishTests v i (v.units i c (count v k c q)) q.rem) := by
  have e := count_eq h u a p hz
  rw [ha,hp] at e
  have lt : count v k c q < D := by
    have := h.budget ok
    unfold count
    omega
  apply finish_eq h tape (fits_units h i ok _) u.2 _ (split_quot h u hz).2
  rw [sampleUnits_eq h tape _ (by rw [hp];exact ok) _ (by rw [e]; exact lt),e,hp]

def acceptGates (v : Input) (t : TapeWord C v.words) (p : Position C) (x k : NatWire C) :=
  let q := ratioGates v x ((budgetGates v.words p).add k)
  q.shareThree t ((k.low 64).cat p.pack) fun z y w ↦
    testsGates v y z (ofWord (Word.upper 64 posWidth w)) (position (Word.lower 64 posWidth w))

theorem accept_eq (h : Valid v) (tape : TapeOk v i t r) (p : Position C) (x k : NatWire C)
    (ok : (p.view r).Valid v.words) (hx : x.read r < B) (hk : k.read r ≤ 2^63) :
    (acceptGates v t p x k).bits r =
      drawBits (v.accept i (x.read r) (k.read r) (p.view r)) := by
  have lim := capBound h ok hk
  have e : ((budgetGates v.words p).add k).read r = v.budget (p.view r) + k.read r := by
    rw [read_add,budget_eq]
  have q := ratio_eq h x _ r hx (by rw [e];omega)
  rw [e] at q
  apply Word.shareThree_eq
  intro E s z y w hz hy hw
  rw [Word.bits_cat,bits_low,Position.pack_eq] at hw
  obtain ⟨ha,hp⟩ := Word.split_bits hw
  exact tests_eq h (tape.copy hy) _ (position_eq h ok hp) ok _
    (Word.scalar ha (by omega)) hk (ratio_valid h hx (by omega : v.budget (p.view r) + k.read r < B))
    (hz.trans q)

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
