import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionInit

/-! # Shift and indirect reads from the signed reduction -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Shape

set_option maxRecDepth 40960
set_option maxHeartbeats 7200000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


def amount (p : Plan) := ((p.s.scale+p.s.gap)%2^32+28)%2^32
def bits (p : Plan) := (p.amount &&& 31)%2^32
def skip (p : Plan) := AluOp.apply (.shr 32 false) [p.amount,5]
def cursor (p : Plan) := (1835072+wide p.skip 4)%2^64
def low (p : Plan) (x : ℕ) := Window.slice x p.skip p.bits
def shifted (p : Plan) (x i : ℕ) := Window.raw x (p.skip+i) p.bits
def takeFrom (p : Plan) (l : Loc) :=
  stable l ∨ Depot.region p.mode.frameSpace lead 16 11 l

def beginRead (p : Plan) := point (p.mode.atSite 651 631)
  (p.mode.atSite [(589,0),(594,p.skip),(596,p.bits),(597,0),(599,p.cursor)]
    [(559,(p.work+68)%2^64),(563,p.amount),(564,p.skip),(566,p.cursor),(567,0)] ++
    p.mode.addresses p.work p.count 0)

theorem Valid.amount_eq (v : p.Valid) : p.amount = p.s.scale+p.s.gap+28 := by
  have := v.shape.gap_le
  unfold amount
  omega

theorem Valid.amount_lt (v : p.Valid) : p.amount ≤ 129 := by
  have := v.shape.gap_le
  rw [v.amount_eq];omega

theorem bits_eq (p : Plan) : p.bits = p.amount%32 := by
  rw [bits,show (31:ℕ) = 2^5-1 from rfl,Nat.and_two_pow_sub_one_eq_mod];omega

theorem bits_lt (p : Plan) : p.bits < 32 := by rw [bits_eq];omega

theorem Valid.skip_eq (v : p.Valid) : p.skip = p.amount/32 := by
  change (p.amount%2^32) >>> 5 = _
  have := v.amount_lt
  rw [Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]

theorem Valid.skip_le (v : p.Valid) : p.skip ≤ 4 := by
  have := v.amount_lt
  rw [v.skip_eq];omega

theorem Valid.low_eq (v : p.Valid) (x : ℕ) :
    p.low x = x / 2^(p.s.scale+p.s.gap+28) % 2^256 := by
  rw [low,Window.slice,v.skip_eq,bits_eq,Nat.div_add_mod,v.amount_eq]

theorem Valid.cursor_eq (v : p.Valid) : p.cursor = 1835072+4*p.skip := by
  have := v.skip_le
  rw [cursor,wide_eq (by omega) (by decide),Nat.mul_comm p.skip,Nat.mod_eq_of_lt (by omega)]

theorem Valid.gt_off (v : p.Valid) : bit (Cmp.gt.on 32 false p.amount 351) = 0 := by
  have := v.amount_lt
  simp only [bit,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,Int.ofNat_lt,decide_eq_true_iff]
  exact ite_eq_right (by omega)

theorem Valid.refill_on (v : p.Valid) (r : p.mode = .refill) :
    bit (Cmp.eq.on 32 true p.round 0) = 0 := by
  have h : Cmp.eq.on 32 true p.round 0 ≠ true :=
    fun z => (v.positive r).ne' ((signed32 v.round_lt (by decide)).mp z)
  exact ite_eq_right h

theorem take_sub (l : Loc) (h : p.takeFrom l) : p.readSet l :=
  h.imp_right (fun h => h.whole (by have := p.room; omega))

theorem take_stable (l : Loc) (h : stable l) : p.takeFrom l := .inl h

theorem take_free (hi : 27 ≤ i) (l : Loc) (h : p.cell i l) : ¬p.takeFrom l := by
  rintro (a|⟨j,hj,g⟩)
  · exact private_stable (Depot.field.private h) a
  · have := Depot.apart h g
    omega

theorem take_param (l : Loc) (h : Word.Param l) : p.takeFrom l := .inl (.inl h)

theorem Link.shift (b : p.Link heap d) (h : p.Same heap M) :
    Through (p.prog heap) lead p.takeFrom blank M p.ready M p.beginRead := by
  have args := h.args b
  have hc := (p.device heap).code lead
  have ext := extend_eq (show p.bits < 2^32 by have := p.bits_lt;omega)
  have gt := b.valid.gt_off
  unfold ready beginRead
  cases e : p.mode <;> rw [e] at hc
  · refine through (path:=.block 9 [.vector [p.s.scale,p.s.gap]] .stop) hc ?_
    exact path%[rfl,Word.vector_param args.exponents (take_param (p:=p)) [],8,rfl,rfl,rfl,rfl,congrArg some ext,
      congrArg some gt,rfl,kept% 6]
  · have eq := b.valid.refill_on e
    have test : taken (bit (Cmp.eq.on 32 true p.round 0)) = false := by rw [eq];rfl
    refine through (path:=.block 8 [.vector [p.s.scale,p.s.gap]] (.branch false .stop)) hc ?_
    exact path%[1,rfl,Word.vector_param args.exponents (take_param (p:=p)) [],6,congrArg some test,rfl,rfl,rfl,rfl,rfl,rfl,
      congrArg some eq,kept% 11]

theorem Valid.fetchWord (v : p.Valid) (heap : List Alloc) (h : p.Holds M 16 11 x)
    (i j : ℕ) (hi : p.skip+(i+j) < 11) :
    Load ((p.prog heap).env lead) p.takeFrom M (.sp .local) 4
      (ofInt 64 (↑((p.cursor+4*i)%2^64:ℕ)+(↑(4*j:ℕ):ℤ))) (Fixed.word x (p.skip+(i+j))) := by
  rw [← Int.natCast_add,asNat,v.cursor_eq]
  have a : ((1835072+4*p.skip+4*i)%2^64+4*j)%2^64 = 1835072+4*(p.skip+(i+j)) := by omega
  rw [a]
  exact h.load (p.localMemory heap lead) (by have := p.room; omega)
    (fun _ g => .inr g) hi

theorem Valid.directWord (v : p.Valid) (heap : List Alloc) (h : p.Holds M 16 11 x)
    (i : ℕ) (hi : p.skip+i < 11) :
    Load ((p.prog heap).env lead) p.takeFrom M (.sp .local) 4
      (ofInt 64 ((p.cursor:ℤ)+(↑(4*i:ℕ):ℤ))) (Fixed.word x (p.skip+i)) := by
  rw [← Int.natCast_add,asNat,v.cursor_eq]
  rw [show (1835072+4*p.skip+4*i)%2^64 = 1835072+4*(p.skip+i) by omega]
  exact h.load (p.localMemory heap lead) (by have := p.room; omega)
    (fun _ g => .inr g) hi

theorem readBranch (p : Plan) (i : ℕ) (hi : p.skip+i < 11) :
    taken (bit (Cmp.gt.on 32 false ((p.skip+i)%2^32) 10)) = false := by
  rw [taken_bit]
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,Int.ofNat_lt,decide_eq_false_iff_not]
  omega

theorem skipBranch (v : p.Valid) (i : ℕ) (hi : 11 ≤ p.skip+i) (small : i ≤ 8) :
    taken (bit (Cmp.gt.on 32 false ((p.skip+i)%2^32) 10)) = true := by
  have := v.skip_le
  rw [taken_bit]
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,Int.ofNat_lt,decide_eq_true_iff]
  omega
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
