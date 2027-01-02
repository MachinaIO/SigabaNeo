import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionTake

/-! # Runtime scaling and the discarded bits of a multiword product -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 32768
set_option maxHeartbeats 6100000


namespace Discard

variable {x k b : ℕ}

def nz (x : ℕ) := bit (Cmp.ne.on 32 true x 0)
def mask (b : ℕ) := AluOp.apply (.not 32) [AluOp.apply (.shl 32) [4294967295,b]]
def top (x k b : ℕ) := nz ((Fixed.word x k &&& mask b)%2^32)
def need (x g : ℕ) := bit (decide (x%2^g ≠ 0))

theorem nz_eq (h : x < 2^32) : nz x = bit (decide (x ≠ 0)) := by
  rw [nz,show Cmp.ne.on 32 true x 0 = !(Cmp.eq.on 32 true x 0) from rfl,decide_not]
  rw [Bool.eq_iff_iff.mpr ((signed32 h (by decide : 0 < 2^32)).trans decide_eq_true_iff.symm)]

theorem mask_eq (hb : b < 32) : mask b = 2^b-1 := by
  have sm : 2^b < 2^32 := Nat.pow_lt_pow_right (by decide) hb
  have pos : 0 < 2^b := by positivity
  have cut : (4294967295:ℕ)*2^b%2^32 = 2^32-2^b := by
    rw [show (4294967295:ℕ)*2^b = 2^32-2^b+2^32*(2^b-1) by omega,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  change 2^32-1-((4294967295 <<< Nat.min (b%2^32) 32)%2^32)%2^32 = _
  rw [Nat.mod_eq_of_lt (show b < 2^32 by omega),show Nat.min b 32 = b from Nat.min_eq_left hb.le,
    Nat.shiftLeft_eq,cut,Nat.mod_eq_of_lt (by omega)]
  omega

theorem top_eq (x k : ℕ) (hb : b < 32) :
    top x k b = bit (decide (x/2^(32*k)%2^b ≠ 0)) := by
  have h : x/2^(32*k)%2^b < 2^32 :=
    (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) hb.le)
  rw [top,mask_eq hb,Nat.and_two_pow_sub_one_eq_mod,Fixed.word,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hb.le),Nat.mod_eq_of_lt h,nz_eq h]

theorem zero (x : ℕ) (hb : b < 32) : top x 0 b = need x (32*0+b) := by
  rw [top_eq x 0 hb];simp [need]

theorem one (x : ℕ) (hb : b < 32) :
    either (top x 1 b) (nz (Fixed.word x 0)) = need x (32*1+b) := by
  rw [top_eq x 1 hb,nz_eq (Fixed.word_lt _ _),either_eq,need,pow_add,Nat.mod_mul]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_iff,Fixed.word,Nat.mul_zero,pow_zero,Nat.div_one]
  omega

theorem two (x : ℕ) (hb : b < 32) :
    either (either (top x 2 b) (nz (Fixed.word x 0))) (nz (Fixed.word x 1)) =
      need x (32*2+b) := by
  rw [top_eq x 2 hb,nz_eq (Fixed.word_lt _ _),nz_eq (Fixed.word_lt _ _),
    either_eq,either_eq,need,pow_add,Nat.mod_mul]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_iff,Fixed.word,Nat.mul_zero,pow_zero,Nat.div_one]
  have h : x%2^(32*2) = x%2^32+2^32*(x/2^32%2^32) := by
    rw [show (2:ℕ)^(32*2) = 2^32*2^32 from rfl,Nat.mod_mul]
  rw [h]
  simp only [ne_eq,Nat.add_eq_zero_iff,Nat.mul_eq_zero,
    show ¬ (2:ℕ)^(32*2) = 0 by decide,show ¬ (2:ℕ)^32 = 0 by decide,
    false_or,Nat.mul_one]
  rw [decide_eq_true_iff]
  tauto

def join (a b : ℕ) := AluOp.apply (.bfi 64) [a,b,32,32]

theorem pair (x k : ℕ) :
    join (extend (Fixed.word x (k+1))) (extend (Fixed.word x k)) = Window.pair x k := by
  rw [join,extend_eq (Fixed.word_lt _ _),extend_eq (Fixed.word_lt _ _),Window.bfi]

theorem last (x k : ℕ) :
    join (Fixed.word x (k+1)) (extend (Fixed.word x k)) = Window.pair x k := by
  rw [join,extend_eq (Fixed.word_lt _ _),Window.bfi]

end Discard

namespace Plan

def quotient (p : Plan) := AluOp.apply (.shr 32 false) [p.s.gap,5]
def residual (p : Plan) := (p.s.gap &&& 31)%2^32
def startAt (p : Plan) := (1835008+wide p.quotient 4)%2^64

variable {p : Plan} {M : Mem} {x : ℕ}

theorem residual_eq (p : Plan) : p.residual = p.s.gap%32 := by
  rw [residual,show (31:ℕ) = 2^5-1 from rfl,Nat.and_two_pow_sub_one_eq_mod];omega

theorem residual_lt (p : Plan) : p.residual < 32 := by rw [residual_eq];omega

theorem Valid.quota (v : p.Valid) : p.quotient = p.s.gap/32 := by
  change (p.s.gap%2^32) >>> 5 = _
  have := v.shape.gap_le
  rw [Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]

theorem Valid.few (v : p.Valid) : p.quotient ≤ 2 := by
  have := v.shape.gap_le
  rw [v.quota];omega

theorem Valid.reconstruct (v : p.Valid) : 32*p.quotient+p.residual = p.s.gap := by
  rw [v.quota,p.residual_eq,Nat.div_add_mod]

theorem Valid.readProduct (v : p.Valid) (heap : List Alloc) (src : p.Holds M 0 16 x)
    (i : ℕ) (hi : i ≤ 8) :
    Load ((p.prog heap).env lead) p.readSet M (.sp .local) 4
      (ofInt 64 ((p.startAt:ℤ)+(↑(4*i:ℕ):ℤ))) (Fixed.word x (p.quotient+i)) := by
  have := v.few
  have eq : p.startAt = 1835008+4*p.quotient := by
    rw [startAt,wide_eq (by omega) (by decide),Nat.mul_comm p.quotient,Nat.mod_eq_of_lt (by omega)]
  rw [← Int.natCast_add,asNat,eq,
    show (1835008+4*p.quotient+4*i)%2^64 = 1835008+4*(p.quotient+i) by omega]
  have sp : 0+16 ≤ p.mode.frameSpace.words := by have := p.room;omega
  exact src.load (p.localMemory heap lead) sp (fun _ e => .inr (e.whole sp)) (by omega)

theorem Valid.divWord (v : p.Valid) (x i : ℕ) (hi : i < 8) {a : ℕ}
    (e : a = Window.pair x (p.quotient+i)) :
    IntOp.narrow (Window.shr a p.residual) = Fixed.word (x/2^p.s.gap) i := by
  have u := Window.narrow_eq p.residual_lt x p.quotient hi
  rw [Window.slice,v.reconstruct,Window.cover (n:=8) hi] at u
  rw [e]
  exact u

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
