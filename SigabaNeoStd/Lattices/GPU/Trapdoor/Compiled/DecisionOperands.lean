import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionTest
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionProduct

/-! # Factors and source operands for both decision kernels -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Uniform.Args (wideOffset wideOffset_eq)

set_option maxRecDepth 40960
set_option maxHeartbeats 7500000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


def cap (p : Plan) (d : Data) (x : ℕ) :=
  p.mode.atSite (p.low x * (2*d.bound%2^64)) (d.tail*d.bound)

def doubled (r : ℕ) := (((r <<< 1)%2^64) &&& 4294967294)%2^64
def upper (r : ℕ) := Window.low (Window.shr r 31)
def firstDigits (p : Plan) (x i : ℕ) := Window.low (p.shifted x i)
def tailDigits (d : Data) (i : ℕ) := extend (Fixed.word d.tail i)

def multiply (p : Plan) (d : Data) (x : ℕ) :=
  point (p.mode.atSite 793 1109)
    (p.mode.atSite
      ([(680,0),(700,d.bound),(702,p.s.gap)] ++ p.firstWords x ++ Mode.first.addresses p.work p.count 0)
      ([(960,d.bound),(962,p.s.gap)] ++ p.nextWords d x 8 ++ p.keepAddr))

def carryAlong (p : Plan) (x : ℕ) : Bindings :=
  p.mode.atSite
    (((List.range 7).map fun i => (if i = 0 then 706 else 704+9*i,Fixed.word (p.low x) i)) ++
      [(655,p.shifted x 7)] ++ Mode.first.addresses p.work p.count 0)
    (((List.range 8).map fun i => (577+28*i,Fixed.word (p.low x) i)) ++ p.keepAddr)

def productRead (p : Plan) (x : ℕ) := point (p.mode.atSite 882 1197)
  ([(p.mode.atSite 680 1034,0),(p.mode.atSite 702 962,p.s.gap)] ++ p.carryAlong x)

theorem doubled_eq (r : ℕ) : doubled r = 2*r%2^32 := by
  have e : (r <<< 1)%2^64 = (r%2^63) <<< 1 := by rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]; omega
  rw [doubled,e,show (4294967294:ℕ) = (2^31-1) <<< 1 by decide,
    ← Nat.shiftLeft_and_distrib,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftLeft_eq]
  omega

theorem Link.bound_lt (b : p.Link heap d) : d.bound < 2^64 := b.input.bound.1

theorem Link.upper_eq (b : p.Link heap d) : upper d.bound = d.bound/2^31%2^32 := by
  rw [upper,Window.low_eq,Window.shr_eq b.bound_lt (by decide)]

theorem mask_eq (p : Plan) (x i : ℕ) (hi : i < 8) :
    p.firstDigits x i = Fixed.word (p.low x) i := by
  rw [firstDigits,Window.low_eq]
  exact Window.raw_eq p.bits_lt x _ hi

theorem Link.firstParts (b : p.Link heap d) (x : ℕ) :
    Product.Parts (doubled d.bound) (upper d.bound) (p.firstDigits x)
      (2*d.bound%2^64) (p.low x) where
  a32 := by rw [doubled_eq];omega
  b32 := by rw [b.upper_eq];omega
  combine := by rw [doubled_eq,b.upper_eq];omega
  limbs := p.mask_eq x
  size := Nat.mod_lt _ (by decide)

theorem Link.refillParts (b : p.Link heap d) (r : p.mode = .refill) :
    Product.Parts (Window.low d.bound) (Product.up d.bound) (tailDigits d)
      d.bound d.tail where
  a32 := by rw [Window.low_eq];omega
  b32 := by have := b.bound_lt; rw [Product.up_eq this];omega
  combine := by rw [Window.low_eq,Product.up_eq b.bound_lt];omega
  limbs := fun _ _ => extend_eq (Fixed.word_lt _ _)
  size := b.input.tailFits r

theorem Link.boundRead (b : p.Link heap d) (h : p.Same heap M) :
    Load ((p.prog heap).env lead) stable M .generic 8
      (disp (((wideOffset p.s+p.addr.key)%2^64+Norm.limitOffset p.s)%2^64)) d.bound := by
  have loc := b.layout.bound.generic b.placed b.adm p.mode.regular rfl lead.1 lead.2 (by decide)
    (show 0 < 1 by decide)
  have small := b.layout.bound.end_le b.placed
  have valid := b.valid.shape
  rw [wideOffset_eq valid,Norm.limitOffset_eq valid,Nat.add_comm _ p.addr.key,Nat.mod_add_mod,
    Nat.add_assoc,← Shape.bound,Nat.mod_eq_of_lt (by omega),disp_eq (by omega)]
  exact h.load (b.input.bound.load loc (resident _ _ _)) (fun _ => id)

theorem Link.operands (b : p.Link heap d) (h : p.Same heap M) (x : ℕ) :
    Through (p.prog heap) lead stable blank M (p.factor d x) M (p.multiply d x) := by
  have hc := (p.device heap).code lead
  have args := h.args b
  unfold factor multiply
  cases e : p.mode <;> rw [e] at hc
  · refine through (path:=.block 23 [.load p.addr.key,.vector [p.s.count,p.s.digits],
            .load p.s.n,.vector [p.s.width,p.s.dim],
            .load p.s.count,
            .load p.s.dim,
            .load d.bound,.vector [p.s.scale,p.s.gap]] .stop) hc ?_
    exact path%[Word.load_param args.key allow [],rfl,Word.vector_param args.shape allow [],4,
      Word.load_param args.n allow [],3,rfl,Word.vector_param args.dimensions allow [],1,
      Word.load_param args.count allow [],2,Word.load_param args.dim allow [],5,b.boundRead h,
      rfl,Word.vector_param args.exponents allow [],rfl,rfl,rfl,rfl,rfl,kept% 14]
  · refine through (path:=.block 22 [.load p.addr.key,.vector [p.s.count,p.s.digits],
            .load p.s.n,.vector [p.s.width,p.s.dim],
            .load p.s.count,
            .load p.s.dim,
            .load d.bound,.vector [p.s.scale,p.s.gap]] (.branch false .stop)) hc ?_
    exact path%[Word.load_param args.key allow [],rfl,Word.vector_param args.shape allow [],3,
      Word.load_param args.n allow [],3,rfl,Word.vector_param args.dimensions allow [],1,
      Word.load_param args.count allow [],2,Word.load_param args.dim allow [],5,b.boundRead h,
      rfl,Word.vector_param args.exponents allow [],rfl,rfl,rfl,rfl,rfl,kept% 29]
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
