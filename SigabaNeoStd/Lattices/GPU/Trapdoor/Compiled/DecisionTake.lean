import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionShift

/-! # Word values on the three possible window boundaries -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 40960
set_option maxHeartbeats 7200000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


def firstWords (p : Plan) (x : ℕ) :=
  (List.range 8).map fun i => (606+7*i,p.shifted x i)

def nextWords (p : Plan) (d : Data) (x n : ℕ) :=
  (List.range n).flatMap fun i => [(577+28*i,Fixed.word (p.low x) i),(586+28*i,Fixed.word d.tail i)]

def keepAddr (p : Plan) :=
  [(559,(p.work+68)%2^64),(567,0)] ++ Mode.refill.addresses p.work p.count 0

def cutoffTest (p : Plan) (d : Data) (x : ℕ) :=
  point (p.mode.atSite 748 1063)
    (p.mode.atSite
      ((656,Fixed.word (p.low x) 7)::(p.firstWords x ++ Mode.first.addresses p.work p.count 0))
      (p.nextWords d x 8 ++ p.keepAddr))

def factor (p : Plan) (d : Data) (x : ℕ) :=
  point (p.mode.atSite 770 1086)
    (p.mode.atSite (p.firstWords x ++ Mode.first.addresses p.work p.count 0)
      (p.nextWords d x 8 ++ p.keepAddr))

theorem captured (p : Plan) (x i : ℕ) (hi : i < 8) :
    IntOp.narrow (p.shifted x i) = Fixed.word (p.low x) i :=
  Window.narrow_eq p.bits_lt _ _ hi

theorem takeShort (p : Plan) (hx : x < 2^352) (i : ℕ) (hi : p.skip+i = 10) :
    Window.shr (extend (Fixed.word x (p.skip+i))) p.bits = p.shifted x i := by
  rw [shifted,← Window.pad_eq hx]
  simp only [Window.padded,ite_eq_right (show ¬p.skip+i+1 < 11 by omega),
    ite_eq_left (show p.skip+i < 11 by omega)]

theorem takeEmpty (p : Plan) (hx : x < 2^352) (i : ℕ) (hi : 11 ≤ p.skip+i) :
    Window.shr (extend 0) p.bits = p.shifted x i := by
  rw [shifted,← Window.pad_eq hx]
  simp only [Window.padded,ite_eq_right (show ¬p.skip+i+1 < 11 by omega),ite_eq_right (not_lt.mpr hi)]

theorem castShift {w : ℕ} (p : Plan) (i : ℕ)
    (h : Window.shr w p.bits = p.shifted x i) :
    Window.shr w (IntOp.narrow p.bits) = p.shifted x i := by
  have := p.bits_lt
  rwa [show IntOp.narrow p.bits = p.bits by unfold IntOp.narrow;omega]

theorem takeFull (p : Plan) (x i : ℕ) :
    Window.shr (Window.pair x (p.skip+i)) (IntOp.narrow p.bits) = p.shifted x i :=
  p.castShift i rfl

theorem putRaw (p : Plan) (heap : List Alloc) (h : p.Holds N 27 8 (p.low x))
    (i : ℕ) (hi : i < 8) {w : ℕ} (eq : w = p.shifted x i) :
    Store ((p.prog heap).env lead) N (.sp .local) 4 (1835116+4*i) w (p.cell (27+i)) := by
  exact h.store (p.localMemory heap lead) (by have := p.room; omega) hi
    (eq ▸ Window.raw_eq p.bits_lt _ _ hi)

theorem putCvt (p : Plan) (heap : List Alloc) (h : p.Holds N 27 8 (p.low x))
    (i : ℕ) (hi : i < 8) {w : ℕ} (eq : w = p.shifted x i) :
    Store ((p.prog heap).env lead) N (.sp .local) 4 (1835116+4*i) (IntOp.narrow w) (p.cell (27+i)) := by
  rw [eq,captured p _ _ hi]
  exact h.store (p.localMemory heap lead) (by have := p.room;omega) hi
    (Nat.mod_eq_of_lt (Fixed.word_lt _ _))

theorem Link.tailRead (b : p.Link heap d) (r : p.mode = .refill)
    (h : p.Same heap M) (i : ℕ) (hi : i < 8) :
    Load ((p.prog heap).env lead) p.takeFrom M .generic 4
      (ofInt 64 (↑(((p.work+68)%2^64+
        ((((p.s.stride*p.s.n)%2^64+(p.s.tiles*11)%2^64)%2^64) <<< 4)%2^64)%2^64:ℕ)+
        (↑(4*i:ℕ):ℤ))) (Fixed.word d.tail i) := by
  apply h.load _ take_stable
  have loc := b.layout.tail.generic b.placed b.adm p.mode.regular rfl lead.1 lead.2 (by decide) hi
  have fit := b.layout.tail.lt b.placed (by decide) hi
  have e := b.compare_eq
  unfold compareAddr at e
  rw [← Int.natCast_add,asNat,Nat.mod_add_mod (p.work+68),Nat.mod_add_mod,
    Nat.add_right_comm p.work 68,← Nat.mod_add_mod,← Nat.mod_add_mod (p.work+_) _ 68,e,Nat.mod_add_mod,Nat.add_assoc p.work p.s.comparison,
    ← Shape.tailBound,Nat.mod_eq_of_lt fit]
  exact (b.input.tail r _ hi).load loc (resident _ _ _)

theorem strip_add {a n m : ℕ} (p : Plan) (l : Loc) :
    p.strip a n l ∨ p.strip (a+n) m l ↔ p.strip a (n+m) l := by
  simp only [strip_iff]
  constructor
  · rintro (⟨j,hj,h⟩|⟨j,hj,h⟩)
    · exact ⟨j,by omega,h⟩
    · exact ⟨n+j,by omega,by rwa [← Nat.add_assoc]⟩
  · rintro ⟨j,hj,h⟩
    by_cases e : j < n
    · exact .inl ⟨j,e,h⟩
    · exact .inr ⟨j-n,by omega,by rwa [show a+n+(j-n) = a+j by omega]⟩

theorem stepWords {i j : ℕ} {v u z : Thread}
    (one : Moves (p.prog heap) lead p.takeFrom (p.strip 27 i) M N v u)
    (two : Moves (p.prog heap) lead p.takeFrom (p.strip (27+i) j) M N u z) :
    Moves (p.prog heap) lead p.takeFrom (p.strip 27 (i+j)) M N v z := by
  refine (one.chain two ?_).cast (p.strip_add (a:=27) (n:=i) (m:=j))
  intro l h
  obtain ⟨k,_,g⟩ := strip_iff.mp h
  exact take_free (p:=p) (i:=27+k) (by omega) _ g
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
