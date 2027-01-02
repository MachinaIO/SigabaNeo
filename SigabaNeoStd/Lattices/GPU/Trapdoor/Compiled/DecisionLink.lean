import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionArguments
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PairStores

/-! # Reading every partial, key status and persisted accumulator from the launch -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits
open Uniform.Args (wideOffset wideOffset_eq)

set_option maxRecDepth 40960
set_option maxHeartbeats 5200000


namespace Plan


structure Link (p : Plan) (heap : List Alloc) (d : Data) : Prop where
  valid : p.Valid
  placed : Placed heap
  layout : p.Layout heap
  adm : (p.call heap).Admits p.mode.kernel
  input : p.Input (p.prog heap).init d

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


theorem Link.params (b : Link p heap d) (t : Id) :
    p.Args ((p.prog heap).env t) (p.prog heap).init := arguments b.valid b.placed b.layout t

theorem allow : ∀ l, Word.Param l → stable l := fun _ => Or.inl

theorem resident (k i w : ℕ) : ∀ l, bytes k i w l → stable l := by
  rintro _ ⟨_,_,rfl⟩
  exact .inr ⟨_,_,rfl⟩

theorem Link.fetch (b : Link p heap d) (hj : j < p.count) (t : Id) :
    Fetch p.s p.work j (d.parts j) ((p.prog heap).env t) stable (p.prog heap).init := by
  have args := b.params t
  refine ⟨Word.load_param args.tiles allow [],Word.load_param args.n allow [],
    Word.load_param args.stride allow [],Word.load_param args.work allow [],?_⟩
  intro k hk
  have valid := b.valid.shape
  have jr : j < planes := hj.trans_le p.count_le
  have size : p.s.tiles*j+k < planes*p.s.tiles := by
    rw [Nat.mul_comm planes]
    exact Coordinates.bound hk jr
  have fit := b.layout.buf.bounds b.placed size
  have addr : address p.s p.work j k = p.work+16*(p.s.stride*p.s.n+(p.s.tiles*j+k)) := by
    simp only [address,extend_eq (show j < 2^32 by unfold planes at jr;omega),
      Nat.mod_add_mod,Nat.add_mod_mod,Nat.shiftLeft_eq,Nat.mod_mul_mod]
    rw [Nat.add_comm (_*_) p.work,Nat.mul_comm _ (2^4),Nat.add_comm (_+_) (p.s.stride*p.s.n)]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨first,last⟩ := Buffer.access b.placed b.layout.buf b.adm p.mode.regular rfl t.1 t.2 size addr
  obtain ⟨low,high⟩ := b.input.parts j hj k hk
  exact ⟨low.load first (resident _ _ _),high.load last (resident _ _ _)⟩

def keyCode (p : Plan) := ((p.addr.key+wideOffset p.s)%2^64+Norm.limitOffset p.s)%2^64

theorem Link.keyRead (b : Link p heap d) (first : p.mode = .first) (t : Id)
    (read : ∀ l, bytes 7 p.s.keyStatus 4 l → R l) :
    Load ((p.prog heap).env t) R (p.prog heap).init .generic 4 (ptrHi p.keyCode) d.keyFlag := by
  have loc := b.layout.keyFlag.generic b.placed b.adm p.mode.regular rfl t.1 t.2 (by decide)
    (show 0 < 1 by decide)
  have small := b.layout.keyFlag.end_le b.placed
  have valid := b.valid.shape
  have addr : ptrHi p.keyCode = p.addr.key+p.s.keyStatus := by
    simp only [ptrHi,keyCode,wideOffset_eq valid,Norm.limitOffset_eq valid]
    rw [show (8:ℤ) = ↑(8:ℕ) by rfl,← Int.natCast_add,asNat]
    simp only [Nat.mod_add_mod,Nat.add_assoc,Shape.keyStatus,Shape.bound]
    unfold Shape.keyStatus Shape.bound at small
    apply Nat.mod_eq_of_lt
    omega
  rw [addr]
  exact (b.input.keyFlag first).load loc read

def compareAddr (p : Plan) :=
  let off := ((p.s.stride*p.s.n)%2^64+(p.s.tiles*11)%2^64)%2^64
  (p.work+(off <<< 4)%2^64)%2^64

theorem Link.compare_eq (b : Link p heap d) : p.compareAddr = p.work+p.s.comparison := by
  have fit := b.layout.saved.end_le b.placed
  have e : p.s.comparison = (p.s.stride*p.s.n+p.s.tiles*11)*2^4 := by
    unfold comparison partialSum planes
    ring
  simp only [compareAddr,Nat.shiftLeft_eq,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  rw [e] at fit
  rw [e]
  apply Nat.mod_eq_of_lt
  omega

theorem Link.sumRead (b : Link p heap d) (refill : p.mode = .refill) (t : Id)
    (hi : i < 11) :
    Load ((p.prog heap).env t) stable (p.prog heap).init .generic 4
      (ofInt 64 ((p.compareAddr:ℤ)+↑(24+4*i:ℕ))) (Fixed.word d.sum i) := by
  have loc := b.layout.sum.generic b.placed b.adm p.mode.regular rfl t.1 t.2 (by decide) hi
  have fit := b.layout.sum.lt b.placed (by decide) hi
  rw [← Int.natCast_add,asNat,b.compare_eq,← Nat.add_assoc, Nat.add_assoc p.work p.s.comparison,
    ← Shape.sum,Nat.mod_eq_of_lt fit]
  exact (b.input.sum refill _ hi).load loc (resident _ _ _)

end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
