import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionSave

/-! # Workspace accesses on the unresolved branch -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 40960
set_option maxHeartbeats 7200000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


variable {y : ℕ}

theorem later_param (p : Plan) : ∀ l, Word.Param l → p.laterReads l :=
  fun _ h => .inl (.inl h)

theorem Link.again (b : p.Link heap d) (h : p.Same heap M) (first : p.mode = .first)
    (i : ℕ) (hi : i < 3) :
    Load ((p.prog heap).env lead) p.laterReads M (.sp .global) 8
      (ofInt 64 ((p.coin:ℤ)+(↑(8*i:ℕ):ℤ))) (d.comparison i) := by
  have loc := b.layout.coin.locate b.adm p.mode.regular lead.1 lead.2 (by decide) hi
  rw [← Int.natCast_add,asNat,Nat.mod_eq_of_lt (b.layout.coin.lt b.placed (by decide) hi)]
  refine ((b.input.coins i hi).load loc (fun _ => id)).transport ?_
    (fun l hl => (h l (resident _ _ _ l hl)).symm)
  rw [coinSlot,first]
  rintro _ ⟨_,_,rfl⟩
  exact .inl (.inr ⟨_,rfl⟩)

theorem readStash (h : p.Holds M 16 11 x) (heap : List Alloc) (i : ℕ) (hi : i < 11) :
    Load ((p.prog heap).env lead) p.laterReads M (.sp .local) 4
      (1835072+4*i) (Fixed.word x i) :=
  h.load (p.localMemory heap lead) (by have := p.room;omega) (fun _ a => Or.inr a) hi

def saveAddr (p : Plan) :=
  let off := ((p.s.stride*p.s.n)%2^64+(p.s.tiles*11)%2^64)%2^64
  p.mode.atSite (((off <<< 4)%2^64+p.work)%2^64) p.compareAddr

theorem Link.save_eq (b : p.Link heap d) : p.saveAddr = p.work+p.s.comparison := by
  simp only [saveAddr]
  rw [Nat.add_comm _ p.work]
  exact (show p.mode.atSite p.compareAddr p.compareAddr = p.compareAddr by cases p.mode <;> rfl).trans
    b.compare_eq

theorem Link.persistCoin (b : p.Link heap d) (h : p.Same heap M) (x y i : ℕ) (hi : i < 3) :
    Store ((p.prog heap).env lead) (p.save d x y M) .generic 8
      (ofInt 64 ((p.saveAddr:ℤ)+↑(8*i:ℕ))) (d.comparison i) (bytes 3 (p.baseCoin+8*i) 8) := by
  have loc := b.layout.saved.generic b.placed b.adm p.mode.regular rfl lead.1 lead.2 (by decide) hi
  rw [← Int.natCast_add,asNat,b.save_eq,Nat.mod_eq_of_lt (b.layout.saved.lt b.placed (by decide) hi)]
  exact (b.save_coin x y h i hi).store loc

theorem Link.persistSum (b : p.Link heap d) (M : Mem) (x y i : ℕ) (hi : i < 11) :
    Store ((p.prog heap).env lead) (p.save d x y M) .generic 4
      (ofInt 64 ((p.saveAddr:ℤ)+↑(24+4*i:ℕ))) (Fixed.word x i) (bytes 3 (p.baseSum+4*i) 4) := by
  have loc := b.layout.sum.generic b.placed b.adm p.mode.regular rfl lead.1 lead.2 (by decide) hi
  have fit := b.layout.sum.lt b.placed (by decide) hi
  rw [← Int.natCast_add,asNat,b.save_eq,← Nat.add_assoc,Nat.add_assoc p.work p.s.comparison,
    ← Shape.sum,Nat.mod_eq_of_lt fit]
  exact (p.save_sum d x y M _ hi).store loc

def tailStore (p : Plan) (i : ℕ) :=
  let off := ((p.s.stride*p.s.n)%2^64+(p.s.tiles*11)%2^64)%2^64
  p.mode.atSite (ofInt 64 ((p.saveAddr:ℤ)+↑(68+4*i:ℕ)))
    (ofInt 64 (↑(((p.work+68)%2^64+(off <<< 4)%2^64)%2^64:ℕ)+(↑(4*i:ℕ):ℤ)))

theorem Link.persistTail (b : p.Link heap d) (M : Mem) (x y i : ℕ) (hi : i < 8) :
    Store ((p.prog heap).env lead) (p.save d x y M) .generic 4
      (p.tailStore i) (Fixed.word y i) (bytes 3 (p.baseTail+4*i) 4) := by
  have loc := b.layout.tail.generic b.placed b.adm p.mode.regular rfl lead.1 lead.2 (by decide) hi
  have fit := b.layout.tail.lt b.placed (by decide) hi
  have a : p.tailStore i = p.work+p.s.tailBound+4*i := by
    unfold tailStore
    rw [b.save_eq]
    have e := b.compare_eq
    unfold compareAddr at e
    cases p.mode <;> simp only [Mode.atSite,← Int.natCast_add,asNat]
    · rw [← Nat.add_assoc,Nat.add_assoc p.work p.s.comparison,← Shape.tailBound,Nat.mod_eq_of_lt fit]
    · rw [Nat.mod_add_mod (p.work+68),Nat.mod_add_mod,Nat.add_right_comm p.work 68,
        ← Nat.mod_add_mod,← Nat.mod_add_mod (p.work+_) _ 68,e,Nat.mod_add_mod,
        Nat.add_assoc p.work p.s.comparison,← Shape.tailBound,Nat.mod_eq_of_lt fit]
  rw [a]
  exact (p.save_tail d x y M _ hi).store loc
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
