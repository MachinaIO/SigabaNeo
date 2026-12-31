import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttBlock

/-!
# The complete grid of independent polynomial transforms
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Transform

noncomputable section

variable {rows count packed : ℕ} {heap : List Alloc} {f : Bool}
  {b : Group rows count → Ports} {c d : Group rows count}

/-- The tables must remain fixed. A block may overwrite its own input row.
There is no restriction on aliasing between read-only views. -/
structure Separate (b : Group rows count → Ports) (f : Bool) : Prop where
  fixed : ∀ c d l, rowBytes (b c).dst (poly c) l → ¬fixedInputs (b d) f l
  rows : ∀ c d l, rowBytes (b c).dst (poly c) l →
    rowBytes (b d).src (poly d) l ∨ rowBytes (b d).dst (poly d) l → c = d

theorem shared_unique {i j : ℕ} {l : Loc} (a : shared i l) (b : shared j l) : i = j := by
  obtain ⟨g,_,s⟩ := staging_iff.mpr (Or.symm a)
  obtain ⟨h,_,t⟩ := staging_iff.mpr (Or.symm b)
  obtain ⟨_,_,u⟩ := staging_slots.mp s
  obtain ⟨_,_,v⟩ := staging_slots.mp t
  exact (slot_unique u v).1

theorem shared_row {i j : ℕ} {l : Loc} {v : Buffer} (a : shared i l) : ¬rowBytes v j l := by
  obtain ⟨g,_,s⟩ := staging_iff.mpr (Or.symm a)
  obtain ⟨_,_,_,_,rfl⟩ := staging_slots.mp s
  rintro ⟨_,_,_,_,e⟩
  cases e

theorem Separate.conflicts (sep : Separate b f) (i j : Group rows count) (l : Loc)
    (a : writes (b i) i (poly i) l) (u : inputs (b j) f j (poly j) l ∨ writes (b j) j (poly j) l) :
    i = j := by
  rcases a with a|a
  · rcases u with (r|w)|(w|r)
    · exact (shared_source a r).elim
    · exact Fin.ext (shared_unique a w)
    · exact Fin.ext (shared_unique a w)
    · exact (shared_row a r).elim
  · rcases u with ((r|r|r)|w)|(w|r)
    · exact (sep.fixed i j l a (.inl r)).elim
    · exact (sep.fixed i j l a (.inr r)).elim
    · exact sep.rows i j l a (.inl r)
    · exact (shared_row w a).elim
    · exact (shared_row w a).elim
    · exact sep.rows i j l a (.inr r)

theorem row_image {p : ℕ} [Fact p.Prime] (t : Table p) (v : Buffer) (j : ℕ)
    (y : ℕ → ZMod p) : ∃ N, rowWords v j N y := by
  refine ⟨v.image 4 (fun k => (y (k-j*1024)).val),fun i hi => ?_⟩
  have bound : (y i).val < 2^(8*4) := (y i).val_lt.trans (t.small.trans (by decide))
  refine ⟨bound,fun k hk => ?_⟩
  simp only [Buffer.image, Nat.add_assoc,Nat.add_sub_cancel_left,
    Nat.mul_add_div (by decide : 4 > 0), Nat.div_eq_of_lt hk, Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt bound]

variable {p : Group rows count → ℕ} [∀ c, Fact (p c).Prime]
  {tab : ∀ c, Table (p c)} {x : ∀ c, ℕ → ZMod (p c)}

/-- The two axes of the grid may select different primes. The frame
includes the unchanged public input buffers and every byte outside
the destination rows and the per-block shared allocation. -/
theorem execute (sep : Separate b f)
    (h : ∀ c, Input packed heap f c (b c) (tab c) (x c)) :
    let P := machine rows count packed heap f
    ∃ z, Result P z ∧
      (∀ c, rowWords (b c).dst (poly c) z.mem (result (tab c) f (x c))) ∧
      (∀ l, (¬∃ c, writes (b c) c (poly c) l) → z.mem l = P.init l) := by
  classical
  intro P
  choose _ mem using fun c => row_image (tab c) (b c).dst (poly c) (result (tab c) f (x c))
  choose post go stop out using fun c => transform_block (h c) (sep.fixed c c) (mem c)
  obtain ⟨z,hz,eq,keep⟩ := joinBlocks (P := P)
    (r := fun c => inputs (b c) f c (poly c)) (w := fun c => writes (b c) c (poly c))
    post sep.conflicts go stop
  refine ⟨z,hz,fun c i hi => ⟨(out c i hi).1,fun j hj => ?_⟩,keep⟩
  exact (eq c _ (.inr ⟨i,hi,j,hj,rfl⟩)).trans ((out c i hi).2 j hj)

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
