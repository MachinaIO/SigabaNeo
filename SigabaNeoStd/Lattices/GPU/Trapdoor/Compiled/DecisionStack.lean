import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionGate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionWorkspace

/-!
# Local stack coverage and the second array of eight words
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4400000

namespace Stack

def both (l : Loc) := left l ∨ right l

theorem region (k : ℕ) (l : Loc) :
    written ((List.range 8).map fun i => field (k+i)) l ↔ ∃ i < 8, field (k+i) l := by
  rw [Save.written_iff]
  simp only [List.mem_map,List.mem_range]
  exact ⟨fun ⟨_,⟨i,hi,h⟩,e⟩ => ⟨i,hi,h.symm ▸ e⟩,
    fun ⟨i,hi,e⟩ => ⟨_,⟨i,hi,rfl⟩,e⟩⟩

theorem left_eq (l : Loc) : left l ↔ ∃ i < 8, field i l := by
  have a := region 0 l
  simp only [Nat.zero_add] at a
  exact a

theorem right_eq (l : Loc) : right l ↔ ∃ i < 8, field (8+i) l := region 8 l

theorem owns {l : Loc} (h : both l) : ∃ i < 16, field i l := by
  rcases h with h|h
  · obtain ⟨i,hi,a⟩ := (left_eq l).1 h
    exact ⟨i,by omega,a⟩
  · obtain ⟨i,hi,a⟩ := (right_eq l).1 h
    exact ⟨8+i,by omega,a⟩

theorem covers {j : ℕ} (hj : j < 64) : both (byte j) := by
  have e : field (j/4) (byte j) := ⟨j%4,by omega,congrArg byte (Nat.div_add_mod _ _).symm⟩
  by_cases h : j/4 < 8
  · exact .inl ((left_eq _).2 ⟨_,h,e⟩)
  · exact .inr ((right_eq _).2 ⟨j/4-8,by omega,by rw [show 8+(j/4-8) = j/4 by omega];exact e⟩)

theorem privateByte {l : Loc} (e : both l) : ¬stable l ∧ externalByte l := by
  obtain ⟨_,_,_,_,rfl⟩ := owns e
  exact ⟨id,trivial⟩

theorem left_free (l : Loc) (hl : left l) : ¬stable l := (privateByte (.inl hl)).1

theorem outside (x y : ℕ) (m : Mem) (l : Loc) (e : ¬both l) : m l = image x y m l := by
  cases l with
  | byte n idx i =>
    rcases idx with _|⟨_|_,_|(_|_)⟩ <;> try rfl
    simp only [image]
    split
    · rename_i h
      exact False.elim (e (h.1.symm ▸ covers h.2))
    · rfl
  | _ => rfl

theorem right_same (x z : ℕ) (m n : Mem) (l : Loc) (e : right l) :
    image x 256 m l = image z 256 n l := by
  obtain ⟨i,hi,j,hj,rfl⟩ := (right_eq _).1 e
  rw [atByte (by omega) hj,atByte (by omega) hj,words,words,ite_eq_right (by omega),
    ite_eq_right (by omega)]

end Stack

variable {base w : ℕ} {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
variable {s : Thread} {m M : Mem} {x y : ℕ} {acc : ℕ}

theorem slack (hs : Abs s 800 (added x y acc 1572864 1572896)) :
    ∃ z, Lane (machine base w key draw work coins heap) threadZero blank M (Stack.image x 256 m)
        s z Stack.right ∧
      Abs z 811 ((725,8)::added x y acc 1572864 1572896) := by
  let P := machine base w key draw work coins heap
  have dev := layout base w key draw work coins heap
  have put (i : ℕ) (hi : i < 16) (v : ℕ) (hv : v % 2^32 = Stack.words x 256 i) :=
    Stack.store (m := m) base w key draw work coins heap hi hv
  exact Block.block (P := P) (t := threadZero) (R := blank) (M := M) (N := Stack.image x 256 m)
    hs (dev.code _) (dev.window _) 11 []
    [Stack.field 8,Stack.field 9,Stack.field 10,Stack.field 11,Stack.field 12,
      Stack.field 13,Stack.field 14,Stack.field 15]
    ((725,8)::added x y acc 1572864 1572896) rfl (fun _ _ k => k.elim)
    ⟨put 8 (by decide) 256 rfl,put 9 (by decide) 0 rfl,put 10 (by decide) 0 rfl,
      put 11 (by decide) 0 rfl,put 12 (by decide) 0 rfl,put 13 (by decide) 0 rfl,
      put 14 (by decide) 0 rfl,put 15 (by decide) 0 rfl,by live⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
