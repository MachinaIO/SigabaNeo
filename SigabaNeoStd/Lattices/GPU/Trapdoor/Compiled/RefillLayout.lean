import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillParams
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionWorkspace

/-!
# The saved request at the workspace offsets of a profile

The first decision and every refinement store the coin, the sum and the
bound in the same fields. Their positions follow the eleven planes, so
they depend on the base and on the width.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Save
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open DecisionFirst (Request statusOf)
open DecisionFirst.Save (saved)
open WorkLayout

variable {base w : ℕ} {draw work : Buffer} {a : Request} {x y i j : ℕ} {p q e : UInt64}
  {l : Loc} {result : Option Bool}

/-- The saved request. Only the coin, the sum and the bound are observable. -/
def final (base w : ℕ) (work : Buffer) (a : Request) (x y : ℕ) (p q e : UInt64) : Mem
  | .heap _ b =>
    if b - work.offset < 4*sumIndex base w then
      .num (bits (a.word ((b-work.offset)/8 - coinIndex base w)) (8*((b-work.offset)%8)) 8)
    else
      .num (bits (((saved x y p q e).getD ((b-work.offset)/4 - sumIndex base w) 0).toNat % 2^32)
        (8*((b-work.offset)%4)) 8)
  | _ => .leftover

theorem atCoin (hi : i < 3) (hj : j < 8) :
    final base w work a x y p q e (.heap work.slot (work.offset+8*(coinIndex base w+i)+j)) =
      .num (bits (a.word i) (8*j) 8) := by
  have lt : work.offset+8*(coinIndex base w+i)+j - work.offset < 4*sumIndex base w := by
    unfold sumIndex
    omega
  have e₁ : (work.offset+8*(coinIndex base w+i)+j - work.offset)/8 - coinIndex base w = i := by
    omega
  have e₂ : (work.offset+8*(coinIndex base w+i)+j - work.offset)%8 = j := by omega
  simp only [final]
  rw [ite_eq_left lt,e₁,e₂]

theorem atWord (hi : i < 19) (hj : j < 4) :
    final base w work a x y p q e (.heap work.slot (work.offset+4*(sumIndex base w+i)+j)) =
      .num (bits (((saved x y p q e).getD i 0).toNat % 2^32) (8*j) 8) := by
  have ge : ¬work.offset+4*(sumIndex base w+i)+j - work.offset < 4*sumIndex base w := by omega
  have e₁ : (work.offset+4*(sumIndex base w+i)+j - work.offset)/4 - sumIndex base w = i := by
    omega
  have e₂ : (work.offset+4*(sumIndex base w+i)+j - work.offset)%4 = j := by omega
  simp only [final]
  rw [ite_eq_right ge,e₁,e₂]

def coinBytes (base w : ℕ) (work : Buffer) : WriteSet :=
  fun l => ∃ i < 3, work.field 8 (coinIndex base w+i) l

def wordBytes (base w : ℕ) (work : Buffer) : WriteSet :=
  fun l => ∃ i < 19, work.field 4 (sumIndex base w+i) l

/-- All bytes of the saved request. -/
def request (base w : ℕ) (work : Buffer) : WriteSet :=
  fun l => coinBytes base w work l ∨ wordBytes base w work l

theorem request_heap (h : request base w work l) : ∃ b, l = .heap work.slot b := by
  rcases h with ⟨_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩ <;> exact ⟨_,rfl⟩

theorem field_args {n : ℕ} (l : Loc) (k : draw.field n i l) : ¬argsOnly l := by
  obtain ⟨_,_,rfl⟩ := k
  exact id

/-- The status image on the allocation of the proposal and the saved request
elsewhere. Only the status and the request are observable. -/
def resultMem (base w : ℕ) (draw work : Buffer) (a : Request) (x y : ℕ) (p q e : UInt64)
    (result : Option Bool) : Mem
  | l@(.heap k _) =>
    if k = draw.slot then draw.image 4 (fun _ => statusOf (DecisionFirst.FP.code result)) l
    else final base w work a x y p q e l
  | _ => .leftover

theorem resultMem_status (k : draw.field 4 i l) :
    resultMem base w draw work a x y p q e result l =
      draw.image 4 (fun _ => statusOf (DecisionFirst.FP.code result)) l := by
  obtain ⟨_,_,rfl⟩ := k
  exact ite_eq_left rfl

theorem resultMem_save (hd : draw.slot ≠ work.slot) (k : request base w work l) :
    resultMem base w draw work a x y p q e result l = final base w work a x y p q e l := by
  obtain ⟨_,rfl⟩ := request_heap k
  exact ite_eq_right hd.symm

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Save
