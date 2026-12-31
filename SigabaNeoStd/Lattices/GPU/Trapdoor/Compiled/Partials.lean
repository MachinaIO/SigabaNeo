import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Blocks
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Product128

/-!
# Global two-word partial sums written by the norm and dot-product kernels
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev Terms := ℕ → ℕ → ℤ

def duo (p : Buffer) (i : ℕ) (l : Loc) := p.field 8 (2*i) l ∨ p.field 8 (2*i+1) l

def halves (start : ℕ) (f : ℕ → ℤ) (k : ℕ) :=
  let v := f (k/2-start)
  if k%2 = 0 then lo v else hi v

def chunks (v : Terms) (i : ℕ) := Reduction.block (v i)
def sums (v : Terms) := halves 349184 (chunks v)

def dest {n : ℕ} (p : Buffer) (c : Fin n) := duo p (349184+c.val)

def source (p : Buffer) : WriteSet
  | .heap k b => k ≠ p.slot ∨ b < p.offset + 5586944
  | .byte _ none _ => True
  | _ => False

def backed (p : Buffer) (N : Mem) (f : ℕ → ℕ) :=
  ∀ b, N (.heap p.slot b) = p.image 8 f (.heap p.slot b)

variable {i j : ℕ} {p : Buffer} {l : Loc} {v : Terms} {N : Mem}

theorem halves_low (start : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    halves start f (2*(start+i)) = lo (f i) := by
  simp [halves]

theorem halves_high (start : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    halves start f (2*(start+i)+1) = hi (f i) := by
  simp [halves,show (2*(start+i)+1)/2-start = i by omega,
    show (2*(start+i)+1)%2 = 1 by omega]

theorem duo_unique (a : duo p i l) (b : duo p j l) : i = j := by
  rcases a with a|a <;> rcases b with b|b <;> have := Buffer.unique a b <;> omega

theorem duo_heap (a : duo p i l) : ∃ b, l = .heap p.slot b ∧ p.offset+16*i ≤ b := by
  rcases a with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ <;> exact ⟨_,rfl,by omega⟩

theorem duo_shared {c : ℕ} (a : duo p i l) : ¬area c l := by
  obtain ⟨_,rfl,_⟩ := duo_heap a
  exact fun h => no_heap h rfl

theorem assigned_unique {n : ℕ} (p : Buffer) (i j : Fin n) (l : Loc)
    (a : dest p i l) (b : dest p j l) : i = j :=
  Fin.ext (Nat.add_left_cancel (duo_unique a b))

theorem source_free {n : ℕ} (i : Fin n) (l : Loc) (a : dest p i l) : ¬source p l := by
  obtain ⟨b,rfl,hb⟩ := duo_heap a
  simp only [source]
  omega

theorem no_source (c : ℕ) (l : Loc) (a : area c l) : ¬source p l := by
  obtain ⟨_,h⟩ := a
  obtain ⟨_,_,rfl⟩ := owns h
  exact id

theorem source_main (hi : i < 1396736) (l : Loc) (h : p.field 4 i l) : source p l := by
  obtain ⟨k,hk,rfl⟩ := h
  exact .inr (by omega)

theorem backed.store {w x y z n : ℕ} {args : List ℕ} {heap : List Alloc} {d : KDecoded}
    {f : ℕ → ℕ} (h : backed p N f)
    (hp : p.Fits heap n) (ha : (shape w x y z args heap).Admits d)
    (hd : (d.vars 0).vars.filter (·.space == .global) = []) (hi : 8*i+8 ≤ n)
    (t : Lanes w x y z) :
    Store (((shape w x y z args heap).prog d).env t) N (.sp .global) 8
      (addPtr p.addr (8*i)).toNat (f i) (p.field 8 i) := by
  obtain ⟨ls,loc,len,nd,owns,val⟩ := Buffer.store hp ha hd (.inr rfl) hi t f
  refine ⟨ls,loc,len,nd,owns,?_⟩
  intro j l hl
  obtain ⟨b,_,rfl⟩ := (owns l).mpr (List.mem_of_getElem? hl)
  rw [h,val _ _ hl]


def available (p : Buffer) (m : Mem) (i : ℕ) (a : ℤ) :=
  p.initialized m 8 (2*i) (lo a) ∧ p.initialized m 8 (2*i+1) (hi a)

theorem reports {n : ℕ} {P : Machine (CTA n)} {W : CTA n → WriteSet} {z : State (CTA n)}
    (h : backed p N (sums v)) (out : Output P (output W (dest p)) N z) (c : Fin n) :
    available p z.mem (349184+c) (chunks v c) := by
  have hl : sums v (2*(349184+c.val)) = lo (chunks v c) := halves_low _ _ _
  have hh : sums v (2*(349184+c.val)+1) = hi (chunks v c) := halves_high _ _ _
  unfold available
  rw [← hl,← hh]
  exact ⟨out.readFrom h (hl.symm ▸ lo_lt _) ⟨(c,0),fun _ a => .inr (.inl a)⟩,
    out.readFrom h (hh.symm ▸ hi_lt _) ⟨(c,0),fun _ a => .inr (.inr a)⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
