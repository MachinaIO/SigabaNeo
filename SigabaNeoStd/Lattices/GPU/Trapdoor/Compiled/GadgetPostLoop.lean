import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPostControl

/-!
# Noninterference of successive output rows
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

open Entry (Params Id machine launch coeff rows Active Bounded)
open WorkLayout (pitch)
open LiftFix (lo)

variable {p : Params} {t : Id p} {s z : Thread} {ρ : SymRegs} {R W : WriteSet}
    {M N : Mem} {i x : ℕ} {d : ℤ}

variable {k : ℕ} {a : Thread}

/-- A row reads no byte that an earlier row has written. -/
private theorem free (h : Data t M N) (l : Loc) (hw : prefixRows (writes t) k l) : ¬reads t k l := by
  obtain ⟨i,hi,hw⟩ := hw
  intro hr
  rcases hw with hw | hw <;> rcases hr with hr | hr
  · obtain ⟨_,_,cell⟩ := hw
    exact Buffer.apart hr (Buffer.disjoint h.apart_out cell)
  · obtain ⟨_,_,cell⟩ := hw
    exact Buffer.apart hr (Buffer.disjoint h.apart_draw cell)
  · have e := (Row.word_unique h.act h.act hw hr).2
    omega
  · exact Buffer.apart hr (Buffer.disjoint h.apart hw)

private theorem passes (h : Data t M N) (hp : 0 < p.width)
    (hs : Abs s 82 (pointers t 0)) (le : k ≤ p.width) :
    ∃ z, Lane (machine p) t (source t) M N s z (prefixRows (writes t) k) ∧
      Abs z (if k < p.width then 82 else 132) (pointers t k) := by
  induction k with
  | zero =>
    rw [ite_eq_left hp,← prefix_zero]
    exact ⟨s,Lane.nil _,hs⟩
  | succ i ih =>
    have hi : i < p.width := le
    obtain ⟨a,l,ha⟩ := ih hi.le
    rw [ite_eq_left hi] at ha
    obtain ⟨b,m,hb⟩ := row h hi ha
    obtain ⟨z,n,hz⟩ := advance h hi hb
    have part := l.follow m (fun _ h => ⟨i,hi,h⟩) (free h)
    rw [prefix_succ] at part
    have path := part.follow n (fun _ h => h.elim) (fun _ _ h => h)
    simp only [blank,or_false] at path
    exact ⟨z,path,hz⟩

theorem loop (h : Data t M N) (hp : 0 < p.width) (hs : Abs s 82 (pointers t 0)) :
    ∃ z, Lane (machine p) t (source t) M N s z (both t) ∧ Abs z 132 (pointers t p.width) := by
  obtain ⟨z,l,hz⟩ := passes h hp hs (Nat.le_refl _)
  rw [ite_eq_right (lt_irrefl _)] at hz
  exact ⟨z,l,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
