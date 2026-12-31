import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AdvanceBoot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Carry

/-!
# Fetching the remaining nine planes and the two zero extensions
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery WorkLayout

namespace Advance

variable {base w : ℕ} {work : Buffer} {heap : List Alloc} {f : Products} {j : ℕ} {s : Thread}

def carry (f : Products) (i j : ℕ) := word64 (Planes.acc (f.coeff i) (j+1) / 2^24)

def atBranch (work : Buffer) (f : Products) (i j : ℕ) : SymRegs :=
  [(4,u work.addr),(12,u (address i j)),(56,carry f i j),
   (57,part (f.coeff i) (j+1)),(58,u (j+2)),(59,past (j+2))]

theorem fetch (h : Input base w work heap f) (t : Id w) (M : Mem) (hj : j < 11)
    (hs : Abs s 56 (atLoop work f (index t) j)) :
    let P := machine base w work heap
    ∃ z, Lane P t (reads base w work) P.init M s z blank ∧
      Abs z 81 (atStore work f (index t) j) := by
  intro P
  let i := index t
  have hi : i < 61440 := index_limit h.width t
  have hc : (P.env t).code = (kernel base w).body := rfl
  have hw : (P.env t).window = 0 := window (args := [work.addr]) (heap := heap) (kernel base w) t
  obtain ⟨a,first,ha⟩ := Advance.shift (P := P) (t := t) (R := reads base w work) (M := P.init)
    (N := M) (src := 56) (dst := 56) hs hc rfl _ rfl (acc_lt f i (j+1))
  obtain ⟨b,cmp,hb⟩ := straight (P := P) (t := t) (R := reads base w work) (M := P.init) (N := M)
    ha hc hw 1 [] (atBranch work f i j) rfl ⟨rfl,rfl,rfl,rfl,rfl,congrArg some (bounds hj),trivial⟩
  by_cases h' : j+2 < 11
  · have no : past (j+2) = 0 := ite_eq_right (by omega)
    obtain ⟨c,skip,ht⟩ := fall (P := P) (t := t) (R := reads base w work) (M := P.init)
      (N := M) (p := 59) (dest := 81) hb hc rfl (congrArg some no)
    let pos := ptr work (low32 (u (address i j) + 2048))
    have hp : pos = ptr work (u (address i (j+2))) :=
      congrArg (ptr work) (plus (j := j) (k := 2) hi (by omega))
    have hm : address (index t) (j+2) < 675840 :=
      lt_of_lt_of_le (address_pitch base (WorkLayout.index_lt t) h') (pitch_le base h.width)
    obtain ⟨x,y⟩ := loads (a := off pos (4*(2*pitch base w)))
      (b := off pos (4*(3*pitch base w))) h t h'
      (by rw [hp,offset hm,off_eq]) (by rw [hp,offset hm,off_eq])
    let total := signed (combine (u (f.main i (j+2)).val) (u (f.aux i (j+2)).val)) + carry f i j
    obtain ⟨z,more,hz⟩ := straight (P := P) (t := t) (R := reads base w work) (M := P.init)
      (N := M) ht hc hw 22 [u (f.main i (j+2)).val,u (f.aux i (j+2)).val]
      [(4,u work.addr),(12,u (address i j)),(56,total),
        (57,part (f.coeff i) (j+1)),(58,u (j+2))]
      rfl ⟨x,y,rfl,rfl,rfl,rfl,rfl,trivial⟩
    have eq : total = word64 (Planes.acc (f.coeff i) (j+2)) := by
      unfold total carry
      rw [signed_coeff f i (j+2),word_add,Planes.acc.eq_2 _ (j+1),Planes.input,ite_eq_left h']
    rw [eq] at hz
    exact ⟨z,first.before (cmp.before (skip.before more)),hz⟩
  · have yes : past (j+2) ≠ 0 := by
      rw [past,ite_eq_left (by omega)]
      decide
    obtain ⟨z,jump,hz⟩ := taken (P := P) (t := t) (R := reads base w work) (M := P.init)
      (N := M) (p := 59) (dest := 81) hb hc rfl rfl yes
    have eq : carry f i j = word64 (Planes.acc (f.coeff i) (j+2)) := by
      rw [Planes.acc.eq_2 _ (j+1),Planes.input,ite_eq_right h',add_zero];rfl
    refine ⟨z,first.before (cmp.before jump),hz.sub (Live.sub ?_)⟩
    exact ⟨rfl,rfl,congrArg some eq,rfl,rfl,trivial⟩

end Advance

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
