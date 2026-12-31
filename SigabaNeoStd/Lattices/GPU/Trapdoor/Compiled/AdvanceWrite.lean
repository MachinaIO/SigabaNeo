import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AdvanceBoot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Carry

/-!
# Storing a signed digit and testing the back edge
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery WorkLayout

namespace Advance

variable {base w : ℕ} {work : Buffer} {heap : List Alloc} {f : Products} {j : ℕ} {s : Thread}

def afterStore (work : Buffer) (f : Products) (i j : ℕ) : SymRegs :=
  (100,again j)::atLoop work f i (j+1)

theorem store (h : Input base w work heap f) (t : Id w) (hj : j < 11)
    (hs : Abs s 81 (atStore work f (index t) j)) :
    let P := machine base w work heap
    ∃ z, Lane P t (reads base w work) P.init (work.image 4 (values base w f.next)) s z (cells base w work (index t) j) ∧
      Abs z 106 (afterStore work f (index t) j) := by
  intro P
  let i := index t
  let r := f.coeff i
  let M := work.image 4 (values base w f.next)
  have hi : i < 61440 := index_limit h.width t
  have hc : (P.env t).code = (kernel base w).body := rfl
  have hw : (P.env t).window = 0 := window (args := [work.addr]) (heap := heap) (kernel base w) t
  obtain ⟨a,first,ha⟩ := straight (P := P) (t := t) (R := reads base w work) (M := P.init) (N := M)
    hs hc hw 9 [] [(4,u work.addr),(12,u (address i j)),(56,word64 (Planes.acc r (j+2))),
      (58,u (j+2)),(81,part r (j+2)),(86,u (Planes.word r j).toNat),(87,last j),
      (89,flag (Planes.word r j))] rfl
    ⟨rfl,rfl,rfl,rfl,rfl,congrArg some (merge_eq r j),congrArg some (eq_last hj),
      congrArg some (top_eq r j),trivial⟩
  obtain ⟨b,test,hb⟩ := bitTest (P := P) (t := t) (R := reads base w work) (M := P.init)
    (N := M) (src := 89) (dst := 90) (b := flag (Planes.word r j)) ha hc rfl rfl
      (by unfold flag;split <;> simp)
  obtain ⟨c,check,hc'⟩ := straight (P := P) (t := t) (R := reads base w work) (M := P.init)
    (N := M) hb hc hw 1 [] [(4,u work.addr),(12,u (address i j)),(56,word64 (Planes.acc r (j+2))),
      (58,u (j+2)),(81,part r (j+2)),(86,u (Planes.word r j).toNat),(91,neg r j)] rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,congrArg some (negate r j),trivial⟩
  have swapped (p : ℕ) : low32 ((if neg r j = 0 then u (Planes.word r j).toNat
      else low32 (u (Planes.word r j).toNat ||| 4278190080)) +
      (if neg r j = 0 then 0 else u p)) = encode (u (Planes.word r j).toNat) (neg r j) p := by
    rw [encode,UInt64.add_comm]
  have paired := pair (base := base) h.width h.fits (by omega) h.admit rfl f.next t hj rfl
    ((congrArg UInt64.toNat (swapped _)).trans (encode_eq r j (by decide)))
    ((congrArg UInt64.toNat (swapped _)).trans (encode_eq r j (by decide)))
  have apart : ∀ l, written (fields base w work i j) l → ¬reads base w work l := by
    rw [written_fields]
    exact fun l e => free (WorkLayout.index_lt t) le_rfl l ⟨j,hj,e⟩
  obtain ⟨z,out,hz⟩ := block (P := P) (t := t) (R := reads base w work) (M := P.init) (N := M)
    hc' hc hw 14 [] (fields base w work i j) (afterStore work f i j) rfl apart
    ⟨paired.low,paired.high,congrArg some (repeat_test hj),rfl,
      congrArg some (plus (j := j) (k := 1) hi (by omega)),rfl,rfl,congrArg some (next hj),trivial⟩
  rw [written_fields] at out
  exact ⟨z,first.before (test.before (check.before out)),hz⟩

end Advance

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
