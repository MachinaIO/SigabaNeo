import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitAdd
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitBoot

/-!
# Joining the high and low components at the image address
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open WorkLayout
open NormV (reads save)
open Refill (liveAt)

variable {w base : ℕ} {draw work : Buffer} {heap : List Alloc} {d : Data}
    {T : Type} {P : Machine T} {t : T} {s : Thread} {M N : Mem} {R : WriteSet}
    {f : Form} {x y : ℤ} {j : NormV.Id w}

def scaled (base : ℕ) (y : ℤ) := y * 2^Decision.shift base

def prepared (base : ℕ) (draw : Buffer) (j : NormV.Id w) (x y : ℤ) :=
  (61,u (lo (scaled base y)))::(60,u (hi (scaled base y)))::imageRow draw w j x y

theorem shift (hc : (P.env t).code = (program f base w).body) (hw : (P.env t).window = 0)
    (hs : Abs s 54 (imageRow draw w j x y)) (hy : |y| < 2^63) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 59 (prepared base draw j x y) := by
  obtain ⟨a,r,ha⟩ := sign (R := R) (M := M) (N := N) (src := 56) (dst := 57) hs hc rfl rfl hy
  have bound := Decision.shift_le base
  have small : Decision.shift base < 2^64 := by omega
  obtain ⟨z,p,hz⟩ := straight (R := R) (M := M) (N := N) ha hc hw 4 []
    (prepared base draw j x y) rfl (by
      refine Immediate.step (k := 64-Decision.shift base) (x := u (lo y)) (by omega) rfl
        (v := shrw 64 (u (lo y)) (u (64-Decision.shift base))) rfl ?_
      refine Immediate.step (x := u (hi y)) small rfl
        (v := shl64 (u (hi y)) (u (Decision.shift base))) rfl ?_
      refine Immediate.alu rfl ?_
      refine Immediate.step (x := u (lo y)) small rfl
        (v := shl64 (u (lo y)) (u (Decision.shift base))) rfl ?_
      exact ⟨congrArg some (left y bound),congrArg some (join y bound),
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact ⟨z,r.before p,hz⟩

def pointer (draw : Buffer) (j : NormV.Id w) := u draw.addr + wide (u (index j)) 16

theorem setup (hc : (P.env t).code = (program f base w).body) (hw : (P.env t).window = 0)
    {a b : Values} (hs : Abs s 59 (prepared base draw j (a j.2.val) (b j.2.val))) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pairStart f)
      (beforeAdd f a b (j.1.val%(4*w)) j.2.val (pointer draw j) (scaled base (b j.2.val))) := by
  cases f
  · exact straight hs hc hw 2 [] _ rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  all_goals
    exact straight hs hc hw 3 [] _ rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem assembled (h : Input base w draw work heap d) (j : NormV.Id w) (N : Mem) :
    let P := machine base w draw work heap
    ∃ z, Lane P j (reads base w draw work) P.init N (P.env j).start z blank ∧
      Abs z (storeAt (form base))
        (merged (form base) (atBlock d.low w j.1) (atBlock d.high w j.1)
          (j.1.val%(4*w)) j.2.val (pointer draw j) (scaled base (d.high.image (index j)))) := by
  intro P
  have hc : (P.env j).code = (kernel base w).body := rfl
  have hw : (P.env j).window = 0 :=
    window (args := [draw.addr,work.addr]) (heap := heap) (kernel base w) j
  obtain ⟨s,r,hs⟩ := recoverBoth h j N
  obtain ⟨a,p,ha⟩ := shift (R := reads base w draw work) (M := P.init) (N := N) hc hw hs
    (bound d.high _)
  obtain ⟨b,q,hb⟩ := setup (R := reads base w draw work) (M := P.init) (N := N)
    (a := atBlock d.low w j.1) (b := atBlock d.high w j.1) (j := j) hc hw (draw := draw) ha
  obtain ⟨z,r',hz⟩ := add (R := reads base w draw work) (M := P.init) (N := N) hc hb
  exact ⟨z,r.before (p.before (q.before r')),hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
