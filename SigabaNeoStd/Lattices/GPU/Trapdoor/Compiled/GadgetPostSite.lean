import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPostSetup
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetResidue
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Immediate

/-!
# One row of the output loop

The output pointer is relative to the end of the perturbation prefix.
The work pointer is relative to the first of two scratch planes. The
decoded displacements select the third and fourth planes of the layout.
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

open Distance.Trace (enter)
open WorkLayout (pitch_le)
open Recovery (corrections)

/-- The array of work cells produced for digit d. -/
def Reduced (p : Params) (k : ℕ) (N : Mem) (i : ℕ) (d : ℤ) :=
  ∀ j < corrections p.base p.width, p.work.initialized N 4 (index p k i j)
    (d % Roots.modulus (decide (j = 1))).toNat

structure Data (t : Id p) (M N : Mem) : Prop where
  apart : p.out.slot ≠ p.draw.slot
  apart_out : p.work.slot ≠ p.out.slot
  apart_draw : p.work.slot ≠ p.draw.slot
  act : Active t
  width : p.width ≤ 60
  admit : (launch p).Admits (kernel p.base p.width)
  work : p.work.Fits p.heap (span p)
  out : p.out.Fits p.heap (Row.span p.width)
  draw : p.draw.Fits p.heap (Row.span p.width)
  rows : ∀ i < p.width, ∃ (d : ℤ) (x : ℕ), (-2^63 ≤ d ∧ d < 2^63) ∧
    p.out.initialized M 8 (Row.word t i) (lo d) ∧
    p.draw.initialized M 8 (Row.word t i) x ∧ Reduced p (coeff t) N i d ∧
    p.out.initialized N 8 (Row.word t i) ((lo d+x) % 2^64)

def outBase (t : Id p) (i : ℕ) := addPtr p.out.addr (8*(coeff t+1024*i))
def workBase (t : Id p) (i : ℕ) := addPtr p.work.addr (4*(coeff t+1024*i))

def loaded (t : Id p) (i : ℕ) (d : ℤ) (x : ℕ) : SymRegs :=
  (76,u (lo d))::(75,u x)::(72,outBase t i)::pointers t i

def planes (t : Id p) (i : ℕ) (d : ℤ) (x : ℕ) : SymRegs :=
  (93,workBase t i+u (8*pitch p.base p.width))::(92,workBase t i)::loaded t i d x

theorem index_lt (a : Active t) (h : i < p.width) (hw : p.width ≤ 60) :
    Row.word t i < 2^32 := by
  unfold Active Entry.degree at a
  unfold Row.word rows
  omega

theorem out_address (t : Id p) (i : ℕ) :
    off (outBase t i) 1114112 = addPtr p.out.addr (8*Row.word t i) := by
  rw [outBase,off_eq,addPtr,addPtr,UInt64.add_assoc,← UInt64.ofNat_add]
  congr 2
  unfold Row.word rows
  omega

theorem fetch (a : Data t M N) (h : i < p.width)
    (digit : p.out.initialized M 8 (Row.word t i) (lo d))
    (noise : p.draw.initialized M 8 (Row.word t i) x) (hs : Abs s 82 (pointers t i)) :
    ∃ z, Lane (machine p) t (reads t i) M N s z blank ∧ Abs z 88 (loaded t i d x) := by
  have wo := Row.word_fits a.act h le_rfl
  have lt := index_lt a.act h a.width
  have step : 1024*i < 2^32 := by unfold Row.word at lt; omega
  have out : addPtr p.out.addr (8*coeff t)+wide (u (1024*i)) (u 8) = outBase t i := by
    rw [stride step (by decide),outBase,addPtr,addPtr,UInt64.add_assoc,← UInt64.ofNat_add,
      Nat.left_distrib]
  obtain ⟨y,l,hy⟩ := straight (R := reads t i) (M := M) (N := N) hs (Entry.code t)
    (Entry.window t) 4 [] ((74,addPtr p.draw.addr (8*Row.word t i))::(72,outBase t i)::
      pointers t i) rfl ⟨congrArg some (by rw [stride lt (by decide)]; rfl),congrArg some out,by live⟩
  obtain ⟨b,m,hb⟩ := load (t := t) (R := reads t i) (M := M) (N := N)
    (pc := 86) (a := .disp 74 64 0) (dst := 75) rfl rfl noise.1
    (read a.draw a.admit (.inr rfl) wo t (fun _ => Or.inr) noise) hy
  obtain ⟨z,n,hz⟩ := load (t := t) (R := reads t i) (M := M) (N := N)
    (pc := 87) (a := .disp 72 64 1114112) (dst := 76) rfl
    (by exact congrArg some (out_address t i)) digit.1
    (read a.out a.admit (.inr rfl) wo t (fun _ => Or.inl) digit) hb
  exact ⟨z,l.before (m.before n),hz.sub (Live.sub (by live))⟩

private theorem back (e : Row.word t i < 2^32) :
    low32 (u (Row.word t i)+u 4294828032) = u (coeff t+1024*i) := by
  rw [low32,← UInt64.ofNat_add,UInt64.toNat_ofNat']
  apply congrArg UInt64.ofNat
  unfold Row.word rows at e ⊢
  omega

private theorem primary (hd : -2^63 ≤ d ∧ d < 2^63)
    (r : Distance.Trace (machine p) t blank M N (fun v => decide (77 ≤ v)) s 88 [(76,lo d)]) :
    Distance.Trace (machine p) t blank M N (fun v => decide (77 ≤ v)) s 101
      [(89,(d % 2013265921).toNat)] := by
  let u := (AluOp.add 64).apply [Residue.remainder false true (lo d),Roots.modulus false]
  have initial : ∀ x, LiftFix.Yields (Distance.Trace.block 88 7) [(76,x)]
      [(83,(AluOp.add 64).apply [Residue.remainder false true x,Roots.modulus false])] :=
    fun _ => ⟨_,rfl,rfl,trivial⟩
  have finish : ∀ x, LiftFix.Yields (Distance.Trace.block 95 6) [(83,x)]
      [(89,Residue.remainder false false x)] := fun _ => ⟨_,rfl,rfl,trivial⟩
  have a := r.more (Entry.code t) 7 rfl (initial (lo d))
  have b := a.more (Entry.code t) 6 rfl (finish u)
  have e : Residue.remainder false false u = (d % 2013265921).toNat := Residue.residue_eq false hd
  rw [← e]
  exact b

theorem first (a : Data t M N) (h : i < p.width)
    (hd : -2^63 ≤ d ∧ d < 2^63) (res : Reduced p (coeff t) N i d) (hs : Abs s 88 (loaded t i d x)) :
    ∃ z, Lane (machine p) t blank M N s z (p.work.field 4 (residue t i 0)) ∧
      Abs z 106 (planes t i d x) := by
  let W := fun n => decide (77 ≤ n)
  let q := (d % 2013265921).toNat
  have mem : p.work.initialized N 4 (residue t i 0) q :=
    res 0 (by have := count p.base p.width; omega)
  have small : q < 2^64 := lt_trans mem.1 (by decide)
  have r := enter (P := machine p) (t := t) (R := blank) (M := M) (N := N) W hs
    (ρ := [(76,lo d)]) ⟨Hint.lo_lt _,trivial⟩ (by live)
  have b := primary hd r
  obtain ⟨y,l,hy⟩ := b.leave ⟨small,trivial⟩ hs (by simp [loaded,pointers,bases])
  have lt := index_lt a.act h a.width
  have ct : coeff t+1024*i < 2^32 := by unfold Row.word at lt; omega
  have steps : 8*pitch p.base p.width < 2^64 := by have := pitch_le p.base a.width; omega
  obtain ⟨u₁,m,hu⟩ := straight (R := blank) (M := M) (N := N) hy (Entry.code t)
    (Entry.window t) 4 [] ((89,u q)::planes t i d x) rfl (by
      refine Immediate.alu (v := u (coeff t+1024*i)) (congrArg some (back lt)) ?_
      refine Immediate.alu (v := u (4*(coeff t+1024*i))) (congrArg some (stride ct (by decide))) ?_
      refine Immediate.alu (v := workBase t i) rfl ?_
      refine Immediate.add (x := workBase t i) steps rfl ?_
      live)
  have addr : off (workBase t i) (8*pitch p.base p.width) =
      addPtr p.work.addr (4*residue t i 0) := by
    rw [off_eq,workBase,addPtr,addPtr,UInt64.add_assoc,← UInt64.ofNat_add]
    congr 2
    unfold residue index
    omega
  obtain ⟨z,n,hz⟩ := store (t := t) (R := blank) (M := M) (N := N)
    (pc := 105) (a := .disp 92 64 (.ofNat (8*pitch p.base p.width))) (b := 89)
    rfl (by exact congrArg some addr) rfl small
    (write a.work a.admit (.inl rfl) (fits a.act h (by decide)) t mem) hu
  exact ⟨z,l.before (m.before n),hz.sub (Live.sub (by live))⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
