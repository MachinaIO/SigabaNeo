import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitEmit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Immediate

/-!
# Arithmetic between consecutive reductions in norm_v_kernel
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Refill (liveAt)
open WorkLayout

variable {T : Type} {P : Machine T} {t : T} {s : Thread} {M N : Mem} {R : WriteSet}
    {base w i block : ℕ} {f : Form} {a b : Values} {p : UInt64} {v : ℤ} {work : Buffer}

theorem address (hc : (P.env t).code = (program f base w).body) (hw : (P.env t).window = 0)
    {c : NormV.Group w} (width : w ≤ 60) (hi : i < 256)
    (arg : Load (P.env t) R M (.sp .param) 8 524288 (u work.addr).toNat)
    (hs : Abs s firstResult.pc (liveAt firstResult v (gatherFrame a b (c.val%(4*w))) i)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 269 (liveAt firstResult v
      (started a b (c.val%(4*w)) (resultPtr base w work c)) i) := by
  have small : 16*pitch base w < 2^64 := by have := pitch_le base width; omega
  refine straight hs hc hw 8 [u work.addr] _ (by cases f <;> rfl) ?_
  cases f
  all_goals
    refine ⟨arg,?_⟩
    refine Immediate.add (x := u work.addr + wide (u (c.val%(4*w))) 16) small rfl ?_
    exact ⟨rfl,rfl,congrArg some (ne_eq hi),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def crossWords (a b : Values) (i : ℕ) (p : UInt64) : SymRegs :=
  let z := a i*b i
  (287,shrw 64 (u (lo z)) 63)::(286,u (lo z))::(34,u (lo (a i)))::Refill.list (later b p) i

theorem double (hc : (P.env t).code = (program f base w).body) (hw : (P.env t).window = 0)
    (hs : Abs s 272 (Refill.list (started a b block p) i))
    (ha : |a i| < 2^63) (hb : |b i| < 2^63) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z crossInput.pc (liveAt crossInput (2*a i*b i) (later b p) i) := by
  have loEq := product_lo (a i) (b i)
  obtain ⟨y,r,hy⟩ := straight (R := R) (M := M) (N := N) hs hc hw 3 []
    (crossWords a b i p) (by cases f <;> rfl)
    (by
      have shrEq := congrArg (fun x => shrw 64 x 63) loEq
      cases f <;> exact ⟨congrArg some shrEq,congrArg some loEq,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  obtain ⟨x,q,hx⟩ := mulHiSigned (R := R) (M := M) (N := N) (src := 34) (rhs := 56) (dst := 288)
    hy hc (by cases f <;> rfl) rfl rfl ha hb
  rw [show 2*a i*b i = a i*b i*2^1 by ring]
  obtain ⟨z,u,hz⟩ := straight (R := R) (M := M) (N := N) hx hc hw 3 []
    (liveAt crossInput (a i*b i*2^1) (later b p) i) (by cases f <;> rfl)
    (by
      have x := left (a i*b i) (show 1 ≤ 30 by decide)
      have y := join (a i*b i) (show 1 ≤ 30 by decide)
      cases f <;> exact ⟨congrArg some x,congrArg some y,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact ⟨z,r.before (q.before u),hz⟩

theorem squareHigh (hc : (P.env t).code = (program f base w).body) (hw : (P.env t).window = 0)
    (hs : Abs s 458 (Refill.list (later b p) i)) (hb : |b i| < 2^63) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z highInput.pc (liveAt highInput (b i*b i) (later b p) i) := by
  obtain ⟨y,r,hy⟩ := squareHi (R := R) (M := M) (N := N)
    (src := 56) (dst := 483) hs hc (by cases f <;> rfl) rfl hb
  obtain ⟨z,q,hz⟩ := straight (R := R) (M := M) (N := N) hy hc hw 1 []
    (liveAt highInput (b i*b i) (later b p) i) (by cases f <;> rfl)
    (by cases f <;> exact ⟨congrArg some (product_lo _ _),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact ⟨z,r.before q,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
