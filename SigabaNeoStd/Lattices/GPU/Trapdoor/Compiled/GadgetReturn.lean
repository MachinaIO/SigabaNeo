import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetUpdate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDigitStore
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStart

/-!
# Range check and final store of the signed remainder

The comparison adds the signed bound to the pair of accumulator words.
The high word of the sum is zero, so the low word decides the test.
This covers the width-one profile, which reaches this point immediately
after the lift.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Return
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 6500000

open Entry (Params Id machine coeff lane)
open SigabaNeo.Lattices.Trapdoor.MP12 Geometric
open LiftFix (lo hi Yields)
open Distance.Trace (block enter push)
open LoopState (early descending)

variable {p : Params} {t : Id p} {s : Thread} {R : WriteSet} {M N : Mem}
  {d : LoopState} {i k : ℕ} {v : ZMod 2013265921} {x j : ℤ}

open Entry (Active launch)
open Row (span word)

private theorem check {a b w : ℕ} (ha : a ≤ 2*limit b) :
    Yields (((kernel b w).body.drop 2727).take 8) [(2417,a),(2421,0)] [(2432,0)] := by
  have hb := limit_le b
  have gt : (AluOp.setp .gt 64 false).apply [a,2*limit b] = 0 := by
    simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,decide_eq_true_eq]
    split_ifs <;> omega
  refine Yields.alu (ws := [0,0]) (v := 1) rfl rfl rfl rfl ?_
  refine Yields.alu (ws := [0,0]) (v := 0) rfl rfl rfl rfl ?_
  refine Yields.alu (ws := [4294967295,0,0]) (v := 0) rfl rfl rfl rfl ?_
  refine Yields.alu (ws := [a,2*limit b]) rfl rfl rfl gt ?_
  exact ⟨_,rfl,rfl,trivial⟩

private theorem guard (hx : |x| ≤ (limit p.base : ℤ))
    (hs : Abs s 2716 (Context.loop t (descending p 0 x v) k)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧
      Abs z 2736 ((116,u (lo x))::Context.complete t 0 1) := by
  let n := limit p.base
  let m := (x+n).toNat
  have lim : n ≤ 2^40 := limit_le _
  have rng : - (n:ℤ) ≤ x ∧ x ≤ n := abs_le.mp hx
  have small : m ≤ 2*n := by dsimp [m]; omega
  have pair := Update.add_word x (a := n) (by omega)
  have val := Update.words_small (X := x+n) (m := m) (by dsimp [m]; omega) (by omega)
  rw [val.1,val.2] at pair
  let W := fun i => decide (i = 145 ∨ 2417 ≤ i)
  have r := enter (P := machine p) (t := t) (R := R) (M := M) (N := N) W hs
    (ρ := Update.pair x) ⟨Hint.lo_lt _,Hint.hi_lt _,trivial⟩ (by live)
  have a := r.segment (Entry.code t) 11 rfl (σ := [(2417,m),(2421,0)])
    ⟨_,rfl,congrArg some pair.1,congrArg some pair.2,trivial⟩
  have b := a.segment (Entry.code t) 8 rfl (check small)
  have c := b.fall (Entry.code t) (p := 2432) (dest := 30) rfl rfl
  have keep : Abs s 2716 ((116,u (lo x))::Context.complete t 0 1) := hs.sub (Live.sub (by live))
  exact (c.keep (σ := []) trivial).leave trivial keep (by
    simp [W,Context.complete,Context.destination,Entry.initial])

theorem last (fit : p.out.Fits p.heap (span p.width))
    (admit : (launch p).Admits (kernel p.base p.width))
    (a : Active t) (pos : 0 < p.width) (hx : |x| ≤ (limit p.base : ℤ))
    (mem : lane t = 0 → p.out.initialized N 8 (word t 0) (ofInt 64 x))
    (hs : Abs s 2716 (Context.loop t (descending p 0 x v) k)) :
    ∃ z, Lane (machine p) t R M N s z (DigitStore.target t 0) ∧
      Abs z 30 (Context.complete t 0 0) := by
  obtain ⟨u₁,l,hu⟩ := guard (R := R) (M := M) (N := N) hx hs
  obtain ⟨y,m,hy⟩ := straight (R := R) (M := M) (N := N) hu (Entry.code t)
    (Entry.window t) 4 [] ((2435,if lane t = 0 then 0 else 1)::(116,u (lo x))::
      Context.complete t 0 0) rfl ⟨congrArg some (by
        rw [Entry.leader]; exact DigitStore.leaderWord t),by live⟩
  have code : (kernel p.base p.width).body[2740]? = some (some (2435,true),.bra 30) := rfl
  by_cases lead : lane t = 0
  · rw [DigitStore.target,ite_eq_left lead]
    rw [ite_eq_left lead] at hy
    obtain ⟨z,n,hz⟩ := fall (R := R) (M := M) (N := N) hy (Entry.code t) code rfl
    have room := Row.word_fits a pos (Nat.le_refl _)
    obtain ⟨b,q,hb⟩ := DigitStore.put (R := R) (M := M) (N := N) (t := t)
      (a := .disp 22 64 0) (b := 116) fit admit room rfl rfl rfl (mem lead) hz
    obtain ⟨c,o,hc⟩ := branch (R := blank) (M := M) (N := N) (dest := 30) hb (Entry.code t) rfl rfl
    have e := q.follow o (fun _ h => h.elim) (fun _ _ h => h)
    simp only [blank,or_false] at e
    exact ⟨c,l.before (m.before (n.before e)),hc.sub (Live.sub (by live))⟩
  · rw [DigitStore.target,ite_eq_right lead]
    rw [ite_eq_right lead] at hy
    obtain ⟨z,n,hz⟩ := taken (R := R) (M := M) (N := N) (v := 1) hy (Entry.code t) code rfl (by decide)
    exact ⟨z,l.before (m.before n),hz.sub (Live.sub (by live))⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Return
