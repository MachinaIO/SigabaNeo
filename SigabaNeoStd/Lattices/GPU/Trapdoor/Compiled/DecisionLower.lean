import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionStack
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionSub
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionCmp
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFilter

/-!
# From the stack comparison to the filter result

Only the leader reads the stack. All eight words of the lower endpoint
are replaced, while the second array and global inputs remain available.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4400000

variable {base w : ℕ} {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
variable {a : Request} {s : Thread} {m : Mem} {x y : ℕ} {acc : ℕ}

theorem lastWord (h : Prepared base w key draw work coins heap f a)
    (hs : Abs s 861 (subtracted x y acc)) :
    ∃ z, Lane (machine base w key draw work coins heap) threadZero stable
      (start base w key draw work coins heap f) (Stack.image (x-256) 256 m) s z (Stack.field 7) ∧
      Abs z 864 (convertIn x y acc (u coins.addr)) := by
  let P := machine base w key draw work coins heap
  have dev := layout base w key draw work coins heap
  have arg := (paramAt h (i := 3) (by decide)).transport (N := start base w key draw work coins heap f)
    args_stable (fun _ _ => rfl)
  have put := Stack.storeLeft base w key draw work coins heap (x-256) m 7 (by decide)
  obtain ⟨z,k,hz⟩ := Block.block (P := P) (t := threadZero) (R := stable)
    (M := start base w key draw work coins heap f) (N := Stack.image (x-256) 256 m)
    hs (dev.code _) (dev.window _) 3 [u coins.addr] [Stack.field 7]
    (convertIn x y acc (u coins.addr)) rfl
    (by rintro _ (⟨_,_,rfl⟩|e); exact id; exact e.elim)
    ⟨arg,put,by live⟩
  simp only [written,blank,or_false] at k
  exact ⟨z,k,hz⟩

theorem revise (h : Prepared base w key draw work coins heap f a)
    (hx : x < 2^230) (align : x % 2^64 = 0)
    (hs : Abs s (if x < 256 then 824 else 835) (added x y acc 1572864 1572896)) :
    ∃ z, Lane (machine base w key draw work coins heap) threadZero stable
      (start base w key draw work coins heap f) (Stack.image (x-256) 256 m) s z Stack.left ∧
      Abs z 864 (convertIn x y acc (u coins.addr)) := by
  let P := machine base w key draw work coins heap
  let B := start base w key draw work coins heap f
  obtain ⟨b,r,hb⟩ := subRun (base := base) (w := w) (key := key) (draw := draw) (work := work) (coins := coins)
    (heap := heap) (M := B) (m := m) hx align hs
  obtain ⟨z,t,hz⟩ := lastWord (m := m) h hb
  have live : Lane P threadZero stable B (Stack.image (x-256) 256 m)
      s b (written [Stack.field 0,Stack.field 1,Stack.field 2,Stack.field 3,Stack.field 4,
      Stack.field 5,Stack.field 6]) :=
    Block.Spec.inputs r (fun _ k => k.elim)
  have all := live.append t (fun l a =>
    Stack.left_free l (by simp only [Stack.left,written,blank,or_false] at *; tauto))
  refine ⟨z,?_,hz⟩
  convert all using 1
  funext l
  simp only [Stack.left,written,blank,or_false,or_assoc]

theorem testBounds (h : Prepared base w key draw work coins heap f a)
    (hx : x < 2^230) (hy : y < 2^230) (align : x % 2^64 = 0)
    (hs : Abs s 811 ((725,8)::added x y acc 1572864 1572896)) :
    ∃ z, Lane (machine base w key draw work coins heap) threadZero externalByte
      (Stack.image x 256 (start base w key draw work coins heap f)) (Stack.image (x-256) 256 m)
      s z Stack.left ∧ Abs z 964 (filterOut x y acc a) := by
  let P := machine base w key draw work coins heap
  let B := start base w key draw work coins heap f
  let F := Stack.image (x-256) 256 m
  have dev := layout base w key draw work coins heap
  obtain ⟨b,r,hb⟩ := compareRun (base := base) (w := w) (key := key) (draw := draw) (work := work) (coins := coins)
    (heap := heap) (m := B) (N := F) hx hs
  obtain ⟨c,u,hc⟩ := revise (m := m) h hx align hb
  obtain ⟨d,k,hd⟩ := convertRun (R := stable) (M := B) (N := F) (dev.code threadZero)
    (dev.window threadZero) hx hy hc
  obtain ⟨z,t,hz⟩ := filterRun (N := F) h hx hy hd
  have next := u.after (k.before t) Stack.left_free
  have read : Lane P threadZero stable (Stack.image x 256 B) F b z Stack.left :=
    Block.Spec.change next ⟨fun _ _ => rfl,fun l hl =>
      Stack.outside _ _ _ l (fun here => (Stack.privateByte here).1 hl)⟩ (.refl _)
  exact ⟨z,r.before (Block.Spec.inputs read stable_ext),hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
