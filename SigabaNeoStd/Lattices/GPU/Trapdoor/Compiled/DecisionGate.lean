import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionThreshold
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionEnter

/-!
# First fixed-point word and the early retry branch
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
variable {a : Request} {s : Thread} {m : Mem}

def staged (v : ℤ) (m : Mem) := Stack.image (initialWord v) 256 m

theorem flag (h : Prepared key draw work coins heap f a) (ok : a.status = 0)
    (hd : 0 ≤ f.total) (hb : f.total < 2^112) (hs : Abs s 292 (frameRegs key draw f)) :
    ∃ z, Lane (machine key draw work coins heap) threadZero stable
        (start key draw work coins heap f) (staged f.total m) s z Stack.left ∧
      Abs z 304 ((289,tooLarge (initialWord f.total))::opened key draw f.total) := by
  let P := machine key draw work coins heap
  let M := start key draw work coins heap f
  let F := staged f.total m
  have dev := layout key draw work coins heap
  obtain ⟨b,pre,hb'⟩ := enter (N := F) h hs
  rw [ite_eq_left ok] at hb'
  have op : Abs b 295 (opened key draw f.total) := hb'.sub (unpack hd).sub
  have put := Stack.storeLeft key draw work coins heap (initialWord f.total) m
  obtain ⟨z,wr,hz⟩ := Block.block (P := P) (t := threadZero) (R := blank) (M := M) (N := F)
    op (dev.code _) (dev.window _) 9 []
    [Stack.field 0,Stack.field 1,Stack.field 2,Stack.field 3,Stack.field 4,
      Stack.field 5,Stack.field 6,Stack.field 7]
    ((289,tooLarge (initialWord f.total))::opened key draw f.total) rfl (fun _ _ e => e.elim)
    ⟨put 0 (by decide),put 1 (by decide),put 2 (by decide),put 3 (by decide),
      put 4 (by decide),put 5 (by decide),put 6 (by decide),put 7 (by decide),
      congrArg some (largeTest (wordFits hb)),by live⟩
  exact ⟨z,pre.before (Block.Spec.inputs wr (fun _ e => e.elim)),hz⟩

theorem retry (h : Prepared key draw work coins heap f a) (ok : a.status = 0)
    (hd : 0 ≤ f.total) (hb : f.total < 2^112) (big : ¬initialWord f.total < 2^230)
    (hs : Abs s 292 (frameRegs key draw f)) :
    ∃ z, Lane (machine key draw work coins heap) threadZero stable
        (start key draw work coins heap f) (staged f.total m) s z Stack.left ∧
      Abs z 306 [(14,u draw.addr + 1880064)] := by
  have dev := layout key draw work coins heap
  obtain ⟨z,pre,hz⟩ := flag (m := m) h ok hd hb hs
  rw [tooLarge,ite_eq_right big] at hz
  obtain ⟨b,jump,hb⟩ := taken (R := blank) (M := start key draw work coins heap f)
    (N := staged f.total m) hz (dev.code threadZero) (dest := 306) (p := 289)
    (v := 1) rfl rfl (by decide)
  have go := pre.follow jump (fun _ e => e.elim) (fun _ _ e => e.elim)
  simp only [blank,or_false] at go
  exact ⟨b,go,hb.sub (Live.sub ⟨rfl,trivial⟩)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
