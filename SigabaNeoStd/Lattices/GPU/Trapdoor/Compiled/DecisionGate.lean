import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionThreshold
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionEnter

/-!
# Eight shifted pairs and the retry test
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Refill.Pair
variable {base w : ℕ} {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
  {a : Request} {s : Thread} {m : Mem}

def staged (base : ℕ) (v : ℤ) (m : Mem) := Stack.image (initialWord base v) 256 m

def opened (base : ℕ) (v : ℤ) :=
  mulKeep (initialWord base v) (scaled base v) 1572864 1572896

theorem flag (h : Prepared base w key draw work coins heap f a) (ok : a.status = 0)
    (hb : initialWord base (f.total base) < 2^256) (hs : Abs s 561 (frameRegs base w work f)) :
    ∃ z, Lane (machine base w key draw work coins heap) threadZero stable
        (start base w key draw work coins heap f) (staged base (f.total base) m) s z Stack.left ∧
      Abs z 609 ((565,tooLarge (initialWord base (f.total base)))::opened base (f.total base)) := by
  let P := machine base w key draw work coins heap
  let M := start base w key draw work coins heap f
  let F := staged base (f.total base) m
  have dev := layout base w key draw work coins heap
  obtain ⟨b,pre,hb'⟩ := enter (N := F) h hs
  rw [ite_eq_left ok] at hb'
  let X := scaled base (f.total base)
  let U (i : ℕ) := low32 (cut (Refill.Pair.pair X (i+2)) (Decision.shift base))
  have eq (i : ℕ) : U i = u (Fixed.word (initialWord base (f.total base)) i) :=
    pick base (f.total base) i
  have fit : Decision.shift base < 2^64 := lt_of_le_of_lt (Decision.shift_le _) (by decide)
  have inputs : Abs b 567 ((6,1572864)::(7,1572896)::sumWords X) :=
    hb'.sub (Live.sub (by live))
  obtain ⟨z,wr,hz⟩ := Block.block (P := P) (t := threadZero) (R := blank) (M := M) (N := F)
    inputs (dev.code _) (dev.window _) 42 []
    [Stack.field 0,Stack.field 1,Stack.field 2,Stack.field 3,Stack.field 4,
      Stack.field 5,Stack.field 6,Stack.field 7]
    ((565,tooLarge (initialWord base (f.total base)))::opened base (f.total base)) rfl
    (fun _ _ e => e.elim) (by
      refine Immediate.alu (v := half X 2) rfl ?_
      refine Immediate.alu (v := half X 3) rfl ?_
      refine Immediate.alu (v := Refill.Pair.pair X 2) rfl ?_
      refine Immediate.step (v := cut (Refill.Pair.pair X 2) (Decision.shift base)) fit rfl rfl ?_
      refine Immediate.alu (v := u (Fixed.word (initialWord base (f.total base)) 0))
        (congrArg some (eq 0)) ⟨?_,?_⟩
      · exact Stack.storeLeft base w key draw work coins heap (initialWord base (f.total base)) m 0 (by decide)
      refine Immediate.alu (v := half X 4) rfl ?_
      refine Immediate.alu (v := Refill.Pair.pair X 3) rfl ?_
      refine Immediate.step (v := cut (Refill.Pair.pair X 3) (Decision.shift base)) fit rfl rfl ?_
      refine Immediate.alu (v := u (Fixed.word (initialWord base (f.total base)) 1))
        (congrArg some (eq 1)) ⟨?_,?_⟩
      · exact Stack.storeLeft base w key draw work coins heap (initialWord base (f.total base)) m 1 (by decide)
      refine Immediate.alu (v := half X 5) rfl ?_
      refine Immediate.alu (v := Refill.Pair.pair X 4) rfl ?_
      refine Immediate.step (v := cut (Refill.Pair.pair X 4) (Decision.shift base)) fit rfl rfl ?_
      refine Immediate.alu (v := u (Fixed.word (initialWord base (f.total base)) 2))
        (congrArg some (eq 2)) ⟨?_,?_⟩
      · exact Stack.storeLeft base w key draw work coins heap (initialWord base (f.total base)) m 2 (by decide)
      refine Immediate.alu (v := half X 6) rfl ?_
      refine Immediate.alu (v := Refill.Pair.pair X 5) rfl ?_
      refine Immediate.step (v := cut (Refill.Pair.pair X 5) (Decision.shift base)) fit rfl rfl ?_
      refine Immediate.alu (v := u (Fixed.word (initialWord base (f.total base)) 3))
        (congrArg some (eq 3)) ⟨?_,?_⟩
      · exact Stack.storeLeft base w key draw work coins heap (initialWord base (f.total base)) m 3 (by decide)
      refine Immediate.alu (v := half X 7) rfl ?_
      refine Immediate.alu (v := Refill.Pair.pair X 6) rfl ?_
      refine Immediate.step (v := cut (Refill.Pair.pair X 6) (Decision.shift base)) fit rfl rfl ?_
      refine Immediate.alu (v := u (Fixed.word (initialWord base (f.total base)) 4))
        (congrArg some (eq 4)) ⟨?_,?_⟩
      · exact Stack.storeLeft base w key draw work coins heap (initialWord base (f.total base)) m 4 (by decide)
      refine Immediate.alu (v := half X 8) rfl ?_
      refine Immediate.alu (v := Refill.Pair.pair X 7) rfl ?_
      refine Immediate.step (v := cut (Refill.Pair.pair X 7) (Decision.shift base)) fit rfl rfl ?_
      refine Immediate.alu (v := u (Fixed.word (initialWord base (f.total base)) 5))
        (congrArg some (eq 5)) ⟨?_,?_⟩
      · exact Stack.storeLeft base w key draw work coins heap (initialWord base (f.total base)) m 5 (by decide)
      refine Immediate.alu (v := half X 9) rfl ?_
      refine Immediate.alu (v := Refill.Pair.pair X 8) rfl ?_
      refine Immediate.step (v := cut (Refill.Pair.pair X 8) (Decision.shift base)) fit rfl rfl ?_
      refine Immediate.alu (v := u (Fixed.word (initialWord base (f.total base)) 6))
        (congrArg some (eq 6)) ⟨?_,?_⟩
      · exact Stack.storeLeft base w key draw work coins heap (initialWord base (f.total base)) m 6 (by decide)
      refine Immediate.alu (v := half X 10) rfl ?_
      refine Immediate.alu (v := Refill.Pair.pair X 9) rfl ?_
      refine Immediate.step (v := cut (Refill.Pair.pair X 9) (Decision.shift base)) fit rfl rfl ?_
      refine Immediate.alu (v := u (Fixed.word (initialWord base (f.total base)) 7))
        (congrArg some (eq 7)) ⟨?_,?_⟩
      · exact Stack.storeLeft base w key draw work coins heap (initialWord base (f.total base)) m 7 (by decide)
      refine Immediate.alu (v := tooLarge (initialWord base (f.total base))) (congrArg some (largeTest hb)) ?_
      exact (by live))
  exact ⟨z,pre.before (Block.Spec.inputs wr (fun _ e => e.elim)),hz⟩

theorem retry (h : Prepared base w key draw work coins heap f a) (ok : a.status = 0)
    (hb : initialWord base (f.total base) < 2^256) (big : ¬initialWord base (f.total base) < 2^230)
    (hs : Abs s 561 (frameRegs base w work f)) :
    ∃ z, Lane (machine base w key draw work coins heap) threadZero stable
        (start base w key draw work coins heap f) (staged base (f.total base) m) s z Stack.left ∧
      Abs z 611 [] := by
  have dev := layout base w key draw work coins heap
  obtain ⟨z,pre,hz⟩ := flag (m := m) h ok hb hs
  rw [tooLarge,ite_eq_right big] at hz
  obtain ⟨b,jump,hb⟩ := taken (R := blank) (M := start base w key draw work coins heap f)
    (N := staged base (f.total base) m) hz (dev.code threadZero) (dest := 611) (p := 565)
    (v := 1) rfl rfl (by decide)
  have go := pre.follow jump (fun _ e => e.elim) (fun _ _ e => e.elim)
  simp only [blank,or_false] at go
  exact ⟨b,go,hb.sub fun _ _ e => nomatch e⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
