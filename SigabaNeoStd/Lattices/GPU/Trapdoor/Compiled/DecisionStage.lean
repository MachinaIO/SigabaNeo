import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionStack

/-!
# From the proposal gate to the comparison of the two local arrays
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
variable {a : Request} {s : Thread} {m : Mem}

/-- The pointers to the local arrays, and all registers kept for a possible tie. -/
def liveWords (v : ℤ) (y : ℕ) :=
  added (initialWord v) y (limb v 0) (limb v 1) (limb v 10) 1572864 1572896

def Data.tail (f : Data) (a : Request) := tailWord (initialWord f.total) a.row 0

theorem beginComparison (h : Prepared key draw work coins heap f a) (ok : a.status = 0)
    (hd : 0 ≤ f.total) (hb : f.total < 2^112) (hx : initialWord f.total < 2^230)
    (hs : Abs s 292 (frameRegs key draw f)) :
    ∃ z, Lane (machine key draw work coins heap) threadZero stable
        (start key draw work coins heap f) (staged f.total m) s z Stack.both ∧
      Abs z 504 ((447,8)::liveWords f.total (f.tail a)) := by
  let P := machine key draw work coins heap
  let M := start key draw work coins heap f
  let F := staged f.total m
  have dev := layout key draw work coins heap
  have hc := dev.code threadZero
  have hw := dev.window threadZero
  obtain ⟨b,pre,ht⟩ := flag (m := m) h ok hd hb hs
  rw [tooLarge,ite_eq_left hx] at ht
  obtain ⟨c,r,hc'⟩ := fall (R := stable) (M := M) (N := F)
    ht hc (dest := 306) (p := 289) rfl rfl
  obtain ⟨d,jump,hd'⟩ := branch (R := stable) (M := M) (N := F) hc' hc
    (dest := 309) (g := none) rfl rfl
  obtain ⟨e,load,he⟩ := straight (P := P) (t := threadZero) (R := stable) (M := M) (N := F)
    hd' hc hw 1 [u a.row] (mulStart a.row (initialWord f.total)
      (limb f.total 0) (limb f.total 1) (limb f.total 10) 1572864 1572896) rfl ⟨readRow h,by live⟩
  obtain ⟨u,arith,hu⟩ := upper (W := stable) (M := M) (N := F) hc hw h.radius hx
    (aligned _) he
  obtain ⟨z,init,hz⟩ := slack (key := key) (draw := draw) (work := work) (coins := coins)
    (heap := heap) (M := M) (m := m) hu
  have cont := r.before (jump.before (load.before arith))
  have first := pre.after cont Stack.left_free
  exact ⟨z,first.follow init (fun _ e => e.elim) (fun _ _ e => e.elim),hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
