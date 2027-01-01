import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionStack

/-!
# From the proposal gate to the comparison of the two local arrays
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4400000

variable {base w : ℕ} {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
variable {a : Request} {s : Thread} {m : Mem}

/-- The pointers to the local arrays, and all registers kept for a possible tie. -/
def liveWords (base : ℕ) (v : ℤ) (y : ℕ) :=
  added (initialWord base v) y (scaled base v) 1572864 1572896

def Data.tail (f : Data) (base : ℕ) (a : Request) := tailWord (initialWord base (f.total base)) a.row 0

theorem beginComparison (h : Prepared base w key draw work coins heap f a) (ok : a.status = 0)
    (hb : initialWord base (f.total base) < 2^256) (hx : initialWord base (f.total base) < 2^230)
    (hs : Abs s 561 (frameRegs base w work f)) :
    ∃ z, Lane (machine base w key draw work coins heap) threadZero stable
        (start base w key draw work coins heap f) (staged base (f.total base) m) s z Stack.both ∧
      Abs z 811 ((725,8)::liveWords base (f.total base) (f.tail base a)) := by
  let P := machine base w key draw work coins heap
  let M := start base w key draw work coins heap f
  let F := staged base (f.total base) m
  have dev := layout base w key draw work coins heap
  have hc := dev.code threadZero
  have hw := dev.window threadZero
  obtain ⟨b,pre,ht⟩ := flag (m := m) h ok hb hs
  rw [tooLarge,ite_eq_left hx] at ht
  obtain ⟨c,r,hc'⟩ := fall (R := stable) (M := M) (N := F)
    ht hc (dest := 611) (p := 565) rfl rfl
  obtain ⟨d,jump,hd'⟩ := branch (R := stable) (M := M) (N := F) hc' hc
    (dest := 617) (g := none) rfl rfl
  have arg := (paramAt h (i := 0) (by decide)).transport (N := M) args_stable (fun _ _ => rfl)
  obtain ⟨e,load,he⟩ := straight (P := P) (t := threadZero) (R := stable) (M := M) (N := F)
    hd' hc hw 4 [u key.addr,u a.row] (mulStart a.row (initialWord base (f.total base))
      (scaled base (f.total base)) 1572864 1572896) rfl
    ⟨arg,Immediate.add h.flagFits rfl ⟨readRow h,by live⟩⟩
  obtain ⟨u,arith,hu⟩ := upper (W := stable) (M := M) (N := F) hc hw h.radius hx
    (aligned _ _) he
  obtain ⟨z,init,hz⟩ := slack (base := base) (w := w) (key := key) (draw := draw) (work := work) (coins := coins)
    (heap := heap) (M := M) (m := m) hu
  have cont := r.before (jump.before (load.before arith))
  have first := pre.after cont Stack.left_free
  exact ⟨z,first.follow init (fun _ e => e.elim) (fun _ _ e => e.elim),hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
