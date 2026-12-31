import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionRequest

/-!
# The proposal status gate at the start of the decision by the leader
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
variable {a : Request} {s : Thread} {N : Mem}

theorem enter (h : Prepared key draw work coins heap f a) (hs : Abs s 292 (frameRegs key draw f)) :
    ∃ z, Lane (machine key draw work coins heap) threadZero stable
      (start key draw work coins heap f) N s z blank ∧
      Abs z (if a.status = 0 then 295 else 700) (frameRegs key draw f) := by
  let P := machine key draw work coins heap
  let m := start key draw work coins heap f
  have dev := layout key draw work coins heap
  have hc := dev.code threadZero
  have lt : a.status < 2^32 := h.current.1
  have test : ne a.status = if a.status = 0 then 0 else 1 := by
    rw [ne,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt lt]
    rfl
  obtain ⟨b,pre,hb⟩ := straight (P := P) (t := threadZero) (R := stable) (M := m) (N := N)
    hs hc (dev.window threadZero) 2 [u a.status] ((288,ne a.status)::frameRegs key draw f) rfl
    ⟨readStatus h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    trivial⟩
  rw [test] at hb
  split <;> rename_i e
  · rw [ite_eq_left e] at hb
    obtain ⟨z,r,hz⟩ := fall (R := stable) (M := m) (N := N) hb hc (dest := 700)
      (p := 288) rfl rfl
    exact ⟨z,pre.before r,hz.sub (Live.sub ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    trivial⟩)⟩
  · rw [ite_eq_right e] at hb
    obtain ⟨z,r,hz⟩ := taken (R := stable) (M := m) (N := N) hb hc (dest := 700)
      (p := 288) (v := 1) rfl rfl (by decide)
    exact ⟨z,pre.before r,hz.sub (Live.sub ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    trivial⟩)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
