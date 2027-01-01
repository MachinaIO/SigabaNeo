import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionBlock
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionRequest

/-!
# The proposal status gate at the start of the decision by the leader
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4400000

variable {base w : ℕ} {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
variable {a : Request} {s : Thread} {N : Mem}

theorem enter (h : Prepared base w key draw work coins heap f a) (hs : Abs s 561 (frameRegs base w work f)) :
    ∃ z, Lane (machine base w key draw work coins heap) threadZero stable
      (start base w key draw work coins heap f) N s z blank ∧
      Abs z (if a.status = 0 then 567 else 1003) (frameRegs base w work f) := by
  let P := machine base w key draw work coins heap
  let m := start base w key draw work coins heap f
  have dev := layout base w key draw work coins heap
  have hc := dev.code threadZero
  have lt : a.status < 2^32 := h.current.1
  have test : ne a.status = if a.status = 0 then 0 else 1 := by
    rw [ne,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt lt]
    rfl
  have arg := (paramAt h (i := 1) (by decide)).transport (N := m) args_stable (fun _ _ => rfl)
  obtain ⟨b,pre,hb⟩ := straight (P := P) (t := threadZero) (R := stable) (M := m) (N := N)
    hs hc (dev.window threadZero) 5 [u draw.addr,u a.status] ((531,ne a.status)::frameRegs base w work f) rfl
    ⟨arg,Immediate.add h.drawFits rfl ⟨readStatus h,by live⟩⟩
  rw [test] at hb
  split <;> rename_i e
  · rw [ite_eq_left e] at hb
    obtain ⟨z,r,hz⟩ := fall (R := stable) (M := m) (N := N) hb hc (dest := 1003)
      (p := 531) rfl rfl
    exact ⟨z,pre.before r,hz.sub (Live.sub (by live))⟩
  · rw [ite_eq_right e] at hb
    obtain ⟨z,r,hz⟩ := taken (R := stable) (M := m) (N := N) hb hc (dest := 1003)
      (p := 531) (v := 1) rfl rfl (by decide)
    exact ⟨z,pre.before r,hz.sub (Live.sub (by live))⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
