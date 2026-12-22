import ExpLUT.InitNarrow
import ExpLUT.InitDual
import ExpLUT.InitWriteProof
import ExpLUT.InitControl

/-! A checked abstract step simulates one to three concrete instructions,
uniformly for any concrete coefficients satisfying its word types. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify
variable {l : Lane} {c : Context} {m m₀ : Bytes} {s : State} {x : Data} {f : Replay.Frame}
  {p d e : Nat} {off : Int} {z : Step}


theorem Link.step_ok (h : Link l c m₀ s x m f) {line : Guard Reg × Instr Reg}
    (fetch : l.body[s.pc]? = some line)
    (ok : decodeStep c l.body.toArray s line = some z) : Progress l c m₀ x m f z := by
  unfold decodeStep at ok
  split at ok
  · exact h.arith fetch ok
  · cases ok
    have args : ABI l.a l.p (l.w m) := abi h.region.fits h.fresh
    exact h.cycle (args.third.cycle _ _) fetch
      (by simp [Holds,Bank.base,Nat.mod_eq_of_lt h.region.fits.2.2.1]) rfl
  · cases ok
    have args : ABI l.a l.p (l.w m) := abi h.region.fits h.fresh
    exact h.cycle (args.fourth.cycle _ _) fetch
      (by simp [Holds,Bank.base,Nat.mod_eq_of_lt h.region.fits.2.2.2]) rfl
  · exact h.privateRead fetch ok
  · exact h.save fetch ok
  · exact h.dual fetch ok
  · exact h.savePair fetch ok
  · exact h.read fetch ok
  · exact h.narrow (high := none) fetch ok
  · next d e p off => exact h.narrow (high := some e) fetch ok
  · exact h.write fetch ok
  · next pc =>
      cases ok
      refine ⟨{f with pc},m,1,le_rfl,?_,fun n => ?_⟩
      · exact h.renew rfl h.regs_eq h.types
      exact jump (by rw [h.pc]; exact fetch)
  · exact h.cond fetch ok
  contradiction

end Verify
end ExpLUT.InitPTX
