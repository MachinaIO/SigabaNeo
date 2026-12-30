import SigabaNeoStd.Lattices.GPU.Run.Residue.Read

namespace SigabaNeo.Lattices.GPU.Residue
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg}
  {WL : Loc → Prop} {s z : TState Reg} {o c a : UInt64} {i : ℕ}

structure Destination (P : Prog T Nat Nat Loc Reg) (WL : Loc → Prop) (o out : UInt64) : Prop where
  load : RdG P WL o out
  lo : WritableSlice P WL out 0 4
  hi : WritableSlice P WL (off out 4) 4 4

def Finished (P : Prog T Nat Nat Loc Reg) (WL : Loc → Prop) (s : TState Reg)
    (a : UInt64) (r : Bool × UInt64) : Prop :=
  ∃ z, Covers P WL s z 8 (splitByte r.2) ∧ Abs z 46 [(3,a),(26,(status r.1).toUInt64)]

theorem Finished.before {r : Bool × UInt64} (h : Finished P WL z a r) (p : Reach P WL s z []) :
    Finished P WL s a r := by
  obtain ⟨u,hw,ha⟩ := h
  exact ⟨u,hw.before p,ha⟩

theorem success {x : ℕ} {out : UInt64} (hc : (P.env default).code = code)
    (d : Destination P WL o out) (h : Abs s 33 [(20,UInt64.ofNat x),(5,o),(3,a)]) :
    Finished P WL s a (true,result x) := by
  let u := UInt64.ofNat x
  let f := splitByte (result x)
  obtain ⟨_,r₁,h₁⟩ := h.block hc 6 [out] [(3,a),(28,out),(20,u),(32,lower u)] rfl
    ⟨d.load,by live⟩
  obtain ⟨_,r₂,h₂⟩ := h₁.put (f := f) hc rfl rfl rfl d.lo (first_limb (lower u) (upper u))
  obtain ⟨_,r₃,h₃⟩ := h₂.block hc 4 [] [(3,a),(28,out),(36,upper u)] rfl (by live)
  obtain ⟨_,r₄,h₄⟩ := h₃.put (f := f) hc rfl rfl rfl d.hi (second_limb (lower u) (upper u))
  obtain ⟨z,r₅,h₅⟩ := h₄.block hc 1 [] [(3,a),(26,0)] rfl (by live)
  exact ⟨z,(((r₂.first.before r₁).after r₃).append r₄).after r₅,h₅⟩

theorem exhausted {out : UInt64} (hc : (P.env default).code = code)
    (d : Destination P WL o out) (h : Abs s 26 [(5,o),(3,a)]) :
    Finished P WL s a (false,0) := by
  let f := splitByte (pair 0 0)
  obtain ⟨_,r₁,h₁⟩ := h.block hc 3 [out] [(3,a),(24,out),(25,0)] rfl ⟨d.load,by live⟩
  obtain ⟨_,r₂,h₂⟩ := h₁.put (f := f) hc rfl rfl rfl d.lo (first_limb 0 0)
  obtain ⟨_,r₃,h₃⟩ := h₂.put (f := f) hc rfl rfl rfl d.hi (second_limb 0 0)
  obtain ⟨_,r₄,h₄⟩ := h₃.block hc 1 [] [(3,a),(26,1)] rfl (by live)
  obtain ⟨z,r₅,h₅⟩ := h₄.jump hc rfl
  exact ⟨z,((r₂.first.before r₁).append r₃).after (r₄.andThen r₅),h₅⟩

end SigabaNeo.Lattices.GPU.Residue
