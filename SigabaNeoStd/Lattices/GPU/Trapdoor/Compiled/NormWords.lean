import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Center32
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Lift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSteps

/-!
# Absolute values and auxiliary residues in the Gram row loop
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 375000

open Recovery

variable {x : ℤ} {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {pc : ℕ} {ρ : SymRegs} {C : List PInstr}

theorem centered_lt (v : ZMod 2013265921) : |centered v.val| < 2^31 :=
  (centered_range v.val_lt).trans_lt (by decide)

theorem negate (x : ℤ) : low32 (0-u (u32 x)) = u (u32 (-x)) := by
  apply UInt64.toNat_inj.mp
  rw [low32_toNat,UInt64.toNat_sub, UInt64.toNat_zero]
  unfold u32
  rw [toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega)]
  omega

theorem magnitude (hx : |x| < 2^31) :
    (AluOp.max 32 true).apply [(u (u32 x)).toNat,(u (u32 (-x))).toNat] = (u x.natAbs).toNat := by
  have := abs_lt.mp hx
  have hx' : |(-x)| < 2^31 := by rwa [abs_neg]
  simp only [AluOp.apply,Cmp.on,ite_true,Cmp.test,decide_eq_true_eq]
  rw [toNat_ofNat_lt (by unfold u32;omega),toNat_ofNat_lt (by unfold u32;omega),
    signed32 hx,signed32 hx',toNat_ofNat_lt (by omega)]
  unfold u32
  split <;> omega

theorem magnitudeStep (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (ins : C[pc]? = some (none,.alu (.max 32 true) 20 [.reg 19,.reg 21]))
    (hr : look ρ 19 = some (u (u32 x))) (hn : look ρ 21 = some (u (u32 (-x))))
    (hx : |x| < 2^31) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((20,u x.natAbs)::ρ) := by
  refine aluStep h hc ins rfl _ ?_ rfl _ (magnitude hx)
  simp [TState.val,h.2.2 _ _ hr,h.2.2 _ _ hn]

theorem extend (hx : |x| < 2^31) : sx32 (u x.natAbs) = u x.natAbs := by
  have := abs_lt.mp hx
  rw [sx32,toNat_ofNat_lt (by omega)]
  unfold Lachesis.toInt ofInt
  split
  · congr 1
    omega
  · omega

theorem encode (hx : |x| < 2^31) :
    (Lift.reduceWord (u (u32 x)) 1811939329).toNat = residue x aux := by
  have := abs_lt.mp hx
  rw [Lift.reduced _ (by decide),Lifting.word_eq (by omega) (by omega)]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
