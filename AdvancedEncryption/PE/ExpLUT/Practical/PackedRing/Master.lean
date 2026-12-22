import PE.ExpLUT.Practical.PackedRing.Reach
import PE.ExpLUT.Practical.FiniteCore

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
open PreimageSampling BlockSampler FinitePE

theorem gather_at {ι α : Type} [Fintype ι] {x : ι → Option α} {y : ι → α}
    (h : gather x = some y) (i : ι) : x i = some (y i) := by
  rw [gather] at h
  split at h
  · cases Option.some.inj h
    simp
  · contradiction

def master (f : Factors) (w : List Bool) : Option (Trap calendar) :=
  gather fun i => gather fun j => noisePoly f calendar.n calendar.q calendar.sigmaT none w
    ((i.val*calendar.tau+j.val)*calendar.n*db)

theorem setup_master {f : Factors} {w : List Bool} {pk : PK calendar} {T : Trap calendar}
    (h : FinitePE.setup calendar f w = some (pk,T)) : master f w = some T := by
  simp only [FinitePE.setup,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨t,ht,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,he⟩ := h
  exact he ▸ ht

theorem gaussian_bound {f : Factors} {w : List Bool} {start : ℕ} {z : ℤ}
    (h : gaussian (trapParams f) w start = some z) : |z| ≤ 48 := by
  unfold gaussian at h
  split at h
  · exact trap_tape _ _ h
  · contradiction

def trapInt (T : Trap calendar) (i : Fin calendar.mBar) : Family := fun j r => (T i j r).valMinAbs

theorem master_bound {f : Factors} {w : List Bool} {T : Trap calendar} (h : master f w = some T)
    (i : Fin calendar.mBar) : Bounded (trapInt T i) 48 := by
  intro j r
  have he := gather_at (gather_at h i) j
  rw [noisePoly,ite_eq_right (by decide +kernel : calendar.sigmaT ≠ 0)] at he
  have hz := gather_at he r
  simp only [bind,Option.bind_eq_some_iff,Option.any,Option.some.injEq,Bool.false_eq_true,ite_false] at hz
  obtain ⟨z,hz,hv⟩ := hz
  have ha := gaussian_bound (f := f) hz
  have hq : 100 < calendar.q := by decide +kernel
  let : NeZero calendar.q := q_zero
  have hh : (z:ZMod calendar.q).valMinAbs = z :=
    (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,by have := abs_le.mp ha;omega,by have := abs_le.mp ha;omega⟩
  rw [trapInt,← hv,hh];exact ha

theorem stack_tape {f : Factors} {w : List Bool} {T : Trap calendar} (h : master f w = some T)
    {v : Compact.R calendar} {S : Draws calendar} {tape : List Bool}
    (hs : (FiniteSampler.steps actual v (GPV.schedule calendar) ⟨0,0⟩).read tape = some S)
    (i : Fin calendar.mBar) :
    mapped calendar.q (signedConvolution (trapInt T i) (liftedDigits v S)) =
    (stack T (finish calendar_algOK v S)).1 i := by
  rw [generated_stack (master_bound h) (tape_reached hs)]
  have he : (fun i j => mapped calendar.q (trapInt T i j)) = T := by
    funext i j r
    exact ZMod.coe_valMinAbs (T i j r)
  exact congrArg (fun t : Trap calendar => (stack t (finish calendar_algOK v S)).1 i) he

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
