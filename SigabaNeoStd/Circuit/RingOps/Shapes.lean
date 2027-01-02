import SigabaNeoStd.Circuit.RingOps.Encoding
import SigabaNeoStd.Circuit.Ops.Words
import SigabaNeoStd.Circuit.OutputShape

/-! # Counts and widths of ring component outputs -/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo.Circuit SigabaNeo.Circuit.Ops

section

variable (n m p N K W j neg B C E b : ℕ)

theorem outShape_RAdd : OutShape RAdd [n, N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [RAdd, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [RAdd, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt _ _ _ _ y hy)

theorem outShape_RSub : OutShape RSub [n, N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [RSub, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [RSub, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt _ _ _ _ y hy)

theorem outShape_MatMulT : OutShape MatMulT [m, n, p, N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [MatMulT, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [MatMulT, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt _ _ _ _ y hy)

theorem outShape_VecMat : OutShape VecMat [m, n, N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [VecMat, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [VecMat, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt _ _ _ _ y hy)

theorem outShape_Aut : OutShape Aut [n, N, K, W, j, neg] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [Aut, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [Aut, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt _ _ _ _ y hy)

theorem outShape_GInvT : OutShape GInvT [n, N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [GInvT, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [GInvT, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt _ _ _ _ y hy)

theorem outShape_GDec : OutShape GDec [n, N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [GDec, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [GDec, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt _ _ _ _ y hy)

theorem outShape_ScaleG : OutShape ScaleG [m, N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [ScaleG, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [ScaleG, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt _ _ _ _ y hy)

theorem outShape_MonoMul : OutShape MonoMul [N, K, E, m] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [MonoMul, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [MonoMul, Component.env, pt, Size.eval, par, List.lookup_cons] using rcoefs_lt _ _ _ y hy)

theorem outShape_EncBit : OutShape EncBit [N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [EncBit, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [EncBit, Component.env, pt, Size.eval, par, List.lookup_cons] using rcoefs_lt _ _ _ y hy)

theorem outShape_LutCoefs : OutShape LutCoefs [N, K, b, E] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [LutCoefs, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [LutCoefs, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt _ _ _ _ y hy)

theorem outShape_Decode : OutShape Decode [N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [Decode, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by
      simp only [Decode, List.mem_singleton] at hy
      subst hy
      simp only [pt, Size.eval]
      exact Bool.toNat_lt _)

theorem outShape_SampleU : OutShape SampleU [n, N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl)
    (fun _ _ => by simp [SampleU, Component.env, pt, Size.eval, par, List.lookup_cons, sampleCoefs])
    (fun _ _ y hy => by simpa [SampleU, Component.env, pt, Size.eval, par, List.lookup_cons] using sampleCoefs_lt _ _ _ _ _ _ y hy)

theorem outShape_SampleBit : OutShape SampleBit [n, N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [SampleBit, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [SampleBit, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt _ _ _ _ y hy)

theorem outShape_SampleFlood : OutShape SampleFlood [n, N, K, B] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl)
    (fun _ _ => by simp [SampleFlood, Component.env, pt, Size.eval, par, List.lookup_cons, sampleCoefs])
    (fun _ _ y hy => by simpa [SampleFlood, Component.env, pt, Size.eval, par, List.lookup_cons] using sampleCoefs_lt _ _ _ _ _ _ y hy)

theorem outShape_SampleCBD : OutShape SampleCBD [n, N, K, B] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl)
    (fun _ _ => by simp [SampleCBD, Component.env, pt, Size.eval, par, List.lookup_cons, sampleCoefs])
    (fun _ _ y hy => by simpa [SampleCBD, Component.env, pt, Size.eval, par, List.lookup_cons] using sampleCoefs_lt _ _ _ _ _ _ y hy)

end

theorem RAdd.shaped : RAdd.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, N, K], _ => exact outShape_RAdd _ _ _ xs cs

theorem RSub.shaped : RSub.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, N, K], _ => exact outShape_RSub _ _ _ xs cs

theorem MatMulT.shaped : MatMulT.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [m, n, p, N, K], _ => exact outShape_MatMulT _ _ _ _ _ xs cs

theorem VecMat.shaped : VecMat.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [m, n, N, K], _ => exact outShape_VecMat _ _ _ _ xs cs

theorem Aut.shaped : Aut.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, N, K, W, j, neg], _ => exact outShape_Aut _ _ _ _ _ _ xs cs

theorem GInvT.shaped : GInvT.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, N, K], _ => exact outShape_GInvT _ _ _ xs cs

theorem GDec.shaped : GDec.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, N, K], _ => exact outShape_GDec _ _ _ xs cs

theorem ScaleG.shaped : ScaleG.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [m, N, K], _ => exact outShape_ScaleG _ _ _ xs cs

theorem MonoMul.shaped : MonoMul.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [N, K, E, m], _ => exact outShape_MonoMul _ _ _ _ xs cs

theorem EncBit.shaped : EncBit.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [N, K], _ => exact outShape_EncBit _ _ xs cs

theorem LutCoefs.shaped : LutCoefs.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [N, K, b, E], _ => exact outShape_LutCoefs _ _ _ _ xs cs

theorem Decode.shaped : Decode.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [N, K], _ => exact outShape_Decode _ _ xs cs

theorem SampleU.shaped : SampleU.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, N, K], _ => exact outShape_SampleU _ _ _ xs cs

theorem SampleBit.shaped : SampleBit.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, N, K], _ => exact outShape_SampleBit _ _ _ xs cs

theorem SampleFlood.shaped : SampleFlood.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, N, K, B], _ => exact outShape_SampleFlood _ _ _ _ xs cs

theorem SampleCBD.shaped : SampleCBD.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, N, K, B], _ => exact outShape_SampleCBD _ _ _ _ xs cs

end SigabaNeo.Circuit.RingOps
