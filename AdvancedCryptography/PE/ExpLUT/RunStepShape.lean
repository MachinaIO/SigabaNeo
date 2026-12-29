import PE.ExpLUT.RunBits
set_option linter.unusedSimpArgs false

/-!
# The output shapes of the Components

`OutShape component pv` for every Component of `PE.ExpLUT.Component`, whatever its inputs
and coins, each output has the number of elements of its port and every element fits the port's
width. The machine certificates and the circuit execution proofs share these facts.
-/

set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit

/-- The outputs of a Component at the parameters `pv` have the shapes of its output ports, whatever the
inputs and the coins. -/
def OutShape (component : Component) (pv : List ℕ) : Prop :=
  ∀ xs cs, (component.meaning pv xs cs).length = component.outputs.length ∧
    ∀ q ∈ component.outputs.zip (component.meaning pv xs cs), q.2.length = q.1.count.eval 0 (component.env pv) ∧
      ∀ y ∈ q.2, y < 2 ^ q.1.width.eval 0 (component.env pv)

@[simp] theorem length_rcoefs_sf (N K : ℕ) (a : RR N K) : (rcoefs N K a).length = N := by
  simp [rcoefs]

theorem rcoefs_lt_sf (N K : ℕ) (a : RR N K) : ∀ y ∈ rcoefs N K a, y < 2 ^ K := by
  intro y hy
  simp only [rcoefs, List.mem_ofFn] at hy
  obtain ⟨i, rfl⟩ := hy
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

@[simp] theorem length_rlist_sf (N K n : ℕ) (f : ℕ → RR N K) : (rlist N K n f).length = n * N := by
  simp [rlist, List.length_flatMap, Nat.mul_comm]

theorem rlist_lt_sf (N K n : ℕ) (f : ℕ → RR N K) : ∀ y ∈ rlist N K n f, y < 2 ^ K := by
  intro y hy
  simp only [rlist, List.mem_flatMap] at hy
  obtain ⟨r, -, hr⟩ := hy
  exact rcoefs_lt_sf N K _ y hr

theorem sampleCoefs_lt_sf (N K n c : ℕ) (f : List Bool → ZMod (modQ K)) (cs : List Bool) :
    ∀ y ∈ sampleCoefs N K n c f cs, y < 2 ^ K := by
  intro y hy
  simp only [sampleCoefs, List.mem_map] at hy
  obtain ⟨k, -, rfl⟩ := hy
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- One output port of `count` elements below `2 ^ w`. -/
theorem outShape_one (component : Component) (pv : List ℕ) (p : Port) (hp : component.outputs = [p])
    (Y : List (List ℕ) → List Bool → List ℕ) (hY : ∀ xs cs, component.meaning pv xs cs = [Y xs cs])
    (hl : ∀ xs cs, (Y xs cs).length = p.count.eval 0 (component.env pv))
    (hw : ∀ xs cs, ∀ y ∈ Y xs cs, y < 2 ^ p.width.eval 0 (component.env pv)) : OutShape component pv := by
  intro xs cs
  rw [hY, hp]
  refine ⟨rfl, ?_⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, forall_eq]
  exact ⟨hl xs cs, hw xs cs⟩

section

variable (n m p N K W j neg B C E b w c S T M Wl L l x : ℕ)

theorem outShape_RAdd : OutShape RAdd [n, N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [RAdd, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [RAdd, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt_sf _ _ _ _ y hy)

theorem outShape_RSub : OutShape RSub [n, N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [RSub, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [RSub, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt_sf _ _ _ _ y hy)

theorem outShape_MatMulT : OutShape MatMulT [m, n, p, N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [MatMulT, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [MatMulT, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt_sf _ _ _ _ y hy)

theorem outShape_VecMat : OutShape VecMat [m, n, N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [VecMat, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [VecMat, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt_sf _ _ _ _ y hy)

theorem outShape_Aut : OutShape Aut [n, N, K, W, j, neg] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [Aut, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [Aut, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt_sf _ _ _ _ y hy)

theorem outShape_GInvT : OutShape GInvT [n, N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [GInvT, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [GInvT, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt_sf _ _ _ _ y hy)

theorem outShape_GDec : OutShape GDec [n, N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [GDec, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [GDec, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt_sf _ _ _ _ y hy)

theorem outShape_ScaleG : OutShape ScaleG [m, N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [ScaleG, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [ScaleG, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt_sf _ _ _ _ y hy)

theorem outShape_MonoMul : OutShape MonoMul [N, K, E, m] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [MonoMul, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [MonoMul, Component.env, pt, Size.eval, par, List.lookup_cons] using rcoefs_lt_sf _ _ _ y hy)

theorem outShape_EncBit : OutShape EncBit [N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [EncBit, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [EncBit, Component.env, pt, Size.eval, par, List.lookup_cons] using rcoefs_lt_sf _ _ _ y hy)

theorem outShape_LutCoefs : OutShape LutCoefs [N, K, b, E] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [LutCoefs, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [LutCoefs, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt_sf _ _ _ _ y hy)

theorem outShape_Decode : OutShape Decode [N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [Decode, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by
      simp only [Decode, List.mem_singleton] at hy
      subst hy
      simp only [pt, Size.eval]
      exact Bool.toNat_lt _)

theorem outShape_InBox : OutShape InBox [n, N, K, B, C] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [InBox, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by
      simp only [InBox, List.mem_singleton] at hy
      subst hy
      simp only [pt, Size.eval]
      exact Bool.toNat_lt _)

theorem outShape_Mask : OutShape Mask [n, w] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl)
    (fun _ _ => by simp only [Mask, Component.env, pt, Size.eval, par]; split <;> simp [zeros])
    (fun _ _ y hy => by
      simp only [Mask, Component.env, pt, Size.eval, par] at hy ⊢
      split at hy
      · simp only [zeros, List.mem_replicate] at hy
        rw [hy.2]; exact Nat.two_pow_pos _
      · simp only [List.mem_map] at hy
        obtain ⟨z, -, rfl⟩ := hy
        simpa [List.lookup_cons, Component.env, pt, Size.eval, par, Mask] using Nat.mod_lt _ (Nat.two_pow_pos w))

theorem outShape_SampleU : OutShape SampleU [n, N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl)
    (fun _ _ => by simp [SampleU, Component.env, pt, Size.eval, par, List.lookup_cons, sampleCoefs])
    (fun _ _ y hy => by simpa [SampleU, Component.env, pt, Size.eval, par, List.lookup_cons] using sampleCoefs_lt_sf _ _ _ _ _ _ y hy)

theorem outShape_SampleBit : OutShape SampleBit [n, N, K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [SampleBit, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [SampleBit, Component.env, pt, Size.eval, par, List.lookup_cons] using rlist_lt_sf _ _ _ _ y hy)

theorem outShape_SampleFlood : OutShape SampleFlood [n, N, K, B] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl)
    (fun _ _ => by simp [SampleFlood, Component.env, pt, Size.eval, par, List.lookup_cons, sampleCoefs])
    (fun _ _ y hy => by simpa [SampleFlood, Component.env, pt, Size.eval, par, List.lookup_cons] using sampleCoefs_lt_sf _ _ _ _ _ _ y hy)

theorem outShape_SampleCBD : OutShape SampleCBD [n, N, K, B] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl)
    (fun _ _ => by simp [SampleCBD, Component.env, pt, Size.eval, par, List.lookup_cons, sampleCoefs])
    (fun _ _ y hy => by simpa [SampleCBD, Component.env, pt, Size.eval, par, List.lookup_cons] using sampleCoefs_lt_sf _ _ _ _ _ _ y hy)

theorem outShape_SampleBox : OutShape SampleBox [n, N, K, B] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl)
    (fun _ _ => by simp [SampleBox, Component.env, pt, Size.eval, par, List.lookup_cons, sampleCoefs])
    (fun _ _ y hy => by simpa [SampleBox, Component.env, pt, Size.eval, par, List.lookup_cons] using sampleCoefs_lt_sf _ _ _ _ _ _ y hy)

theorem outShape_Pack : OutShape Pack [n, w] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [Pack, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [Pack, Component.env, pt, Size.eval, par, List.lookup_cons] using lt_of_mem_chunks hy)

theorem outShape_Unpack : OutShape Unpack [n, w] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [Unpack, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by
      simp only [Unpack, Component.env, pt, Size.eval, par, List.lookup_cons] at hy ⊢
      exact all_fit (by norm_num) (fun z hz => by simpa using lt_of_mem_bitsToNats hz) y hy)

theorem outShape_Frame : OutShape Frame [n] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [Frame, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by simpa [Frame, Component.env, pt, Size.eval, par, List.lookup_cons] using lt_of_mem_bitsToNats hy)

theorem outShape_Const : OutShape Const [w, c] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl) (fun _ _ => by simp [Const, Component.env, pt, Size.eval, par, List.lookup_cons])
    (fun _ _ y hy => by
      simp only [Const, List.mem_singleton] at hy
      subst hy
      simpa [List.lookup_cons, Component.env, pt, Size.eval, par, Const] using Nat.mod_lt _ (Nat.two_pow_pos w))

theorem outShape_RotBlocks : OutShape RotBlocks [W, m, w, c, neg] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl)
    (fun _ _ => by
      have : ∀ i ∈ List.range W,
          min m (W * m - (i + W - expOf W c neg % W) % W * m) = m := by
        intro i hi
        have hW : 0 < W := by have := List.mem_range.mp hi; omega
        have hlt := Nat.mod_lt (i + W - expOf W c neg % W) hW
        have : ((i + W - expOf W c neg % W) % W + 1) * m ≤ W * m :=
          Nat.mul_le_mul_right m hlt
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      simp only [RotBlocks, Component.env, pt, Size.eval, par, List.length_flatMap, List.length_map,
        List.length_take, List.length_drop, length_fit, List.getD_cons_succ, List.getD_cons_zero,
        List.zip_cons_cons, List.zip_nil_left, List.lookup_cons]
      simp only [show ("W" == "W") = true from rfl, show ("m" == "W") = false from rfl,
        show ("m" == "m") = true from rfl]
      rw [List.map_congr_left this]
      simp [Nat.mul_comm])
    (fun _ _ y hy => by
      simp only [RotBlocks, List.mem_flatMap, List.mem_map] at hy
      obtain ⟨i, -, z, -, rfl⟩ := hy
      simpa [List.lookup_cons, Component.env, pt, Size.eval, par, RotBlocks] using Nat.mod_lt _ (Nat.two_pow_pos w))

theorem outShape_Field : OutShape Field [L, Wl, n, j, M, x] := by
  intro xs cs
  simp only [Field]
  split
  · refine ⟨rfl, ?_⟩
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.mem_singleton]
    refine ⟨⟨by simp [List.lookup_cons, Component.env, pt, Size.eval, par], ?_⟩,
      ⟨by simp [List.lookup_cons, Component.env, pt, Size.eval], ?_⟩,
      ⟨by simp [List.lookup_cons, Component.env, pt, Size.eval], by simp [List.lookup_cons, Component.env, pt, Size.eval]⟩⟩
    · intro y hy
      have := all_fit (b := 2) (by norm_num) (fun z hz => lt_of_mem_bitsToNats hz) y hy
      simpa [List.lookup_cons, Component.env, pt, Size.eval] using this
    · simpa [List.lookup_cons, Component.env, pt, Size.eval, par] using Nat.mod_lt _ (Nat.two_pow_pos Wl)
  · refine ⟨rfl, ?_⟩
    simp [List.lookup_cons, Component.env, pt, Size.eval, par, zeros]

theorem outShape_TableParse : OutShape TableParse [S, b, T, M, Wl] := by
  intro xs cs
  simp only [TableParse, tableParse, par, List.getD_cons_succ, List.getD_cons_zero]
  split
  · cases T with
    | zero => simp [List.lookup_cons, Component.env, pt, Size.eval, TableParse, zeros]
    | succ t =>
      refine ⟨rfl, ?_⟩
      simp only [TableParse, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨⟨rfl, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simpa [List.lookup_cons, Component.env, pt, Size.eval] using Bool.toNat_lt _
      · simp [List.lookup_cons, Component.env, pt, Size.eval, List.length_flatMap, Nat.mul_comm]
      · intro y hy
        simp only [List.mem_flatMap, List.mem_map] at hy
        obtain ⟨i, -, u, -, rfl⟩ := hy
        simpa [List.lookup_cons, Component.env, pt, Size.eval] using Nat.mod_lt _ (Nat.two_pow_pos b)
      · simp [List.lookup_cons, Component.env, pt, Size.eval]
      · intro y hy
        simp only [List.mem_map] at hy
        obtain ⟨i, -, rfl⟩ := hy
        simp only [Component.env, pt, Size.eval]
        split <;> simp
  · simp [List.lookup_cons, Component.env, pt, Size.eval, TableParse, zeros]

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

theorem InBox.shaped : InBox.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, N, K, B, C], _ => exact outShape_InBox _ _ _ _ _ xs cs

theorem Mask.shaped : Mask.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, w], _ => exact outShape_Mask _ _ xs cs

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

theorem SampleBox.shaped : SampleBox.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, N, K, B], _ => exact outShape_SampleBox _ _ _ _ xs cs

theorem Pack.shaped : Pack.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, w], _ => exact outShape_Pack _ _ xs cs

theorem Unpack.shaped : Unpack.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n, w], _ => exact outShape_Unpack _ _ xs cs

theorem Frame.shaped : Frame.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [n], _ => exact outShape_Frame _ xs cs

theorem Const.shaped : Const.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [w, c], _ => exact outShape_Const _ _ xs cs

theorem RotBlocks.shaped : RotBlocks.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [W, m, w, c, neg], _ => exact outShape_RotBlocks _ _ _ _ _ xs cs

theorem Field.shaped : Field.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [L, Wl, n, j, M, x], _ => exact outShape_Field _ _ _ _ _ _ xs cs

theorem TableParse.shaped : TableParse.OutputsShaped := by
  intro ps xs hx cs _
  match ps, hx.1 with
  | [S, b, T, M, Wl], _ => exact outShape_TableParse _ _ _ _ _ xs cs

end AdvancedCryptography.ExpLUT.Arch
