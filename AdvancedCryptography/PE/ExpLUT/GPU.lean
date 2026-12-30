import PE.ExpLUT.Samplers
import SigabaNeoStd.Lattices.GPU.Circuit.Tiles.Preimage
import SigabaNeoStd.Lattices.GPU.Circuit.Tiles.Binary

/-!
# ExpLUT preimage sampling on the mxx GPU tiles

The two ports carry the master key and the matrix already evaluated by
`keyPK`. The output contains just the sampled key. The equality below is
on typed keys serialized by the GPU coefficient codec, including the zero
key on abort. It is independent of the framing of the surrounding program.
-/

namespace AdvancedCryptography.ExpLUT.Dim.GPU
open SigabaNeo SigabaNeo.Lattices SigabaNeo.Lattices.GPU.Tiles SigabaNeo.Hardware Cslib

noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

variable (D : Dims) (κ B s : ℕ) (hp : 0 < B) (hb : 2^B ≤ D.q)

abbrev params (hp : 0 < B) (hb : 2^B ≤ D.q) : Preimage where
  d := ⟨D.K,D.N,D.hK,D.N_pos⟩
  address := D.b
  mb := D.mb
  layers := κ
  box := B
  radius := 2^(B-1)-1-2^s
  positive := hp
  bound := hb
  inner := by
    have he : 2^B = 2*2^(B-1) := by rw [← pow_succ',Nat.sub_add_cancel hp]
    have : 0 < (2:ℕ)^(B-1) := by positivity
    have hs := Nat.zero_le ((2 : ℕ)^s)
    omega

local notation "P" => params D κ B s hp hb

def master (m : MSKt D κ) : (P).MSK
  | .inl (i,j) => m.mpk.B i j
  | .inr (.inl (h,i,j)) => m.mpk.H h i j
  | .inr (.inr (.inl (t,j))) => m.mpk.a t j
  | .inr (.inr (.inr (.inl (i,j)))) => m.mpk.A0 i j
  | .inr (.inr (.inr (.inr (.inl (t,u,i,j))))) => m.mpk.Ain t u i j
  | .inr (.inr (.inr (.inr (.inr (.inl (t,u,i,j)))))) => m.mpk.Aaut t u i j
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))) => m.mpk.d i
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (w,j))))))) => m.T w j

variable (m : MSKt D κ) (F : BP (Pos κ))

def evaluated : (P).Public := fun ij => keyPK (helperMap D) m.mpk F ij.1 ij.2

local notation "M" => master D κ B s hp hb m
local notation "A" => evaluated D κ B s hp hb m F

private theorem sigma (i : Fin D.W) (x : Rg D) :
    (setting D).E.σ ((setting D).idx i) x = aut D.N (gGen D.N D.W ^ i.val) x :=
  autσ_of_odd ((setting D).idx_odd i) x

private theorem gadget (c : Col D.K) :
    (setting D).G 0 c = if 0 = c.1 then ((2^c.2.val : ℕ) : Rg D) else 0 := by
  change (if (0 : Fin 2) = c.1 then algebraMap (ZMod D.q) (Rg D) (2^c.2.val) else 0) = _
  rw [map_pow,map_ofNat,Nat.cast_pow,Nat.cast_ofNat]

private def shortColumn : Samplers.PI D → KCol (Wb D) (Jh D) (setting D).τ (setting D).E.W
  | .inl (i,w) => .inl (i,.inl w)
  | .inr t => .inr t

private theorem column (i : Fin (setting D).E.W) (j : Samplers.PI D) :
    keyMat (helperMap D) m.mpk F i (shortColumn D j) = (P).matrix (P).host M A i j := by
  rcases j with ⟨l,w⟩|⟨l,h,c⟩|c
  · change (if i = l then (setting D).E.σ ((setting D).idx l) (m.mpk.B 0 (.inl w)) else 0) = _
    erw [sigma D l]
    rfl
  · change (if i = l then (setting D).E.σ ((setting D).idx l) (m.mpk.H h 0 c) else 0) -
      (if i = (helperMap D).mulRow l h then (setting D).G 0 c else 0) = _
    erw [sigma D l,gadget D c]
    rfl
  · rfl

private def columns : (Samplers.PI D ⊕ Samplers.ZI D) ≃ KCol (Wb D) (Jh D) (setting D).τ (setting D).E.W where
  toFun
    | .inl j => shortColumn D j
    | .inr (i,c) => .inl (i,.inr c)
  invFun
    | .inl (i,.inl w) => .inl (.inl (i,w))
    | .inl (i,.inr c) => .inr (i,c)
    | .inr t => .inl (.inr t)
  left_inv := by rintro ((⟨i,w⟩|t)|⟨i,c⟩) <;> rfl
  right_inv := by rintro (⟨i,w|c⟩|t) <;> rfl

theorem residual_eq (v : Samplers.PI D → Rg D) :
    (P).residual M A v = keyTarget m.mpk - pubShort (helperMap D) m.mpk F v := by
  funext i
  change keyTarget m.mpk i - (∑ j : Samplers.PI D, ((P).matrix (P).host M A i j : Rg D) * v j) =
    keyTarget m.mpk i - ∑ j, keyMat (helperMap D) m.mpk F i j * assemble v 0 j
  refine congrArg (fun u => keyTarget m.mpk i - u) ?_
  conv_rhs => erw [← (columns D).sum_comp
    (fun j => keyMat (helperMap D) m.mpk F i j * assemble v 0 j),Fintype.sum_sum_type]
  have h : ∀ z : Samplers.ZI D, assemble v (0 : Samplers.ZI D → Rg D)
      (columns D (.inr z)) = 0 := fun _ => rfl
  have hz : (∑ z : Samplers.ZI D, keyMat (helperMap D) m.mpk F i (columns D (.inr z)) *
      assemble v 0 (columns D (.inr z))) = 0 :=
    Finset.sum_eq_zero fun z _ => (congrArg (keyMat (helperMap D) m.mpk F i
      (columns D (.inr z)) * ·) (h z)).trans (mul_zero _)
  erw [hz,add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = keyMat (helperMap D) m.mpk F i (shortColumn D j) * _
  erw [column D κ B s hp hb m F]
  rcases j with ⟨l,w⟩|t <;> rfl

theorem shifted_eq (v : Samplers.PI D → Rg D) (y : Fin (setting D).E.W → Rg D) :
    (P).shifted M v y = v - realTrap (J := Jh D) m.T (Samplers.decK D y) := by
  funext j
  rcases j with ⟨i,w⟩|t
  · change v (.inl (i,w)) + (∑ c : Fin (setting D).τ, aut D.N (gGen D.N D.W ^ i.val)
        (m.T w c) * Samplers.decK D y (i,c)) =
      v (.inl (i,w)) - (-(∑ c, (setting D).E.σ ((setting D).idx i) (m.T w c) *
        Samplers.decK D y (i,c)))
    rw [sub_neg_eq_add]
    refine congrArg (v (.inl (i,w)) + ·) (Finset.sum_congr rfl fun c _ => ?_)
    exact congrArg (· * Samplers.decK D y (i,c)) (sigma D i (m.T w c)).symm
  · exact (sub_zero (v (.inr t))).symm

theorem finish_eq (x : Samplers.PI D → Rg D) (y : Fin (setting D).E.W → Rg D) :
    (P).finish x y = keyOfOutput (if x ∈ Samplers.smallBox D B s then
      some (x, Samplers.decK D y) else none) := by
  change (if x ∈ Samplers.smallBox D B s then (P).assemble x ((P).decompose y) else 0) = _
  split
  · funext c
    rcases c with ⟨i,w|j⟩|t <;> rfl
  · rfl

def boxStep (v : Samplers.PI D → Rg D) :=
  let y := keyTarget m.mpk - pubShort (helperMap D) m.mpk F v
  let z := Samplers.decK D y
  let x := v - realTrap (J := Jh D) m.T z
  if x ∈ Samplers.smallBox D B s then some (x,z) else none

theorem attempt_eq (v : Samplers.PI D → Rg D) :
    (P).attempt M A v = keyOfOutput (boxStep D κ B s m F v) := by
  have hr := residual_eq D κ B s hp hb m F v
  let y := keyTarget m.mpk - pubShort (helperMap D) m.mpk F v
  refine Eq.trans (congrArg (fun z => (P).finish ((P).shifted M v z) z) hr) ?_
  refine Eq.trans (congrArg (fun x => (P).finish x y) (shifted_eq D κ B s hp hb m v y)) ?_
  exact finish_eq D κ B s hp hb _ y

private theorem postprocess {α β γ δ : Type} (μ : PMF α)
    (f : α → β) (g : β → γ) (k : γ → δ) :
    (μ.map (fun a => k (g (f a)))) = ((μ.map f).map g).map k := by
  rw [PMF.map_comp,PMF.map_comp]
  rfl

def inputs := (P).encodeInputs M A

theorem sampler_law :
    (uniformCoinBytes (bytesFor (P).bits)).map ((P).preimageSampleGPU.run (inputs D κ B s hp hb m F)) =
      (keyGenLaw (Samplers.bigBox D B hb) (Samplers.smallBox D B s)
        (Samplers.bigBox_nonempty D B hb) (Samplers.decK D) (helperMap D) m F).map (P).encodeKey := by
  refine ((P).preimageSample_law M A).trans ?_
  let μ := Probability.PMF.uniformOfFinset (Samplers.bigBox D B hb)
    (Samplers.bigBox_nonempty D B hb)
  refine Eq.trans (b := μ.map (fun a => (P).encodeKey (keyOfOutput (boxStep D κ B s m F a)))) ?_ ?_
  · exact congrArg (fun g => μ.map g) (funext fun v =>
      congrArg (P).encodeKey (attempt_eq D κ B s hp hb m F v))
  · exact postprocess μ (boxStep D κ B s m F) keyOfOutput (fun k => (P).encodeKey k)

section Instance

variable (S : ℕ)

theorem box_pos : 0 < boxBits S κ := by
  have := sixteen_le_unit S κ
  unfold boxBits
  positivity

abbrev preimage (S κ : ℕ) := params (dims S κ) κ (boxBits S κ) (shiftBits S κ)
  (box_pos κ S) (Samplers.two_pow_boxBits_le_q S κ)

def input (S κ : ℕ) (msk : MSKt (dims S κ) κ) (f : BP (Pos κ)) :=
  inputs (dims S κ) κ (boxBits S κ) (shiftBits S κ) (box_pos κ S)
    (Samplers.two_pow_boxBits_le_q S κ) msk f

/-- The actual dimensions and samplers used by ExpLUT. -/
theorem preimageSample_law (msk : MSKt (dims S κ) κ) (f : BP (Pos κ)) :
    (uniformCoinBytes (bytesFor (preimage S κ).bits)).map
        ((preimage S κ).preimageSampleGPU.run (input S κ msk f)) =
      (keyGenLaw (Samplers.Big S κ) (Samplers.Small S κ) (Samplers.Big_nonempty S κ)
        (Samplers.dec S κ) (helperMap (dims S κ)) msk f).map (preimage S κ).encodeKey :=
  sampler_law (dims S κ) κ (boxBits S κ) (shiftBits S κ) (box_pos κ S)
    (Samplers.two_pow_boxBits_le_q S κ) msk f

theorem preimageCircuit_law (msk : MSKt (dims S κ) κ) (f : BP (Pos κ)) :
    (preimage S κ).preimageSample.circuit.law (input S κ msk f) =
      (keyGenLaw (Samplers.Big S κ) (Samplers.Small S κ) (Samplers.Big_nonempty S κ)
        (Samplers.dec S κ) (helperMap (dims S κ)) msk f).map (preimage S κ).encodeKey :=
  ((preimage S κ).preimageSample_distribution _).symm.trans (preimageSample_law κ S msk f)

abbrev trapdoor (S κ : ℕ) : Trapdoor where
  d := (preimage S κ).d
  rows := (dims S κ).mb
  pos := by
    change 0 < mbar S κ
    have := sixteen_le_unit S κ
    unfold mbar
    positivity

private theorem binaryLaw (d : RingSpec) (rows : ℕ) :
    (Probability.PMF.uniformOfFintype (Fin rows → Fin d.k → Bool)).map
        (fun b i j => ((b i j).toNat : d.Poly)) =
      iidFam (bitLaw : PMF d.Poly) (Fin rows) (Fin d.k) := by
  unfold iidFam iidLaw
  simp only [pi_bitLaw]
  rw [Probability.PMF.pi_map,Probability.PMF.pi_uniformOfFintype]
  apply congrArg (fun f => (Probability.PMF.uniformOfFintype (Fin rows → Fin d.k → Bool)).map f)
  funext b i j
  cases b i j <;> simp [bitVal]

/-- The joint matrix law, with independent binary polynomial entries. -/
theorem trapdoorSample_law (x : Fixed.Env []) :
    ((uniformCoinBytes (trapdoor S κ).count).map
      ((trapdoor S κ).trapdoorSampleGPU.run x)).map (trapdoor S κ).readMatrix =
      iidFam (Samplers.χT S κ) (Wb (dims S κ)) (Fin (dims S κ).K) :=
  ((trapdoor S κ).readback_law x).trans (binaryLaw _ _)

end Instance

end

end AdvancedCryptography.ExpLUT.Dim.GPU
