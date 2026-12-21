import PE.ExpLUT.Practical.IndexedKeyGen

/-! Fixed-allocation PE with indexed coefficient retries. The master code,
attribute code, decryption and all three other stages are unchanged.
The successful *joint* transcript measure is scaled by one constant. -/
namespace AdvancedEncryption.ExpLUT.Practical.Extension
open Cslib Cslib.Probability Compact BlockSampler PreimageSampling FinitePE
open scoped ENNReal
noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

variable {p : Params} (H : Fits p) (P : SpectralSampler.Profile p) (D : Tables p)
  (a : Profile) (extra : ℕ)

def indexedCore : Core p :=
  { FinitePE.core H P factors D with
    keyGen := FinitePE.stage ((masterCode H).pair (bpCode p)) (keyCode H) (allocated p extra)
      fun t => key H P D t.2 t.1.1 t.1.2 a extra }

def calendarFivePE : Core calendar := indexedCore calendar_fits calendarProfile
  (generated calendarProfile factors calendarInitialized) long 4

theorem calendar_key_words :
    calendarPE.keyGen.coinCount = 10795081531392*64 ∧
    calendarFivePE.keyGen.coinCount = 45986768486400*64 ∧
    ∀ c < 4, offset (slots calendar) (gap calendar) 0 (c+1) =
      (10795081531392 + c*8797921738752)*64 := by
  change FinitePE.keyBits calendar = _ ∧ allocated calendar 4 = _ ∧ _
  rw [← allocation, allocated, allocated, slots, calendar_slots]
  have hg : gap calendar = calGap := by decide +kernel
  rw [hg]
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c _
  simp only [offset, Nat.succ_ne_zero, ↓reduceIte, zero_mul, add_zero, calSlots, calGap, width]
  ring

theorem replay_key (F : BP p) (K : PK p) (T : Trap p) (w pad : List Bool)
    (hw : w.length = allocated p extra)
    (hp : ((masterCode H).pair (bpCode p)).bits + (keyCode H).bits + 2 ≤ pad.length) :
    FiniteTM.replay (indexedCore H P D a extra).tmKeyGen
      (((masterCode H).pair (bpCode p)).code.enc ((K,T),F)) (w ++ pad) =
        pure (true, (keyCode H).put (key H P D F K T a extra w)) :=
  encoded_fixed ((masterCode H).pair (bpCode p)) (keyCode H) (allocated p extra)
    (fun t => key H P D t.2 t.1.1 t.1.2 a extra) ((K,T),F) w pad hw hp

theorem key_run (F : BP p) (K : PK p) (T : Trap p) :
    (indexedCore H P D a extra).tmKeyGen.run
      (((masterCode H).pair (bpCode p)).code.enc ((K,T),F)) =
        (law H P D F K T a extra).map (keyCode H).put :=
  encoded_law ((masterCode H).pair (bpCode p)) (keyCode H) (allocated p extra)
    (fun t => key H P D t.2 t.1.1 t.1.2 a extra) ((K,T),F)

theorem indexed_valid (F : BP p) (x : Attr p) (b : Bool) :
    (wiring H F x b).Valid (indexedCore H P D a extra) := by
  have h := FinitePE.valid H P factors D F x b
  refine ⟨h.setup, h.keyGen, h.enc, ?_⟩
  intro u _ k hk t ht
  change ((u.take (pkCode H).bits ++ (k ++ t)) ++ (bpCode p).code.enc F).length ≤
    (pkCode H).bits + ((keyCode H).bits + (ctCode H).bits) + (bpCode p).bits
  rw [List.length_append, List.length_append, List.length_append, SigabaNeo.Encode.FixedEnc.length]
  exact Nat.add_le_add_right (Nat.add_le_add (List.length_take_le _ _)
    (Nat.add_le_add (Stage.length_of_mem_law _ hk) (Stage.length_of_mem_law _ ht))) _

theorem indexed_execution (F : BP p) (x : Attr p) (b : Bool) :
    (indexedCore H P D a extra).tmJoint (wiring H F x b) =
      (BitString.uniformList (indexedCore H P D a extra).tapeLength).map
        ((indexedCore H P D a extra).transcript (wiring H F x b)) :=
  Core.tmJoint_tape _ _ (indexed_valid H P D a extra F x b)

theorem calendar_five_execution (F : BP calendar) (x : Attr calendar) (b : Bool) :
    calendarFivePE.tmJoint (wiring calendar_fits F x b) =
      (BitString.uniformList calendarFivePE.tapeLength).map
        (calendarFivePE.transcript (wiring calendar_fits F x b)) :=
  indexed_execution calendar_fits calendarProfile
    (generated calendarProfile factors calendarInitialized) long 4 F x b

variable {a}

theorem original_eval (hm : Matches p a) (x w : List Bool) (hw : w.length = FinitePE.keyBits p) :
    (indexedCore H P D a 0).keyGen.eval x w = (FinitePE.core H P factors D).keyGen.eval x w := by
  simp only [indexedCore, FinitePE.core, FinitePE.stage]
  cases ((masterCode H).pair (bpCode p)).get x with
  | none => rfl
  | some t => simp only [Option.bind_some, key_original H P D _ _ _ hm w hw]

theorem original_transcript (hm : Matches p a) (W : Core.Wiring) (w : List Bool)
    (hw : w.length = (FinitePE.core H P factors D).tapeLength) :
    (indexedCore H P D a 0).transcript W w = (FinitePE.core H P factors D).transcript W w := by
  let C := FinitePE.core H P factors D
  let r := w.drop C.setup.coinCount
  have hr : (r.take (FinitePE.keyBits p)).length = FinitePE.keyBits p := by
    change w.length = C.setup.coinCount + (FinitePE.keyBits p + C.enc.coinCount) at hw
    unfold r
    rw [List.length_take, List.length_drop, hw, Nat.add_sub_cancel_left]
    omega
  have hc : (indexedCore H P D a 0).keyGen.coinCount = C.keyGen.coinCount := allocation p
  have he := original_eval H P D hm (W.keyInput (C.setup.eval W.setupInput
    (w.take C.setup.coinCount))) _ hr
  simp only [Core.transcript, hc, show (indexedCore H P D a 0).setup = C.setup from rfl,
    show C.keyGen.coinCount = FinitePE.keyBits p from rfl]
  unfold r at he
  rw [he]
  rfl

def multiplier (p : Params) (a : Profile) (extra : ℕ) :=
  scale (candidate a (encode p) 128) (extra+1) ^ slots p

private theorem success_put {α : Type} (c : Codec α) (u v : PMF (Option α)) (m : ℝ≥0∞)
    (h : ∀ z, u (some z) = m * v (some z)) (k : List Bool) (hk : k ≠ []) :
    u.map c.put k = m * v.map c.put k := by
  rw [PMF.map_apply, PMF.map_apply, splitOption, splitOption]
  have hn : k ≠ c.put none := hk
  simp only [hn, ↓reduceIte, zero_add]
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun z => by simp only [h, mul_ite, mul_zero]

theorem encoded_scale (hm : Matches p a) (x k : List Bool) (hk : k ≠ []) :
    (indexedCore H P D a extra).keyGen.law x k =
      multiplier p a extra * (FinitePE.core H P factors D).keyGen.law x k := by
  simp only [Stage.law, indexedCore, FinitePE.core, FinitePE.stage]
  cases ht : ((masterCode H).pair (bpCode p)).get x with
  | none =>
    simp only [Option.bind_none, PMF.map_apply,
      show k ≠ (keyCode H).put none from hk, ↓reduceIte, tsum_zero, mul_zero]
  | some t =>
    simp only [Option.bind_some]
    have h := success_put (keyCode H) _ _ _ (success_scale H P D t.2 t.1.1 t.1.2 hm extra) k hk
    rw [law, PMF.map_comp, PMF.map_comp] at h
    exact h

/-- The key scaling factor survives the master draw, correlated ciphertext
and deterministic decryption, including failed Setup or Enc. -/
theorem joint_scale (hm : Matches p a) (F : BP p) (x : Attr p) (b : Bool)
    (y : Core.Transcript) (hy : y.2.1 ≠ []) :
    (indexedCore H P D a extra).tmJoint (wiring H F x b) y =
      multiplier p a extra * (FinitePE.core H P factors D).tmJoint (wiring H F x b) y := by
  rw [Core.joint_run _ _ (indexed_valid H P D a extra F x b),
    FinitePE.joint, Core.joint, Core.joint, PMF.bind_apply, PMF.bind_apply,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro u
  rw [mul_left_comm (multiplier _ _ _)]
  apply congrArg (_ * ·)
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  by_cases hk : k = []
  · subst k
    have hn (t d : List Bool) : y ≠ (u, [], t, d) := fun he => hy (by rw [he])
    simp only [PMF.bind_apply, PMF.pure_apply, hn, ↓reduceIte, mul_zero, tsum_zero]
  · rw [encoded_scale H P D extra hm _ k hk, mul_assoc]
    rfl

theorem multiplier_bounds (p : Params) (a : Profile) (r : ℕ) :
    1 ≤ multiplier p a r ∧ multiplier p a r ≠ ⊤ := by
  let q := candidate a (encode p) 128
  have hs : 1 ≤ scale q (r+1) := by
    change 1 ≤ ∑ j ∈ Finset.range (r+1), q none ^ j
    simpa using Finset.single_le_sum (f := fun j => q none ^ j)
      (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.succ_pos r))
  exact ⟨one_le_pow₀ hs, ENNReal.pow_ne_top (ENNReal.sum_ne_top.mpr
    fun _ _ => ENNReal.pow_ne_top (PMF.apply_ne_top q none))⟩

private theorem scaled_filter {α : Type} (u v : PMF α) (s : Set α)
    (m : ℝ≥0∞) (hm : 1 ≤ m ∧ m ≠ ⊤) (h : ∀ z ∈ s, u z = m * v z)
    (hv : ∃ z ∈ s, z ∈ v.support) :
    ∃ hu, u.filter s hu = v.filter s hv := by
  have hm0 := (lt_of_lt_of_le zero_lt_one hm.1).ne'
  obtain ⟨x,hx,hv'⟩ := hv
  have hu' : x ∈ u.support := (PMF.mem_support_iff _ _).mpr (by
    rw [h x hx]
    exact mul_ne_zero hm0 ((PMF.mem_support_iff _ _).mp hv'))
  refine ⟨⟨x,hx,hu'⟩, ?_⟩
  have he (z : α) : s.indicator u z = m * s.indicator v z := by
    by_cases hz : z ∈ s
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, h z hz]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
  ext z
  rw [PMF.filter_apply, PMF.filter_apply, he, tsum_congr he, ENNReal.tsum_mul_left,
    ENNReal.mul_inv]
  · rw [mul_mul_mul_comm, ENNReal.mul_inv_cancel hm0 hm.2, one_mul]
  all_goals first | exact Or.inl hm0 | exact Or.inl hm.2

/-- Conditioning on any event that implies a nonempty emitted key gives
exactly the original conditional distribution, including Setup, Enc and Dec. -/
theorem conditional_joint (hm : Matches p a) (F : BP p) (x : Attr p) (b : Bool)
    (s : Set Core.Transcript) (hs : ∀ z ∈ s, z.2.1 ≠ [])
    (hv : ∃ z ∈ s, z ∈ ((FinitePE.core H P factors D).tmJoint (wiring H F x b)).support) :
    ∃ hu, ((indexedCore H P D a extra).tmJoint (wiring H F x b)).filter s hu =
      ((FinitePE.core H P factors D).tmJoint (wiring H F x b)).filter s hv :=
  scaled_filter _ _ s _ (multiplier_bounds p a extra)
    (fun z hz => joint_scale H P D extra hm F x b z (hs z hz)) hv

#print axioms calendar_key_words
#print axioms replay_key
#print axioms indexed_execution
#print axioms calendar_five_execution
#print axioms original_transcript
#print axioms joint_scale
#print axioms conditional_joint
end
end AdvancedEncryption.ExpLUT.Practical.Extension
