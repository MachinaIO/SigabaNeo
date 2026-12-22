import PE.ExpLUT.Practical.GeneratedKey
import PE.ExpLUT.Practical.KeyProbability

/-! An optional, fixed tape for independent retries of entire anchor
columns. A failed draw or an oversized coefficient discards the whole
column. All later columns keep their original targets. The law of a
successful column at a fixed target is unchanged. The success multiplier
can vary with the target, so the unconditional key law is specified anew. -/
namespace AdvancedEncryption.ExpLUT.Practical.ColumnRetry
open Cslib Cslib.Probability Compact PreimageSampling BlockSampler FinitePE Extension
open AnchorTail
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

variable {p : Params}

def check (x : Option (Column p)) : Option (Column p) := by
  classical
  exact if x ∈ badColumn p then none else x

theorem check_none (x : Option (Column p)) : check x = none ↔ x ∈ badColumn p := by
  rw [check]
  split
  · exact iff_of_true rfl (by assumption)
  · rename_i h
    exact iff_of_false (by rintro rfl; exact h (by simp [badColumn])) h

theorem check_some {x : Option (Column p)} {y : Column p} :
    check x = some y ↔ x = some y ∧ boundedColumn y := by
  rw [check]
  split
  · rename_i h
    exact iff_of_false (by simp) fun e => h ⟨_,e⟩
  · rename_i h
    constructor
    · rintro rfl
      refine ⟨rfl, ?_⟩
      by_contra hn
      apply h
      rintro ⟨z,hz,hz'⟩
      exact hn ((Option.some.inj hz).symm ▸ hz')
    · exact And.left

def accepted (q : PMF (Option (Column p))) (r : ℕ) := retry (q.map check) r

theorem accepted_none (q : PMF (Option (Column p))) (r : ℕ) :
    accepted q r none = (q.toOuterMeasure (badColumn p))^r := by
  rw [accepted, (retry_mass _ _).1, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  have he : check ⁻¹' ({none} : Set (Option (Column p))) = badColumn p :=
    Set.ext fun x => check_none x
  rw [he]

theorem accepted_some (q : PMF (Option (Column p))) (r : ℕ) (y : Column p) :
    accepted q r (some y) = scale (q.map check) r *
      ({x | boundedColumn x} : Set (Column p)).indicator (fun x => q (some x)) y := by
  rw [accepted, (retry_mass _ _).2, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  by_cases h : boundedColumn y
  · have e : check ⁻¹' {some y} = ({some y} : Set (Option (Column p))) :=
      Set.ext fun x => check_some.trans (and_iff_left h)
    rw [e, PMF.toOuterMeasure_apply_singleton, Set.indicator_of_mem (show y ∈
      {x : Column p | boundedColumn x} from h)]
  · have e : check ⁻¹' ({some y} : Set (Option (Column p))) = ∅ := by
      ext x
      change check x = some y ↔ False
      simp [check_some, h]
    rw [e, MeasureTheory.measure_empty, Set.indicator_of_notMem (show y ∉
      {x : Column p | boundedColumn x} from h)]

theorem accepted_failure (q : PMF (Option (Column p))) (r : ℕ) :
    (accepted q r).toOuterMeasure (badColumn p) = (q.toOuterMeasure (badColumn p))^r := by
  rw [PMF.toOuterMeasure_apply, splitOption, Set.indicator_of_mem
    (show (none : Option (Column p)) ∈ badColumn p by simp [badColumn]), accepted_none]
  suffices (∑' x, (badColumn p).indicator (⇑(accepted q r)) (some x)) = 0 by rw [this, add_zero]
  refine Eq.trans (tsum_congr (g := fun _ : Column p => (0 : ℝ≥0∞)) ?_) tsum_zero
  intro y
  by_cases h : some y ∈ badColumn p
  · rw [Set.indicator_of_mem h, accepted_some, Set.indicator_of_notMem
      (show y ∉ {x : Column p | boundedColumn x} from fun hy => h ⟨y,rfl,hy⟩), mul_zero]
  · exact Set.indicator_of_notMem h _

variable (H : Fits p) (P : SpectralSampler.Profile p) (D : Tables p) (r : ℕ)

def region (p : Params) (r : ℕ) := p.W * (r * columnBits p)

def allocation (p : Params) (r : ℕ) := tapeBits (slots p) (region p r) 4

def read (I : Input p) (w : List Bool) :=
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  layer (fun x : BitString (columnBits p) =>
    check ((FiniteSampler.column I P D).read (List.ofFn x))) r
    (BitString.ofList (r * columnBits p) w)

theorem read_law [NeZero p.q] (I : Input p) :
    (BitString.uniformList (r * columnBits p)).map (read H P D r I) =
      accepted (output I P D) r := by
  let f := fun x : BitString (columnBits p) =>
    check ((FiniteSampler.column I P D).read (List.ofFn x))
  change (BitString.uniformList _).map (layer f r ∘ BitString.ofList (r * columnBits p)) = _
  rw [← PMF.map_comp, BitString.uniformList_ofList, block_law.2.1, accepted,
    ← FiniteSampler.column_law, FiniteSampler.Draw.law, column_bits H]
  rw [BitString.uniformList, PMF.map_comp, PMF.map_comp]
  rfl

theorem first_some {α : Type} {r : ℕ} {f : Fin r → Option α} {x : α} (h : first r f = some x) :
    ∃ i, f i = some x := by
  induction r with
  | zero => cases h
  | succ r ih =>
    rw [first] at h
    split at h
    · rename_i y hy
      exact ⟨0, hy.trans h⟩
    · obtain ⟨i,hi⟩ := ih h
      exact ⟨i.succ,hi⟩

theorem read_sound (I : Input p) (w : List Bool) {x : Column p}
    (h : read H P D r I w = some x) :
    row I x = I.u ∧ boundedColumn x := by
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  unfold read layer at h
  dsimp only at h
  obtain ⟨i,hi⟩ := first_some h
  obtain ⟨hx,hb⟩ := check_some.mp hi
  exact ⟨FiniteSampler.column_exact I P D _
    (List.length_ofFn.trans (column_bits H P D I).symm) hx,hb⟩

variable (F : BP p) (K : PK p) (T : Trap p)

def rows (v : Key p) :=
  FiniteSampler.Draw.rows (finCongr (Fintype.card_fin p.W).symm) (r * columnBits p)
    fun i => read H P D r (target K T F v i)

def start (p : Params) (r i t : ℕ) :=
  slots p * Extension.width + (i*r+t)*columnBits p

theorem start_end (i : Fin p.W) (t : Fin r) :
    start p r i t + columnBits p ≤ slots p * Extension.width + region p r := by
  rw [start, region, add_assoc, ← Nat.succ_mul, ← mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _
    ((Nat.add_lt_add_left t.isLt (i.val*r)).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt))) _

/-- Exact correspondence to the original master tape. Each candidate
starts at the indicated bit, even if a previous slot returned early. -/
theorem rows_at (v : Key p) (a : Extension.Profile) (w : List Bool) :
    let _ : NeZero p.q := ⟨H.hq.ne'⟩
    (rows H P D r F K T v).read (Extension.indexed a (Extension.encode p) (slots p)
      (region p r) 4 w).2 =
    gather (fun i : Fin p.W => first r fun t =>
      check ((FiniteSampler.column (target K T F v i) P D).read
        (List.ofFn (slice w (start p r i t) (columnBits p))))) := by
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  dsimp only [rows, FiniteSampler.Draw.rows, Extension.indexed]
  apply congrArg gather
  funext i
  simp only [read, BitString.ofList_ofFn, layer]
  apply congrArg (first r)
  funext t
  apply congrArg check
  apply congrArg (FiniteSampler.column _ _ _).read
  apply congrArg (@List.ofFn Bool (columnBits p))
  funext j
  have hb := start_end r i t
  have h : j.val + columnBits p * t.val + (r * columnBits p) * i.val < region p r := by
    rw [start, add_assoc, Nat.add_le_add_iff_left] at hb
    rw [show j.val + columnBits p * t.val + r * columnBits p * i.val =
      (i.val*r+t.val)*columnBits p + j.val by ring]
    exact (Nat.add_lt_add_left j.isLt _).trans_le hb
  change (List.ofFn (slice w (slots p*Extension.width) (region p r))).getD
    (j.val + columnBits p * t.val + (r * columnBits p) * i.val) false = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left h]
  simp only [Option.getD_some, slice, start]
  apply congrArg (fun idx => w.getD idx false)
  ring

def finish (u : Fin (slots p) → ZMod p.q) (w : List Bool) : Option (Key p) :=
  let v := inflate p u
  ((rows H P D r F K T v).read w).bind (checkedKey v)

def key (a : Extension.Profile) :=
  readKey a (Extension.encode p) (slots p) (region p r) 4 (finish H P D r F K T)

def law (a : Extension.Profile) :=
  (BitString.uniformList (allocation p r)).map (key H P D r F K T a)

theorem rows_law [NeZero p.q] (v : Key p) :
    (rows H P D r F K T v).law =
      independent fun i => accepted (output (target K T F v i) P D) r := by
  rw [rows, FiniteSampler.Draw.law_rows]
  exact congrArg independent (funext fun i => read_law H P D r _)

theorem sound (a : Extension.Profile) (f : Factors) (w u : List Bool)
    (hs : FinitePE.setup p f w = some (K,T)) {k : Key p}
    (hk : key H P D r F K T a u = some k) : GeneratedKey.Sound K F k := by
  unfold key readKey at hk
  dsimp only at hk
  obtain ⟨x,_,hk⟩ := Option.bind_eq_some_iff.mp hk
  let v := inflate p x
  unfold finish at hk
  dsimp only at hk
  obtain ⟨c,hc,hk⟩ := Option.bind_eq_some_iff.mp hk
  have he (i) : row (target K T F v i) (c i) = (target K T F v i).u := by
    unfold rows FiniteSampler.Draw.rows at hc
    dsimp only at hc
    exact (read_sound H P D r _ _ (GeneratedKey.gather_at _ hc i)).1
  dsimp only [checkedKey] at hk
  split at hk
  · rename_i hb
    rw [← Option.some.inj hk]
    exact ⟨GeneratedKey.assembled_valid H.alg (GeneratedKey.setup_published H f w hs) F v c he,hb⟩
  · cases hk


theorem finish_law [NeZero p.q] (u : Fin (slots p) → ZMod p.q)
    (hu : ∀ i, (u i).valMinAbs.natAbs ≤ p.keyCutoff) :
    ((BitString.uniformList (region p r)).map (finish H P D r F K T u)) none =
      (PMF.pi fun t => accepted (output (target K T F (inflate p u) t) P D) r).toOuterMeasure
        {x | ∃ t, x t ∈ badColumn p} := by
  let v := inflate p u
  have sz : (rows H P D r F K T v).size = region p r := by
    change Fintype.card (Fin p.W) * (r * columnBits p) = _
    rw [Fintype.card_fin]
    rfl
  have he : (BitString.uniformList (region p r)).map (finish H P D r F K T u) =
      (rows H P D r F K T v).law.map (fun a => a.bind (checkedKey v)) := by
    rw [FiniteSampler.Draw.law, sz, PMF.map_comp]
    rfl
  rw [he, rows_law, independent, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  apply congrArg (PMF.toOuterMeasure _)
  exact Set.ext fun x => checked_failure H.alg v (inflate_bounded u hu) x

/-- Reuse the finite extension count with its slack, and charge every
independently retried whole column once. -/
theorem failure [NeZero p.q] {a : Extension.Profile} (hm : Matches p a)
    {δ : ℝ} (h : Reliable T P D δ) :
    law H P D r F K T a none ≤
      ENNReal.ofReal (22911254528 * (1/6500000000)^5) + p.W * (ENNReal.ofReal δ)^r := by
  refine (stage_upper a (Extension.encode p) (slots p) (region p r) (finish H P D r F K T)
    indexed_law 4 ((p.W : ℝ≥0∞) * ENNReal.ofReal δ ^ r) ?_).trans (add_le_add ?_ le_rfl)
  · intro u hu
    rw [finish_law H P D r F K T u (reachable hm u hu)]
    apply column_union
    intro t
    rw [accepted_failure]
    exact pow_le_pow_left₀ bot_le (h _ _) _
  · rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    rw [((word_law _ (Extension.encode p)).1 a hm.known).2.1, risk]
    obtain ⟨hm0,hm1⟩ := (risk_bounds.2 a hm.known).1 128
    have hs := (risk_bounds.2 a hm.known).2.1
    have hx := pow_le_one₀ hm0 hm1 (n := 5)
    have hy := pow_nonneg hm0 5
    have hb := one_add_mul_le_pow (show -2 ≤ -(miss a 128^5) by linarith) (slots p)
    rw [← sub_eq_add_neg] at hb
    have hn : (slots p:ℝ) ≤ 22911254528 := by exact_mod_cast hm.size
    have hp := mul_le_mul hn (pow_le_pow_left₀ hm0 hs 5) hy (by norm_num)
    change 1 - (1 - miss a 128 ^ 5) ^ slots p ≤ _
    linarith

theorem failure_23 [NeZero p.q] {a : Extension.Profile} (hm : Matches p a)
    {δ : ℝ} (hw : p.W ≤ 256) (hδ : δ ≤ 1/72) (h : Reliable T P D δ) :
    law H P D 23 F K T a none ≤ ENNReal.ofReal (1/2^128) := by
  refine (failure H P D 23 F K T hm h).trans ?_
  have hl : (p.W : ℝ≥0∞) ≤ ENNReal.ofReal 256 := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hw)
  refine le_trans (add_le_add le_rfl (mul_le_mul' hl
    (pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal hδ) 23))) ?_
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

def core (a : Extension.Profile) : Core p :=
  { FinitePE.core H P FinitePE.factors D with
    keyGen := FinitePE.stage ((masterCode H).pair (bpCode p)) (keyCode H) (allocation p r)
      fun t => key H P D r t.2 t.1.1 t.1.2 a }

theorem replay (a : Extension.Profile) (w pad : List Bool)
    (hw : w.length = allocation p r)
    (hp : ((masterCode H).pair (bpCode p)).bits + (keyCode H).bits + 2 ≤ pad.length) :
    FiniteTM.replay (core H P D r a).tmKeyGen
      (((masterCode H).pair (bpCode p)).code.enc ((K,T),F)) (w ++ pad) =
        pure (true, (keyCode H).put (key H P D r F K T a w)) :=
  encoded_fixed ((masterCode H).pair (bpCode p)) (keyCode H) (allocation p r)
    (fun t => key H P D r t.2 t.1.1 t.1.2 a) ((K,T),F) w pad hw hp

theorem key_run (a : Extension.Profile) :
    (core H P D r a).tmKeyGen.run (((masterCode H).pair (bpCode p)).code.enc ((K,T),F)) =
      (law H P D r F K T a).map (keyCode H).put :=
  encoded_law ((masterCode H).pair (bpCode p)) (keyCode H) (allocation p r)
    (fun t => key H P D r t.2 t.1.1 t.1.2 a) ((K,T),F)

theorem valid (a : Extension.Profile) (x : Attr p) (b : Bool) :
    (wiring H F x b).Valid (core H P D r a) := by
  have h := FinitePE.valid H P FinitePE.factors D F x b
  refine ⟨h.setup, h.keyGen, h.enc, ?_⟩
  intro u _ k hk t ht
  change ((u.take (pkCode H).bits ++ (k ++ t)) ++ (bpCode p).code.enc F).length ≤
    (pkCode H).bits + ((keyCode H).bits + (ctCode H).bits) + (bpCode p).bits
  rw [List.length_append, List.length_append, List.length_append, SigabaNeo.Encode.FixedEnc.length]
  exact Nat.add_le_add_right (Nat.add_le_add (List.length_take_le _ _)
    (Nat.add_le_add (Stage.length_of_mem_law _ hk) (Stage.length_of_mem_law _ ht))) _

theorem execution (a : Extension.Profile) (x : Attr p) (b : Bool) :
    (core H P D r a).tmJoint (wiring H F x b) =
      (BitString.uniformList (core H P D r a).tapeLength).map
        ((core H P D r a).transcript (wiring H F x b)) :=
  Core.tmJoint_tape _ _ (valid H P D r F a x b)

local instance : NeZero small.q := ⟨by decide +kernel⟩

def small23 : Core small :=
  core small_fits smallProfile (generated smallProfile FinitePE.factors smallInitialized) 23 short

theorem small_abort (K : PK small) (T : Trap small) (F : BP small)
    (hd : Convolution.Domain T smallProfile) (hs : Stable T smallProfile) :
    law small_fits smallProfile (generated smallProfile FinitePE.factors smallInitialized)
      23 F K T short none ≤ ENNReal.ofReal (1/2^128) :=
  failure_23 small_fits smallProfile (generated smallProfile FinitePE.factors smallInitialized)
    F K T small_matches (by decide +kernel) (by norm_num : (1:ℝ)/290000 ≤ 1/72)
    (small_reliable T hd hs)

local instance : NeZero smallNoisy.q := ⟨by decide +kernel⟩

def noisy23 : Core smallNoisy :=
  core noisy_fits noisyProfile (generated noisyProfile FinitePE.factors noisyInitialized) 23 short

theorem noisy_abort (K : PK smallNoisy) (T : Trap smallNoisy) (F : BP smallNoisy)
    (hd : Convolution.Domain T noisyProfile) (hs : Stable T noisyProfile) :
    law noisy_fits noisyProfile (generated noisyProfile FinitePE.factors noisyInitialized)
      23 F K T short none ≤ ENNReal.ofReal (1/2^128) :=
  failure_23 noisy_fits noisyProfile (generated noisyProfile FinitePE.factors noisyInitialized)
    F K T noisy_matches (by decide +kernel) (by norm_num : (1:ℝ)/290000 ≤ 1/72)
    (noisy_reliable T hd hs)

local instance : NeZero calendar.q := ⟨by decide +kernel⟩

def calendar23 : Core calendar :=
  core calendar_fits calendarProfile (generated calendarProfile FinitePE.factors calendarInitialized) 23 long

theorem calendar_abort (K : PK calendar) (T : Trap calendar) (F : BP calendar)
    (hd : Convolution.Domain T calendarProfile) (hs : Stable T calendarProfile) :
    law calendar_fits calendarProfile (generated calendarProfile FinitePE.factors calendarInitialized)
      23 F K T long none ≤ ENNReal.ofReal (1/2^128) :=
  failure_23 calendar_fits calendarProfile (generated calendarProfile FinitePE.factors calendarInitialized)
    F K T calendar_matches (by decide +kernel) (by norm_num : (1:ℝ)/72 ≤ 1/72)
    (calendar_reliable T hd hs)

/-- In 64-bit words the original extension is followed by 23 complete
candidate blocks per row, then the four further extension intervals. -/
theorem calendar_layout :
    calendar23.keyGen.coinCount = 89924283924480 * 64 ∧
    columnBits calendar = 7801405440 * 64 ∧
    ∀ c : ℕ, Extension.offset (slots calendar) (region calendar 23) 0 (c+1) =
      (54732596969472 + c*8797921738752) * 64 := by
  change allocation calendar 23 = _ ∧ _ ∧ _
  have hc : columnBits calendar = 7801405440 * 64 := by decide +kernel
  rw [allocation, region, slots, calendar_slots, hc]
  refine ⟨by decide +kernel,rfl,?_⟩
  intro c
  simp only [Extension.offset, Nat.succ_ne_zero, ↓reduceIte, zero_mul, add_zero, calSlots, width,
    show calendar.W = 256 from rfl]
  ring

#print axioms accepted_some
#print axioms read_law
#print axioms rows_at
#print axioms sound
#print axioms failure
#print axioms execution
#print axioms small_abort
#print axioms noisy_abort
#print axioms calendar_abort
#print axioms calendar_layout
end
end AdvancedEncryption.ExpLUT.Practical.ColumnRetry
