import PE.ExpLUT.RunStripeContracts

/-!
# All interleaved lanes advance together

The queue includes an explicit zero stripe past the end of the array. The
low digit of the active word and the periodic marker encode a signed digit.
Each column of the accumulator, including the high half, is updated once.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

variable {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s t u : Bank D}

abbrev Rows (D : Dims) := ℕ → Mem D

def Holds (p : Plan) (s : Bank D) (b : String) (x : Rows D) :=
  ∀ f < p.T, ∀ i < p.P, s b (i*p.T+f) = x f i

def lane (p : Plan) (x y : Rows D) (r f : ℕ) := laneRun D p (x f) (y f) r

def gridNames : List String := ["O","B","H","R","Q","V","L","A","Dg","digitBit","J"]

structure Lanes (p : Plan) (s t : Bank D) (x y : Rows D) (r : ℕ) : Prop where
  frame : Preserves s t gridNames
  zero : t "O" 0 = 0
  pulses : ∀ j < span p + p.T, t "H" j = if j % p.T = 0 then 1 else 0
  left : ∀ f < p.T, (t "L" f).val = (lane p x y r f).live
  todo : ∀ f < p.T, ∀ i ≤ p.P, (t "Q" (i*p.T+f)).val = (lane p x y r f).queue i
  pad : ∀ f < p.T, t "R" f = 0
  base : ∀ f < p.T, ∀ i < 2*p.P, t "R" (p.T+(i*p.T+f)) = (lane p x y r f).base i
  pow : ∀ f < p.T, ∀ i < 2*p.P, t "V" (i*p.T+f) = (lane p x y r f).scale i
  sum : ∀ f < p.T, ∀ i < 2*p.P, t "A" (i*p.T+f) = (lane p x y r f).acc i

variable {x y : Rows D} {r : ℕ}

theorem stripe_range {i f : ℕ} (hf : f < p.T) (hi : i < 2*p.P) :
    i*p.T+f < 2*span p := by
  have := Nat.mul_le_mul_right p.T hi
  rw [Nat.succ_mul, mul_assoc] at this
  unfold span
  omega

theorem stripe_test {i f : ℕ} (hf : f < p.T) : i*p.T+f < span p ↔ i < p.P := by
  refine ⟨fun h => ?_, fun h => stripe_lt h hf⟩
  by_contra! hle
  have := Nat.mul_le_mul_right p.T hle
  unfold span at h
  omega

theorem after_start (hx : Holds p s "X" x) (hy : Holds p s "Y" y)
    (h : Started p s t) : Lanes p s t x y 0 := by
  have hQ : ∀ f < p.T, ∀ i ≤ p.P, (t "Q" (i*p.T+f)).val = encode D p (x f) i := by
    intro f hf i hi
    have hb : i*p.T+f < span p + p.T := by
      have := Nat.mul_le_mul_right p.T hi
      unfold span
      omega
    rw [h.queue _ hb, encode]
    simp only [stripe_test hf]
    by_cases hh : i < p.P
    · rw [ite_eq_left hh, ite_eq_left hh, hx f hf _ hh]
    · simp [hh]
  have hY : ∀ f < p.T, ∀ i < 2*p.P,
      (if i*p.T+f < span p then s "Y" (i*p.T+f) else 0) = shifted p (y f) 0 i := by
    intro f hf i _
    simp only [stripe_test hf, shifted]
    simp only [Nat.zero_le, true_and, Nat.sub_zero]
    by_cases hi : i < p.P
    · rw [ite_eq_left hi, ite_eq_left hi, hy f hf _ hi]
    · simp [hi]
  refine ⟨?_, h.zero, h.pulse, ?_, ?_, h.leading, ?_, ?_, ?_⟩
  · intro b hb
    apply h.frame
    simp [gridNames] at hb
    simp_all only [List.mem_cons, List.not_mem_nil, not_false_eq_true, not_or, ne_eq,
      and_true]
  · intro f hf
    rw [h.live _ hf]
    simpa [lane, laneRun, snapshot] using hQ f hf 0 (Nat.zero_le _)
  · intro f hf i hi
    simpa [lane, laneRun, snapshot] using hQ f hf i hi
  · intro f hf i hi
    rw [h.right _ (stripe_range hf hi)]
    exact hY f hf i hi
  · intro f hf i hi
    rw [h.scale _ (stripe_range hf hi)]
    simpa [lane, laneRun, snapshot] using hY f hf i hi
  · intro f hf i hi
    rw [h.acc _ (stripe_range hf hi)]
    simp [lane, laneRun, snapshot]

theorem lane_tail (p : Plan) (x y : Rows D) (r f i : ℕ) (hi : p.P ≤ i) :
    (lane p x y r f).queue i = 0 := by
  induction r generalizing i with
  | zero => simp [lane, laneRun, snapshot, encode, not_lt.mpr hi]
  | succ r ih =>
    change (advance D _ (lane p x y r f)).queue i = 0
    unfold advance
    split <;> apply ih <;> omega

theorem lane_more (p : Plan) (x y : Rows D) (r f : ℕ) :
    lane p x y (r+1) f =
      advance D (decide ((r+1)%p.T = 0)) (lane p x y r f) := rfl

theorem digit_small {m : ZMod D.q} (hm : m = 0 ∨ m = 1) (v : ℕ) :
    zabs ((↑(v % 2) : ZMod D.q) - m) ≤ 16 := by
  have hb : ∀ z : ℕ, z ≤ 1 → zabs (z : ZMod D.q) ≤ 1 := by
    intro z hz
    rw [← Int.cast_natCast]
    exact (zabs_intCast_le _).trans (by rw [Int.natAbs_natCast]; exact hz)
  rw [sub_eq_add_neg]
  apply (zabs_add_le _ _).trans
  rw [zabs_neg]
  have h1 : zabs m ≤ 1 := by
    rcases hm with hm | hm
    · simpa [hm] using hb 0 (by decide)
    · simpa [hm] using hb 1 le_rfl
  exact (Nat.add_le_add (hb _ (by omega)) h1).trans (by decide)

theorem unit_ne_zero (D : Dims) : (1 : ZMod D.q) ≠ 0 := by
  have : Fact (1 < D.q) := ⟨D.one_lt_q⟩
  exact one_ne_zero

theorem after_live (h : Lanes p s t x y r) (hl : Loaded p e t u)
    (hz : marker e t = if (r+1) % p.T = 0 then 1 else 0) {f : ℕ} (hf : f < p.T) :
    (u "L" f).val = (lane p x y (r+1) f).live := by
  rw [hl.live f hf, hz, lane_more, advance]
  by_cases hc : (r+1) % p.T = 0
  · simp only [hc, ite_true, decide_true, ite_eq_right (unit_ne_zero D)]
    simpa only [one_mul] using h.todo f hf 1 p.P_pos
  · simp only [hc, ite_false, decide_false, ite_true, Bool.false_eq_true]
    rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _)),
      h.left f hf]

theorem after_queue (h : Lanes p s t x y r) (hl : Loaded p e t u)
    (hz : marker e t = if (r+1) % p.T = 0 then 1 else 0) {f : ℕ} (hf : f < p.T)
    {i : ℕ} (hi : i ≤ p.P) :
    (u "Q" (i*p.T+f)).val = (lane p x y (r+1) f).queue i := by
  rcases hi.eq_or_lt with hi | hi
  · subst i
    rw [hl.tail _ (Nat.le_add_right _ _), h.todo f hf _ le_rfl, lane_tail _ _ _ _ _ _ le_rfl,
      lane_tail _ _ _ _ _ _ le_rfl]
  rw [hl.queue _ (stripe_lt hi hf), hz, lane_more, advance]
  by_cases hc : (r+1) % p.T = 0
  · simp only [hc, ite_true, decide_true, ite_eq_right (unit_ne_zero D)]
    rw [show p.T + (i*p.T+f) = (i+1)*p.T+f by ring]
    exact h.todo f hf _ hi
  · simp only [hc, ite_false, decide_false, ite_true, Bool.false_eq_true]
    exact h.todo f hf _ hi.le

theorem after_base (h : Lanes p s t x y r) {f : ℕ} (hf : f < p.T) {i : ℕ} (hi : i < 2*p.P) :
    t "R" (i*p.T+f) = push (D := D) (lane p x y r f).base i := by
  cases i with
  | zero => simpa [push] using h.pad f hf
  | succ i =>
    rw [show (i+1)*p.T+f = p.T+(i*p.T+f) by ring]
    exact h.base f hf i (by omega)

set_option maxHeartbeats 900000 in
theorem after_tick (h : Lanes p s t x y r) (hl : Loaded p e t u)
    (hz : marker e t = if (r+1) % p.T = 0 then 1 else 0)
    {w : Bank D} (hw : Foldup p e u w) : Lanes p s w x y (r+1) := by
  have he : marker e u = if (r+1) % p.T = 0 then 1 else 0 := by
    rw [marker, hl.frame "H" (by decide)]
    exact hz
  have kept : ∀ b, b ∉ ["L","Dg","Q"] → u b = t b := hl.frame
  have kr := kept "R" (by decide)
  have kv := kept "V" (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro b hb
    have key : b ∉ ["Dg","digitBit","V","A","J","R"] ∧ b ∉ ["L","Dg","Q"] := by
      simp [gridNames] at hb
      simp only [List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true, and_true]
      tauto
    rw [hw.frame b key.1, kept b key.2, h.frame b hb]
  · rw [hw.frame "O" (by decide), kept "O" (by decide), h.zero]
  · rw [hw.frame "H" (by decide), kept "H" (by decide)]
    exact h.pulses
  · rw [hw.frame "L" (by decide)]
    exact fun _ hf => after_live h hl hz hf
  · rw [hw.frame "Q" (by decide)]
    exact fun _ hf _ hi => after_queue h hl hz hf hi
  · intro f hf
    rw [hw.leading _ hf, kr, h.pad _ hf]
  · intro f hf i hi
    rw [hw.base _ (stripe_range hf hi), he, kr, h.base f hf _ hi, after_base h hf hi,
      lane_more, advance]
    by_cases hc : (r+1) % p.T = 0 <;>
      simp only [hc, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
        ite_eq_right (unit_ne_zero D)]
  · intro f hf i hi
    rw [hw.scale _ (stripe_range hf hi), he, kr, kv, h.pow f hf _ hi, after_base h hf hi,
      lane_more, advance]
    by_cases hc : (r+1) % p.T = 0 <;>
      simp only [hc, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
        ite_eq_right (unit_ne_zero D)]
  · intro f hf i hi
    rw [hw.acc _ (stripe_range hf hi), (flat_coordinates p i hf).2, hl.digit _ hf,
      hz, h.left _ hf, kept "A" (by decide), kv, h.pow _ hf _ hi, h.sum _ hf _ hi,
      lane_more, advance]
    simp

theorem run_ticks (loader : LoadSpec) (folder : FoldSpec) (a : Params D p e)
    (hi : Lanes p s t x y 0) :
    ∃ w, Runs D κ p e (.loop "r" "F" Grid.tick) t w ∧ Lanes p s w x y (span p) := by
  refine Runs.loop_inv (I := fun r w => Lanes p s w x y r) a.f hi ?_
  intro r hr v hv
  have b := a.bind "r" r (by decide)
  have hre : bindVar e "r" r "r" = r := by simp [bindVar]
  have hz : marker (bindVar e "r" r) v = if (r+1) % p.T = 0 then 1 else 0 := by
    rw [marker, hre, Nat.add_comm 1, hv.pulses _ (by have := p.T_pos; omega)]
  obtain ⟨l,hl,gl⟩ := loader (κ := κ) (s := v) b (hre.symm ▸ hr)
  have hd : ∀ i < p.T, zabs (l "Dg" i) ≤ 16 := by
    intro i hi
    rw [gl.digit _ hi]
    exact digit_small (by rw [hz]; split <;> simp) _
  obtain ⟨w,hw,gw⟩ := folder (κ := κ) b (hre.symm ▸ hr) hd
  exact ⟨w, tick_eq ▸ hl.append hw, after_tick hv gl hz gw⟩

def combine : Node :=
  .loop "c" "F" (Grid.add (cell "Z") (cell "A") (cell "A" "c" "F"))

theorem combine_run (a : Params D p e) (t : Bank D) :
    ∃ w, Runs D κ p e combine t w ∧ Preserves t w ["Z"] ∧
      ∀ j < span p, w "Z" j = t "A" j + t "A" (span p+j) := by
  let I := fun i (w : Bank D) => Preserves t w ["Z"] ∧
    ∀ j < i, w "Z" j = t "A" j + t "A" (span p+j)
  unfold combine
  refine Runs.loop_inv (I := I) a.f ⟨fun _ _ => rfl, by simp⟩ ?_
  rintro i hi u ⟨kept, hu⟩
  let e' := bindVar e "c" i
  have hd : (cell "Z").idx.eval κ e' = i := by simp [cell, Index.eval, Size.eval, e', bindVar]
  have hl : (cell "A").idx.eval κ e' = i := hd
  have hh : (cell "A" "c" "F").idx.eval κ e' = span p+i := by
    simp [cell, Index.eval, Size.eval, e', bindVar, a.f, Nat.add_comm]
  have ha : FitsRef D κ p e' (cell "Z") := ⟨by rw [hd]; change i+1 ≤ 3*span p; omega, by decide⟩
  have hb : FitsRef D κ p e' (cell "A") := ⟨by rw [hl]; change i+1 ≤ 3*span p; omega, by decide⟩
  have hc : FitsRef D κ p e' (cell "A" "c" "F") := ⟨by rw [hh]; change span p+i+1 ≤ 3*span p; omega, by decide⟩
  refine ⟨_, Runs.add (s := u) (a.bind "c" i (by decide)).k ha hb hc, ?_⟩
  unfold set get
  rw [hd,hl,hh]
  refine ⟨fun b h => ?_,fun j hj => ?_⟩
  · have : b ≠ "Z" := by simpa using h
    show put u "Z" i _ b = t b
    rw [put, Function.update_of_ne this, kept b h]
  · change put u "Z" i (u "A" i + u "A" (span p+i)) "Z" j = _
    rw [put, Function.update_self, kept "A" (by decide)]
    rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with he|hlt
    · subst j; rw [Function.update_self]
    · rw [Function.update_of_ne hlt.ne, hu _ hlt]

def GridSpec : Prop :=
  ∀ {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D} {x y : Rows D},
    Params D p e → s "U" 0 = 1 → Holds p s "X" x → Holds p s "Y" y →
      ∃ w, Runs D κ p e Grid.body s w ∧ Preserves s w ("Z" :: gridNames) ∧ w "O" 0 = 0 ∧
        Holds p w "Z" (fun f i => scan D p (x f) (y f) i + scan D p (x f) (y f) (p.P+i))

theorem grid_of_ticks (start : StartSpec) (loader : LoadSpec) (folder : FoldSpec) :
    GridSpec := by
  intro D κ p e s x y a unit hx hy
  obtain ⟨t,ht,st⟩ := start (κ := κ) a unit
  obtain ⟨u,hu,h⟩ := run_ticks (κ := κ) loader folder a (after_start hx hy st)
  obtain ⟨w,hw,fr,z⟩ := combine_run (κ := κ) a u
  refine ⟨w, Runs.cons ht (Runs.cons hu (Runs.cons hw Runs.nil)), ?_, ?_, ?_⟩
  · intro b hb
    simp only [List.mem_cons, not_or] at hb
    rw [fr _ (by simp [hb.1]), h.frame _ hb.2]
  · rw [fr "O" (by decide), h.zero]
  · intro f hf i hi
    rw [z _ (stripe_lt hi hf), h.sum f hf i (by omega),
      show span p+(i*p.T+f) = (p.P+i)*p.T+f by unfold span; ring,
      h.sum f hf (p.P+i) (by omega)]
    simp only [lane, span, lane_correct]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
