import PE.ExpLUT.RunStripePassSpec

/-! # Saving a forward row and folding an outer slot into the padded input -/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

namespace StageProof

variable {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D}

/-- A prefix of writes at distinct addresses. The last clause covers both other
frequencies in the interleaved table and the padding after the input prefix. -/
private structure Written (s : Bank D) (dst : String) (addr : ℕ → ℕ) (value : Mem D)
    (n : ℕ) (t : Bank D) : Prop where
  frame : Preserves s t [dst]
  done : ∀ i < n, t dst (addr i) = value i
  keep : ∀ j, (∀ i < n, j ≠ addr i) → t dst j = s dst j

private theorem scatter {dst : String} {sz : Size} {body : Node} {n : ℕ}
    (addr : ℕ → ℕ) (value : Mem D) (hn : sz.eval κ e = n)
    (distinct : Function.Injective addr)
    (step : ∀ i < n, ∀ v : Bank D, Preserves s v [dst] →
      Runs D κ p (bindVar e "c" i) body v (put v dst (addr i) (value i))) :
    ∃ t, Runs D κ p e (.loop "c" sz body) s t ∧ Written s dst addr value n t := by
  refine Runs.loop_inv (I := Written s dst addr value) hn
    ⟨fun _ _ => rfl, by simp, fun _ _ => rfl⟩ ?_
  intro i hi v hv
  refine ⟨_, step i hi v hv.frame, ?_, ?_, ?_⟩
  · intro b hb
    have ne : b ≠ dst := by simpa using hb
    rw [put, Function.update_of_ne ne, hv.frame b hb]
  · intro j hj
    rw [put, Function.update_self]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
    · rw [Function.update_of_ne (distinct.ne lt.ne), hv.done j lt]
    · exact Function.update_self _ _ _
  · intro j hj
    rw [put, Function.update_self, Function.update_of_ne (hj i (Nat.lt_succ_self i))]
    exact hv.keep j fun k hk => hj k (Nat.lt_succ_of_lt hk)

private theorem cell_idx (κ : ℕ) (e : Env) (i : ℕ) (b : String) :
    (cell b).idx.eval κ (bindVar e "c" i) = i := by
  simp [cell, Index.eval, Size.eval, bindVar]

private theorem fit {r : Ref} {i : ℕ} (idx : r.idx.eval κ e = i)
    (bound : i < cap D p r.buf) : FitsRef D κ p e r :=
  ⟨by rw [idx]; exact bound, by decide⟩

private def entry : Ref := ⟨"table",0,[("c","T"),("k",1)]⟩

private theorem save (h : Params D p e) (hk : e "k" < p.T) (s : Bank D) :
    ∃ t, Runs D κ p e (Slots.saveRow false) s t ∧
      Written s "table" (fun i => i*p.T + e "k") (s "sum") (span p) t := by
  change ∃ t, Runs D κ p e (.loop "c" "F" (.copy entry (cell "sum") 1)) s t ∧ _
  apply scatter _ _ (show Size.eval κ e "F" = span p from h.f)
  · intro i j eq
    have hd := congrArg (· / p.T) eq
    exact (flat_coordinates p i hk).1.symm.trans (hd.trans (flat_coordinates p j hk).1)
  intro i hi v fr
  have dst : entry.idx.eval κ (bindVar e "c" i) = i*p.T + e "k" := by
    simp [entry, Index.eval, Size.eval, bindVar, h.t, Nat.mul_comm]
  have bound : i*p.T + e "k" < span p * p.T := by
    have hmul := Nat.mul_le_mul_right p.T (show i+1 ≤ span p from hi)
    rw [Nat.succ_mul] at hmul
    omega
  have src := cell_idx κ e i "sum"
  have r := Runs.copy_one (s := v) (D := D) (p := p) (fit dst bound)
    (fit src (show i < 3 * span p by omega))
  unfold set get at r
  rw [dst, src] at r
  change Runs _ _ _ _ _ v (put v "table" _ (v "sum" i)) at r
  rw [fr "sum" (by decide)] at r
  exact r

private theorem clear (h : Params D p e) (hz : s "O" 0 = 0) :
    ∃ t, Runs D κ p e (Slots.zero "input") s t ∧
      Written s "input" id (fun _ => 0) (span p) t := by
  unfold Slots.zero
  apply scatter _ _ (show Size.eval κ e "F" = span p from h.f) Function.injective_id
  intro i hi v fr
  have dst := cell_idx κ e i "input"
  have src : (ptr "O").idx.eval κ (bindVar e "c" i) = 0 := rfl
  have r := Runs.copy_one (s := v) (D := D) (p := p)
    (fit dst (show i < 3 * span p by omega)) (fit src (show 0 < 3 * span p by omega))
  unfold set get at r
  rw [dst, src] at r
  change Runs _ _ _ _ _ v (put v "input" i (v "O" 0)) at r
  rw [fr "O" (by decide), hz] at r
  exact r

private def folded (e : Env) (x : Mem D) (i : ℕ) : ZMod D.q :=
  x (e "slot"*(2*e "n")+i) - x (e "slot"*(2*e "n")+(e "n"+i))

private def subtract (b : String) : Node :=
  sub (cell "input") (Slots.outerRef b) (Slots.outerRef b "n")

private theorem fold (h : Params D p e) {b : String} (hb : b = "PX" ∨ b = "PY")
    (hs : (e "slot"+1)*(2*e "n") ≤ 8*D.N) (s : Bank D) :
    ∃ t, Runs D κ p e (.loop "c" "n" (subtract b)) s t ∧
      Written s "input" id (folded (D := D) e (s b)) (e "n") t := by
  have capB : cap D p b = 8*D.N := by rcases hb with rfl | rfl <;> rfl
  have ne : b ∉ ["input"] := by rcases hb with rfl | rfl <;> decide
  have spanN : span p = 8*e "n" := by rw [h.n, span_degree]
  rw [Nat.succ_mul] at hs
  apply scatter (n := e "n") _ _ rfl Function.injective_id
  intro i hi v fr
  have dst := cell_idx κ e i "input"
  have lo : (Slots.outerRef b).idx.eval κ (bindVar e "c" i) = e "slot"*(2*e "n")+i := by
    simp [Slots.outerRef, Index.eval, Size.eval, bindVar, Nat.mul_comm]
  have high : (Slots.outerRef b "n").idx.eval κ (bindVar e "c" i) =
      e "slot"*(2*e "n")+(e "n"+i) := by
    simp [Slots.outerRef, Index.eval, Size.eval, bindVar, Nat.mul_comm, Nat.add_left_comm]
  have left : e "slot"*(2*e "n")+i < cap D p b := by rw [capB]; omega
  have right : e "slot"*(2*e "n")+(e "n"+i) < cap D p b := by rw [capB]; omega
  have r := Runs.sub (s := v) (p := p) (h.bind "c" i (by decide)).k
    (fit dst (show i < 3 * span p by omega)) (fit lo left) (fit high right)
  unfold set get at r
  rw [dst, lo, high] at r
  change Runs _ _ _ _ _ v (put v "input" i (folded (D := D) e (v b) i)) at r
  rw [fr b ne] at r
  exact r

end StageProof

/-- Saving a forward row changes only the frequency selected by the outer loop. -/
theorem stage_grid : StageSpec := by
  intro D κ p e s h hk
  obtain ⟨t, run, writes⟩ := StageProof.save (κ := κ) h hk s
  refine ⟨t, run, writes.frame, ?_⟩
  intro f hf i hi
  by_cases he : f = e "k"
  · rw [ite_eq_left he, he]
    exact writes.done i (hi.trans (period_lt_span p))
  rw [ite_eq_right he]
  apply writes.keep
  intro j _ eq
  have hm := congrArg (· % p.T) eq
  exact he ((flat_coordinates p i hf).2.symm.trans (hm.trans (flat_coordinates p j hk).2))

/-- Clear the entire padded input, then subtract the upper half of this slot
from the lower half. The outer banks remain unchanged through both loops. -/
theorem inputs_grid : FoldInputSpec := by
  intro D κ p e s b h hz hb hs
  obtain ⟨v, clear, zeros⟩ := StageProof.clear (κ := κ) h hz
  obtain ⟨t, fold, writes⟩ := StageProof.fold (κ := κ) h hb hs v
  refine ⟨t, Runs.cons clear (.cons fold .nil),
    fun a ha => (writes.frame a ha).trans (zeros.frame a ha), ?_⟩
  intro i hi
  by_cases hn : i < e "n"
  · rw [ite_eq_left hn, ← zeros.frame b (by rcases hb with rfl | rfl <;> decide)]
    exact writes.done i hn
  rw [ite_eq_right hn, writes.keep i (fun j hj => (show i ≠ j by omega))]
  exact zeros.done i hi

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
