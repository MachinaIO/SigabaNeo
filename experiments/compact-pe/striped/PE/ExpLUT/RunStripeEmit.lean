import PE.ExpLUT.RunStripePassSpec

/-! # Folding and emitting the inverse transform into one outer slot -/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

namespace EmitProof

variable {D : Dims} {κ i : ℕ} {p : Plan} {e : Env} {s : Bank D}

private def foldBody : Node := .seq [
  sub (cell "sum") (cell "spread") (cell "spread" "c" "n"),
  add (cell "sum") (cell "sum") (cell "spread" "c" (.mul 2 "n"))]

private def halfPass : Node := .loop "c" "n" (half (cell "sum") (cell "sum"))

private def storeBody : Node := .seq [
  .copy (Slots.outerRef "PZ") (cell "sum") 1,
  .copy (Slots.outerRef "PZ" "n") (ptr "O") 1]

/-- The three bands of spread occupy only the first 3n cells of the 8n span. -/
private theorem localFits (h : Params D p e) (hi : i < e "n") :
    let f := FitsRef D κ p (bindVar e "c" i)
    f (cell "sum") ∧ f (cell "spread") ∧ f (cell "spread" "c" "n") ∧
      f (cell "spread" "c" (.mul 2 "n")) ∧ f (ptr "O") := by
  have hs : span p = 8 * e "n" := by rw [h.n, span_degree]
  have fit {r : Ref} (hc : cap D p r.buf = 3 * span p)
      (hr : r.idx.eval κ (bindVar e "c" i) < 3 * span p) :
      FitsRef D κ p (bindVar e "c" i) r := ⟨hc.symm ▸ hr, by decide⟩
  refine ⟨fit rfl ?_, fit rfl ?_, fit rfl ?_, fit rfl ?_, fit rfl ?_⟩ <;>
    simp [cell, ptr, Index.eval, Size.eval, bindVar, hs] <;> omega

/-- Both the fold and each normalization pass write one word at a time.
The unread suffix of the sum bank is still the input to this pass. -/
private theorem sumPass {body : Node} (target : Mem D)
    (step : ∀ j < e "n", ∀ v : Bank D, Preserves s v ["sum"] → v "sum" j = s "sum" j →
      Runs D κ p (bindVar e "c" j) body v (put v "sum" j (target j))) :
    ∃ t, Runs D κ p e (.loop "c" "n" body) s t ∧ Preserves s t ["sum"] ∧
      ∀ j < e "n", t "sum" j = target j := by
  let I := fun k (v : Bank D) => Preserves s v ["sum"] ∧
    (∀ j < k, v "sum" j = target j) ∧ (∀ j, k ≤ j → v "sum" j = s "sum" j)
  have init : I 0 s := ⟨fun _ _ => rfl, by simp, fun _ _ => rfl⟩
  suffices h : ∃ t, Runs D κ p e (.loop "c" "n" body) s t ∧ I (e "n") t by
    obtain ⟨t, hr, hf, hd, _⟩ := h
    exact ⟨t, hr, hf, hd⟩
  apply Runs.loop_inv rfl init
  rintro j hj v ⟨hf, hd, hu⟩
  refine ⟨_, step j hj v hf (hu j le_rfl), ?_, ?_, ?_⟩
  · intro b hb
    exact (Function.update_of_ne (by simpa using hb : b ≠ "sum") _ _).trans (hf b hb)
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt|rfl
    · simp [put, hlt.ne, hd k hlt]
    · simp [put]
  · intro k hk
    simp [put, show k ≠ j by omega, hu k (by omega)]

private theorem foldPass (h : Params D p e) (s : Bank D) :
    ∃ t, Runs D κ p e (.loop "c" "n" foldBody) s t ∧ Preserves s t ["sum"] ∧
      ∀ j < e "n", t "sum" j = fold3 (e "n") (s "spread") j := by
  apply sumPass (fold3 (e "n") (s "spread"))
  intro j hj v hf _
  obtain ⟨hz, hx, hy, hw, _⟩ := localFits (κ := κ) h hj
  have hk := (h.bind "c" j (by decide)).k
  let u := put v "sum" j (s "spread" j - s "spread" (e "n" + j))
  refine Runs.cons (t := u) ?_ (.cons ?_ .nil)
  · simpa [set, get, cell, Index.eval, Size.eval, bindVar, u, hf "spread" (by decide)]
      using Runs.sub (s := v) hk hz hx hy
  · simpa [set, get, cell, Index.eval, Size.eval, bindVar, u, put, Function.update_idem,
      hf "spread" (by decide), fold3] using Runs.add (s := u) hk hz hz hw

private theorem halveOnce (h : Params D p e) (s : Bank D) :
    ∃ t, Runs D κ p e halfPass s t ∧ Preserves s t ["sum"] ∧
      ∀ j < e "n", t "sum" j = (2 : ZMod D.q)^(D.K-1) * s "sum" j := by
  apply sumPass (fun j => (2 : ZMod D.q)^(D.K-1) * s "sum" j)
  intro j hj v _ hu
  have hz := (localFits (κ := κ) h hj).1
  simpa [set, get, cell, Index.eval, Size.eval, bindVar, hu] using
    Runs.half (s := v) (h.bind "c" j (by decide)).k hz hz

private theorem normalizePass (h : Params D p e) (s : Bank D) :
    ∃ t, Runs D κ p e (.loop "g" "lgT" halfPass) s t ∧ Preserves s t ["sum"] ∧
      ∀ j < e "n", t "sum" j = ((2 : ZMod D.q)^(D.K-1))^(p.l+1) * s "sum" j := by
  refine Runs.loop_inv (I := fun k v => Preserves s v ["sum"] ∧
      ∀ j < e "n", v "sum" j = ((2 : ZMod D.q)^(D.K-1))^k * s "sum" j)
    (n := p.l+1) h.lt ⟨fun _ _ => rfl, by simp⟩ ?_
  rintro k _ v ⟨hf, hv⟩
  obtain ⟨w, hr, hw, hh⟩ := halveOnce (κ := κ) (h.bind "g" k (by decide)) v
  refine ⟨w, hr, fun b hb => (hw b hb).trans (hf b hb), ?_⟩
  intro j hj
  rw [hh j (by simpa [bindVar] using hj), hv j hj, pow_succ', mul_assoc]

private def offset (e : Env) := e "slot" * (2 * e "n")

private theorem storeStep (h : Params D p e) (hi : i < e "n")
    (bound : (e "slot"+1)*(2*e "n") ≤ 8*D.N) (v : Bank D) (hz : v "O" 0 = 0) :
    Runs D κ p (bindVar e "c" i) storeBody v
      (put (put v "PZ" (offset e + i) (v "sum" i)) "PZ" (offset e + (e "n" + i)) 0) := by
  have lo : (Slots.outerRef "PZ").idx.eval κ (bindVar e "c" i) = offset e + i := by
    simp [Slots.outerRef, Index.eval, Size.eval, bindVar, offset, mul_comm (e "slot")]
  have high : (Slots.outerRef "PZ" "n").idx.eval κ (bindVar e "c" i) =
      offset e + (e "n" + i) := by
    simp [Slots.outerRef, Index.eval, Size.eval, bindVar, offset, mul_comm (e "slot"),
      Nat.add_left_comm]
  rw [Nat.succ_mul] at bound
  change offset e + 2 * e "n" ≤ 8 * D.N at bound
  have fl : FitsRef D κ p (bindVar e "c" i) (Slots.outerRef "PZ") := by
    rw [FitsRef, lo]
    change offset e + i + 1 ≤ 8 * D.N ∧ 0 < 1
    omega
  have fh : FitsRef D κ p (bindVar e "c" i) (Slots.outerRef "PZ" "n") := by
    rw [FitsRef, high]
    change offset e + (e "n" + i) + 1 ≤ 8 * D.N ∧ 0 < 1
    omega
  obtain ⟨fs, _, _, _, fo⟩ := localFits (κ := κ) h hi
  let u := put v "PZ" (offset e + i) (v "sum" i)
  refine Runs.cons (t := u) ?_ (.cons ?_ .nil)
  · have r := Runs.copy_one (s := v) fl fs
    unfold set get at r
    rw [lo] at r
    simpa [Slots.outerRef, cell, Index.eval, Size.eval, bindVar, u] using r
  · have r := Runs.copy_one (s := u) fh fo
    unfold set get at r
    rw [high] at r
    have ho : u "O" 0 = 0 := by simp [u, put, hz]
    change Runs _ _ _ _ _ u (put u "PZ" _ (u "O" 0)) at r
    rw [ho] at r
    exact r

/-- Each iteration completes one position in both halves of this slot. -/
private structure Written (e : Env) (s : Bank D) (k : ℕ) (v : Bank D) : Prop where
  frame : Preserves s v ["PZ"]
  low : ∀ j < k, v "PZ" (offset e + j) = s "sum" j
  high : ∀ j < k, v "PZ" (offset e + (e "n" + j)) = 0
  earlier : ∀ j < offset e, v "PZ" j = s "PZ" j

private theorem storePass (h : Params D p e) (hz : s "O" 0 = 0)
    (bound : (e "slot"+1)*(2*e "n") ≤ 8*D.N) :
    ∃ t, Runs D κ p e (.loop "c" "n" storeBody) s t ∧ Written e s (e "n") t := by
  refine Runs.loop_inv (I := Written e s) rfl
    ⟨fun _ _ => rfl, by simp, by simp, fun _ _ => rfl⟩ ?_
  intro i hi v hv
  have ho : v "O" 0 = 0 := by rw [hv.frame "O" (by decide), hz]
  refine ⟨_, storeStep h hi bound v ho, ?_⟩
  constructor
  · intro b hb
    have ne : b ≠ "PZ" := by simpa using hb
    simp [put, ne, hv.frame b hb]
  · intro j hj
    have ne : offset e + j ≠ offset e + (e "n" + i) := by omega
    unfold put
    rw [Function.update_self, Function.update_of_ne ne, Function.update_self]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt|rfl
    · rw [Function.update_of_ne (by omega : offset e + j ≠ offset e + i), hv.low j hlt]
    · rw [Function.update_self, hv.frame "sum" (by decide)]
  · intro j hj
    unfold put
    rw [Function.update_self]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt|rfl
    · rw [Function.update_of_ne (by omega : offset e + (e "n"+j) ≠ offset e + (e "n"+i)),
        Function.update_self, Function.update_of_ne (by omega : offset e + (e "n"+j) ≠ offset e + i),
        hv.high j hlt]
    · rw [Function.update_self]
  · intro j hj
    unfold put
    rw [Function.update_self, Function.update_of_ne (by omega : j ≠ offset e + (e "n"+i)),
      Function.update_self, Function.update_of_ne (by omega : j ≠ offset e + i), hv.earlier j hj]

end EmitProof

open EmitProof in
/-- Fold three bands, normalize once per transform level and zero the high half. -/
theorem emit_grid : EmitSpec := by
  intro D κ p e s h hz bound
  obtain ⟨u, fold, fu, hu⟩ := foldPass (κ := κ) h s
  obtain ⟨v, norm, fv, hv⟩ := normalizePass (κ := κ) h u
  have ho : v "O" 0 = 0 := by rw [fv "O" (by decide), fu "O" (by decide), hz]
  obtain ⟨t, store, ht⟩ := storePass (κ := κ) h ho bound
  refine ⟨t, Runs.cons fold (.cons norm (.cons store .nil)), ?_, ?_, ?_⟩
  · intro b hb
    simp at hb
    rw [ht.frame b (by simp [hb]), fv b (by simp [hb]), fu b (by simp [hb])]
  · intro i hi
    change t "PZ" (offset e + i) = _
    by_cases hl : i < e "n"
    · rw [ite_eq_left hl, ht.low i hl, hv i hl, hu i hl]
    · rw [ite_eq_right hl]
      simpa only [Nat.add_sub_of_le (Nat.le_of_not_lt hl)] using
        ht.high (i - e "n") (by omega)
  · intro i hi
    rw [ht.earlier i hi, fv "PZ" (by decide), fu "PZ" (by decide)]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
