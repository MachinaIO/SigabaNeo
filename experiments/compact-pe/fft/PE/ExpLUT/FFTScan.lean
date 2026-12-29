import PE.ExpLUT.RunStripeTransform

/-!
# Coefficient scans with a single destination

Source and destination buffers may alias. Each step sees the original
operands because it touches only the current index. No input/output
copies, unpriced gathers, or assumptions about scratch contents are needed.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid

variable {D : Dims} {κ F : ℕ} {p : Plan} {e : Env} {s : Bank D} {z : String}

structure Room (D : Dims) (p : Plan) (e : Env) (F : ℕ) : Prop where
  k : e "K" = D.K
  f : e "F" = F
  capacity : F ≤ 3 * span p

theorem Room.bind (h : Room D p e F) (v : String) (j : ℕ)
    (h₁ : v ≠ "K" := by decide) (h₂ : v ≠ "F" := by decide) :
    Room D p (bindVar e v j) F := by
  exact ⟨by simp [bindVar,Ne.symm h₁,h.k],by simp [bindVar,Ne.symm h₂,h.f],h.capacity⟩

theorem Room.fits (h : Room D p e F) (hz : z ∈ localNames) :
    F ≤ cap D p z := by
  have distinct : ∀ b ∈ localNames, b ≠ "PX" ∧ b ≠ "PY" ∧ b ≠ "PZ" ∧ b ≠ "table" := by
    simp [localNames]
  obtain ⟨a,b,c,d⟩ := distinct z hz
  simpa [cap,a,b,c,d,hz] using h.capacity

def LaneOp.sources : LaneOp → List String
  | .copy x | .half x | .digit x _ => [x]
  | .add x y | .sub x y => [x,y]
  | .choose c x y => [c,x,y]
  | .unit => []

def LaneOp.val (κ : ℕ) (e : Env) (s : Bank D) (j : ℕ) : LaneOp → ZMod D.q
  | .copy x => s x j
  | .add x y => s x j + s y j
  | .sub x y => s x j - s y j
  | .half x => (2 : ZMod D.q)^(D.K-1) * s x j
  | .digit x bit => (slice 1 (bit.eval κ (bindVar e "c" j)) (s x j).val : ℕ)
  | .choose c x y => if s c j = 0 then s y j else s x j
  | .unit => s "U" 0

def writes (s : Bank D) (z : String) (n : ℕ) (v : Mem D) : Bank D :=
  Function.update s z (fun j => if j < n then v j else s z j)

theorem writes_before {n j : ℕ} (v : Mem D) (hj : j < n) : writes s z n v z j = v j := by
  simp [writes,hj]

theorem writes_other {n : ℕ} (v : Mem D) {x : String} (hx : x ≠ z) :
    writes s z n v x = s x := Function.update_of_ne hx _ _

theorem writes_frame (n : ℕ) (v : Mem D) : Preserves s (writes s z n v) [z] :=
  fun x hx => writes_other _ (by simpa using hx)

theorem writes_current (n : ℕ) (v : Mem D) (b : String) :
    writes s z n v b n = s b n := by
  by_cases h : b = z <;> simp [writes,h]

theorem writes_succ (n : ℕ) (v : Mem D) :
    put (writes s z n v) z n (v n) = writes s z (n+1) v := by
  simp only [put,writes,Function.update_self,Function.update_idem]
  congr 1
  funext j
  by_cases hj : j = n
  · subst j; simp
  · simp only [Function.update_of_ne hj,show j < n+1 ↔ j < n by omega]

private theorem cell_addr (b : String) (j : ℕ) :
    (cell b).idx.eval κ (bindVar e "c" j) = j := by simp [cell,Index.eval,Size.eval,bindVar]

private theorem cell_read (b : String) (j : ℕ) :
    get s κ (bindVar e "c" j) (cell b) = s b j := by rw [Stripes.get,cell_addr]; rfl

private theorem cell_write (b : String) (j : ℕ) (v : ZMod D.q) :
    set s κ (bindVar e "c" j) (cell b) v = put s b j v := by
  rw [Stripes.set,cell_addr]; rfl

theorem lane_run (o : LaneOp) (h : Room D p e F) (hz : z ∈ localNames)
    (ha : ∀ x ∈ o.sources, x ∈ localNames) {j : ℕ} (hj : j < F) :
    Runs D κ p (bindVar e "c" j) (o.code z) s (put s z j (o.val κ e s j)) := by
  have fit (b : String) (hb : b ∈ localNames) : FitsRef D κ p (bindVar e "c" j) (cell b) := by
    unfold FitsRef
    rw [cell_addr]
    exact ⟨hj.trans_le (h.fits hb),by decide⟩
  have hk := (h.bind "c" j).k
  have out := fit z hz
  cases o with
  | copy x =>
    simpa only [LaneOp.val,LaneOp.code,cell_read,cell_write] using
      Runs.copy_one (s := s) out (fit x (ha _ (by simp [LaneOp.sources])))
  | add x y =>
    simpa only [LaneOp.val,LaneOp.code,cell_read,cell_write] using
      Runs.add (s := s) hk out (fit x (ha _ (by simp [LaneOp.sources])))
        (fit y (ha _ (by simp [LaneOp.sources])))
  | sub x y =>
    simpa only [LaneOp.val,LaneOp.code,cell_read,cell_write] using
      Runs.sub (s := s) hk out (fit x (ha _ (by simp [LaneOp.sources])))
        (fit y (ha _ (by simp [LaneOp.sources])))
  | half x =>
    simpa only [LaneOp.val,LaneOp.code,cell_read,cell_write] using
      Runs.half (s := s) hk out (fit x (ha _ (by simp [LaneOp.sources])))
  | digit x i =>
    simpa only [LaneOp.val,LaneOp.code,cell_read,cell_write] using
      Runs.bit (s := s) (i := i) hk out (fit x (ha _ (by simp [LaneOp.sources])))
  | choose c x y =>
    simpa only [LaneOp.val,LaneOp.code,cell_read,cell_write] using
      Runs.sel (s := s) out (fit c (ha _ (by simp [LaneOp.sources])))
        (fit x (ha _ (by simp [LaneOp.sources]))) (fit y (ha _ (by simp [LaneOp.sources])))
  | unit =>
    have u : FitsRef D κ p (bindVar e "c" j) (ptr "U") := local_fits (by decide)
    have r := Runs.copy_one (s := s) out u
    rw [cell_write] at r
    exact r

/-- The result is independent of the initial destination, except for the suffix
and any deliberately aliased source. -/
theorem scan_run (o : LaneOp) (h : Room D p e F) (hz : z ∈ localNames) (hu : z ≠ "U")
    (ha : ∀ x ∈ o.sources, x ∈ localNames) :
    Runs D κ p e (scanTo z o) s (writes s z F (fun j => o.val κ e s j)) := by
  let v := fun j => o.val κ e s j
  have h0 : writes s z 0 v = s := by simp [writes]
  have r : Runs D κ p e (scanTo z o) (writes s z 0 v) (writes s z F v) := by
    refine Runs.loop (v := fun j => writes s z j v) (show Size.eval κ e "F" = F from h.f) ?_
    intro j hj
    have he : o.val κ e (writes s z j v) j = v j := by
      unfold v
      cases o <;> simp only [LaneOp.val,writes_current,writes_other _ (Ne.symm hu)]
    rw [← writes_succ, ← he]
    exact lane_run _ h hz ha hj
  rwa [h0] at r

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep
