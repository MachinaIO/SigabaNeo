import PE.ExpLUT.Practical.FastWords.Roots

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

abbrev RowC := ℕ → C

/-- Cascading contiguous spans. The two branches read the same pre-stage pair. -/
def spans (w : ℕ → RowC) (x : RowC) : ℕ → ℕ → ℕ → C
  | 0,b,_ => x b
  | k+1,b,j =>
    let i := j%2^k
    let u := spans w x k b i
    let v := (spans w x k (b+2^k) i).times (w k i)
    if j < 2^k then u.plus v else u.minus v

theorem spans_rel {w : ℕ → RowC} {W : Twiddle} {x : RowC} {v : RowData} {b : ℕ} {B : ℝ}
    (hb : B < 2^64) (hr : Bounded W B k v)
    (hx : ∀ i < 2^k, Rel (x (b+i)) (v (rev k i)))
    (hw : ∀ l < k, ∀ i < 2^l, Rel (w l i) (W l i)) (j : ℕ) :
    Rel (spans w x k b j) (radix W k v j) := by
  induction k generalizing b v j with
  | zero => simpa [spans,radix,rev] using hx 0 (by decide)
  | succ k ih =>
    obtain ⟨hu,hv,hm,ht⟩ := hr
    have wt : ∀ l < k, ∀ i < 2^l, Rel (w l i) (W l i) :=
      fun l hl => hw l (by omega)
    have hi := Nat.mod_lt j (by positivity : 0 < 2^k)
    have hu' := ih (b := b) hu (by
      intro i hi
      rw [ev,← rev_low hi]
      exact hx i (by rw [pow_succ];omega)) wt (j%2^k)
    have hv' := ih (b := b+2^k) hv (by
      intro i hi
      rw [od,← rev_high hi,show b+2^k+i=b+(i+2^k) by omega]
      exact hx _ (by rw [pow_succ];omega)) wt (j%2^k)
    have hz := hv'.times (hw k (by omega) _ hi) ((hm _ hi).1.trans_lt hb)
      ((hm _ hi).2.trans_lt hb)
    have h := (ht j).trans_lt hb
    rw [radix] at h
    rw [spans,radix]
    simp only [select] at h ⊢
    split at h <;> rename_i he
    · rw [ite_eq_left he,ite_eq_left he]
      exact hu'.plus hz h
    · rw [ite_eq_right he,ite_eq_right he]
      exact hu'.minus hz h

def fetch (x : Fin n → C) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else c0
def stageRoots (n d : ℕ) (inv : Bool) (k i : ℕ) :=
  let z := tableC n d (i*(2*n/2^(k+1)))
  if inv then z.star else z

def forward (d : ℕ) (x : Fin n → C) (j : Fin n) :=
  let z := fun i => (fetch x i).times (tableC n d i)
  spans (stageRoots n d false) (fun i => z (rev (d+1) i)) (d+1) 0 j

def backward (d : ℕ) (x : Fin n → C) (j : Fin n) :=
  let y := spans (stageRoots n d true) (fun i => fetch x (rev (d+1) i)) (d+1) 0 j
  (y.times (tableC n d j).star).over (Q.int n)

variable {e B : ℝ} {x : Fin p.n → C} {v : Fin p.n → ℂ}

theorem forward_rel (a : Plan p d e) (hd : d ≤ 14)
    (h : ForwardRange d v B) (hb : B ≤ 2^63) (hx : ∀ i, Rel (x i) (v i)) (j : Fin p.n) :
    Rel (forward d x j) (forwardQ d v j) := by
  unfold forward forwardQ
  simp only [run_eq]
  refine spans_rel (hb.trans_lt (by norm_num)) h.2.1 ?_ ?_ _
  · intro i hi
    have hr := rev_lt hi
    rw [← a.length] at hr
    rw [zero_add,fetch,dite_eq_left hr,twist,readRow,dite_eq_left hr]
    exact (hx _).small (table_rel hd a.length _) ((h.1 ⟨_,hr⟩).trans hb)
  · exact fun _ _ _ _ => table_rel hd a.length _

theorem backward_rel (a : Plan p d e) (hd : d ≤ 14)
    (h : InverseRange d v) (hx : ∀ i, Rel (x i) (v i)) (j : Fin p.n) :
    Rel (backward d x j) (inverseQ d v j) := by
  let r := starRow (roots p.n d)
  have hu : Rel (spans (stageRoots p.n d true) (fun i => fetch x (rev (d+1) i)) (d+1) 0 j)
      (run (d+1) p.n r (readRow v) j) := by
    rw [run_eq]
    refine spans_rel (by norm_num : (2:ℝ)^63 < 2^64) h.1 ?_ ?_ _
    · intro i hi
      have hr := rev_lt hi
      rw [← a.length] at hr
      rw [zero_add,fetch,dite_eq_left hr,readRow,dite_eq_left hr]
      exact hx _
    · exact fun _ _ _ _ => (table_rel hd a.length _).star
  obtain ⟨ht,hv,ho⟩ := h.2 j
  have hn : p.n ≤ 32768 := a.length.le.trans (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hd))
  have hz := repInt (z := p.n) (by rw [Int.natAbs_natCast];exact hn.trans_lt (by decide))
  rw [Int.cast_natCast] at hz
  rw [inverseQ,← Complex.ofReal_natCast] at ho ⊢
  exact (hu.times (table_rel hd a.length j).star ht hv).over hz
    (by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne') (ho.trans (by norm_num))

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
