import SigabaNeoStd.Lattices.GPU.Circuit.Reduction

/-! The CUDA loop keeps the first acceptable word. A right-associated selection
network computes that same result with one comparison per trial. -/
namespace SigabaNeo.Lattices.GPU.Rns
open Fixed.Unsigned (Word U64 Context Flag)
open PtxSym

private theorem accepted (q : ℕ) (lim : UInt64) (b : ByteArray) (i : ℕ)
    (u : UInt64) (ts : List ℕ) :
    ts.foldl (uniformTrialStep q lim b i) (true, u) = (true, u) := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem trials_cons (q : ℕ) (lim : UInt64) (b : ByteArray) (i t : ℕ) :
    uniformCoeffRaw q lim b i (t+1) =
      let a := wordAt b i
      let p := modNormParams q
      if a.toNat < lim.toNat then (true, remWord64 p.pow2s p.s p.d p.v a)
      else uniformCoeffRaw q lim b (i+1) t := by
  rw [uniformCoeffRaw, List.range_succ_eq_map, List.foldl_cons]
  let a := wordAt b i
  let p := modNormParams q
  have he : uniformTrialStep q lim b i (false, 0) 0 =
      if a.toNat < lim.toNat then (true, remWord64 p.pow2s p.s p.d p.v a) else (false, 0) := rfl
  rw [he]
  by_cases h : a.toNat < lim.toNat
  · rw [ite_eq_left h, accepted]
    exact (ite_eq_left h).symm
  · rw [ite_eq_right h, List.foldl_map]
    have hs : (fun acc t => uniformTrialStep q lim b i acc (t+1)) =
        uniformTrialStep q lim b (i+1) := by
      funext acc t
      unfold uniformTrialStep
      rw [show i + (t+1) = i+1+t by omega]
    rw [hs]
    exact (ite_eq_right h).symm

structure Trial (C : Context) where
  found : Flag C
  data : U64 C

variable {C : Context}

def Trial.eval (s : Trial C) (x : C.Input) : Bool × UInt64 := (s.found.test x, s.data.value x)

/-- Select the first accepted word in tape order. The transformation may
be the identity when a kernel converts only the final successful draw. -/
def firstBelow (lim : UInt64) (v : Wires C) (convert : U64 C → U64 C) : ℕ → ℕ → Trial C
  | _, 0 => ⟨.lit false, .lit 0⟩
  | i, t+1 =>
    let rest := firstBelow lim v convert (i+1) t
    let ok := (v i).lt (.lit lim)
    ⟨ok.or rest.found, Word.choose ok (convert (v i)) rest.data⟩

def scan (q : ℕ) (lim : UInt64) (v : Wires C) :=
  firstBelow lim v (rem (modNormParams q))

theorem scan_eval (q : ℕ) (lim : UInt64) (v : Wires C) (x : C.Input)
    (b : ByteArray) (hv : ∀ i, (v i).value x = wordAt b i) (i t : ℕ) :
    (scan q lim v i t).eval x = uniformCoeffRaw q lim b i t := by
  unfold scan
  induction t generalizing i with
  | zero =>
    simp only [firstBelow, uniformCoeffRaw_zero, Trial.eval, Word.value_lit, Flag.test_lit]
  | succ t ih =>
    rw [firstBelow, trials_cons, ← ih]
    simp only [Trial.eval, Flag.test_or, Word.value_choose, Word.value_lt, Word.value_lit,
      rem_value, hv]
    by_cases h : (wordAt b i).toNat < lim.toNat <;> simp [h]

def trials (p : RnsUniformParam) (v : Wires C) (i : ℕ) : Trial C :=
  scan p.q (UInt64.ofNat (uniformLimit p.w p.q)) v (i*p.trials) p.trials

def aborted (f : ℕ → Trial C) : ℕ → Flag C
  | 0 => .lit false
  | k+1 => (aborted f k).or (f k).found.inv

theorem aborted_test (p : RnsUniformParam) (v : Wires C) (x : C.Input)
    (b : ByteArray) (hv : ∀ i, (v i).value x = wordAt b i) (k : ℕ) :
    (aborted (trials p v) k).test x = uniformAbortedPrefix p b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [aborted, Flag.test_or, Flag.test_inv, uniformAbortedPrefix_succ, ih, trials]
    exact congrArg (fun r : Bool × UInt64 => uniformAbortedPrefix p b k || !r.1)
      (scan_eval _ _ v x b hv _ _)

end SigabaNeo.Lattices.GPU.Rns
