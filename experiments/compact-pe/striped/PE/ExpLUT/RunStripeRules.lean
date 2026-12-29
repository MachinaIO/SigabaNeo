import PE.ExpLUT.RunBlockStripes

/-!
# Local execution rules for the interleaved convolution

The bank indices are local to a scratch area. Each access comes with its
range proof. The multiplication gate carries a 16-unit bound on its left
argument, while extraction is on the canonical representative.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

abbrev Bank (D : Dims) := String → Mem D
abbrev span (p : Plan) := p.P * p.T

def cap (D : Dims) (p : Plan) (b : String) : ℕ :=
  if b = "PX" ∨ b = "PY" ∨ b = "PZ" then 8 * D.N
  else if b = "table" then span p * p.T
  else if b ∈ localNames then 3 * span p else 0

def FitsRef (D : Dims) (κ : ℕ) (p : Plan) (e : Env) (r : Ref) (n : ℕ := 1) :=
  r.idx.eval κ e + n ≤ cap D p r.buf ∧ 0 < n

variable {D : Dims} {κ : ℕ} {p : Plan}

def put (s : Bank D) (b : String) (i : ℕ) (v : ZMod D.q) : Bank D :=
  Function.update s b (Function.update (s b) i v)

def writeRange (s : Bank D) (b : String) (i n : ℕ) (v : Mem D) : Bank D :=
  Function.update s b (fun j => if i ≤ j ∧ j < i+n then v (j-i) else s b j)

def get (s : Bank D) (κ : ℕ) (e : Env) (x : Ref) := s x.buf (x.idx.eval κ e)

def set (s : Bank D) (κ : ℕ) (e : Env) (z : Ref) (v : ZMod D.q) : Bank D :=
  put s z.buf (z.idx.eval κ e) v

inductive Runs (D : Dims) (κ : ℕ) (p : Plan) : Env → Node → Bank D → Bank D → Prop
  | nil {e s} : Runs D κ p e (.seq []) s s
  | cons {e a ns s t u} (ha : Runs D κ p e a s t) (hb : Runs D κ p e (.seq ns) t u) :
      Runs D κ p e (.seq (a :: ns)) s u
  | loop {e i sz body n} {v : ℕ → Bank D} (hn : Size.eval κ e sz = n)
      (step : ∀ j < n, Runs D κ p (bindVar e i j) body (v j) (v (j+1))) :
      Runs D κ p e (.loop i sz body) (v 0) (v n)
  | copy {e s z x sz n} (hn : Size.eval κ e sz = n)
      (hz : FitsRef D κ p e z n) (hx : FitsRef D κ p e x n) :
      Runs D κ p e (.copy z x sz) s (writeRange s z.buf (z.idx.eval κ e) n
        (fun j => s x.buf (x.idx.eval κ e + j)))
  | sel {e s z c x y} (hz : FitsRef D κ p e z) (hc : FitsRef D κ p e c)
      (hx : FitsRef D κ p e x) (hy : FitsRef D κ p e y) :
      Runs D κ p e (.select z c x y) s (set s κ e z
        (if get s κ e c = 0 then get s κ e y else get s κ e x))
  | add {e : Env} {s z x y} (hk : e "K" = D.K) (hz : FitsRef D κ p e z)
      (hx : FitsRef D κ p e x) (hy : FitsRef D κ p e y) :
      Runs D κ p e (Grid.add z x y) s (set s κ e z (get s κ e x + get s κ e y))
  | sub {e : Env} {s z x y} (hk : e "K" = D.K) (hz : FitsRef D κ p e z)
      (hx : FitsRef D κ p e x) (hy : FitsRef D κ p e y) :
      Runs D κ p e (Grid.sub z x y) s (set s κ e z (get s κ e x - get s κ e y))
  | half {e : Env} {s z x} (hk : e "K" = D.K) (hz : FitsRef D κ p e z)
      (hx : FitsRef D κ p e x) :
      Runs D κ p e (Grid.half z x) s (set s κ e z ((2 : ZMod D.q)^(D.K-1) * get s κ e x))
  | times {e : Env} {s z x y} (hk : e "K" = D.K) (hz : FitsRef D κ p e z)
      (hx : FitsRef D κ p e x) (hy : FitsRef D κ p e y)
      (hsmall : zabs (get s κ e x) ≤ 16) :
      Runs D κ p e (Grid.times z x y) s (set s κ e z (get s κ e x * get s κ e y))
  | bit {e : Env} {s z x i} (hk : e "K" = D.K) (hz : FitsRef D κ p e z)
      (hx : FitsRef D κ p e x) :
      Runs D κ p e (.call ⟨WideDigit,WideDigit.tm⟩ ["K",1,i] [x] [z]) s
        (set s κ e z (slice 1 (i.eval κ e) (get s κ e x).val))

variable {e : Env} {i : String} {sz : Size} {body : Node} {n : ℕ} {s t : Bank D}

theorem Runs.loop_inv {I : ℕ → Bank D → Prop}
    (hn : sz.eval κ e = n) (init : I 0 s)
    (step : ∀ j < n, ∀ v, I j v → ∃ w, Runs D κ p (bindVar e i j) body v w ∧ I (j+1) w) :
    ∃ g, Runs D κ p e (.loop i sz body) s g ∧ I n g := by
  suffices aux : ∀ k ≤ n, ∃ v : ℕ → Bank D, v 0 = s ∧ I k (v k) ∧
      ∀ j < k, Runs D κ p (bindVar e i j) body (v j) (v (j + 1)) by
    obtain ⟨v, h0, hi, hv⟩ := aux n le_rfl
    exact ⟨v n, h0 ▸ Runs.loop hn hv, hi⟩
  intro k hk
  induction k with
  | zero => exact ⟨fun _ => s, rfl, init, by simp⟩
  | succ k ih =>
    obtain ⟨v, h0, hi, hv⟩ := ih (by omega)
    obtain ⟨w, hw, hw'⟩ := step k hk _ hi
    refine ⟨Function.update v (k+1) w, by simp [h0], by simpa using hw', ?_⟩
    intro j hj
    rw [Function.update_of_ne (by omega : j ≠ k + 1)]
    by_cases heq : j = k
    · subst j; simpa using hw
    · rw [Function.update_of_ne (by omega : j+1 ≠ k+1)]
      exact hv j (by omega)

theorem Runs.copy_one {z x : Ref} (hz : FitsRef D κ p e z) (hx : FitsRef D κ p e x) :
    Runs D κ p e (.copy z x 1) s (set s κ e z (get s κ e x)) := by
  have hc := Runs.copy (s := s) (sz := 1) rfl hz hx
  refine (show writeRange s z.buf (z.idx.eval κ e) 1 (fun j => s x.buf (x.idx.eval κ e+j)) =
      set s κ e z (get s κ e x) from ?_) ▸ hc
  unfold writeRange set put get
  congr 1
  funext j
  by_cases he : j = z.idx.eval κ e
  · subst j; simp
  · rw [Function.update_of_ne he, ite_eq_right (by omega)]

def Preserves (s t : Bank D) (changes : List String) : Prop :=
  ∀ b, b ∉ changes → t b = s b

structure Params (D : Dims) (p : Plan) (e : Env) : Prop where
  k : e "K" = D.K
  f : e "F" = span p
  t : e "T" = p.T
  lg : 2^(e "lgF") = span p
  lt : e "lgT" = p.l + 1
  n : e "n" = p.B * p.m
  width : span p < D.q

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
