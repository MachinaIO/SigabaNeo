import PE.ExpLUT.Practical.CircuitUniformNet

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace Net
variable {S : Type} {a b : Sig S} {u v n m : ℕ}

variable {G H K : Ctx S} {f g : S → ℕ}
def word_of_low (hf : Fits f n)
    (h : ∀ i, i < n → Known G (fun t => (f t).testBit i)) : Word G f := by
  intro i
  by_cases hi : i < n
  · exact h _ hi
  · exact ⟨.lit false, funext fun t => Nat.testBit_lt_two_pow (hf.pad (by omega : n ≤ i) t)⟩

def Word.shr (h : Word G f) (k : ℕ) : Word G (fun t => f t / 2^k) := by
  intro i
  simp only [Nat.testBit_div_two_pow]
  exact h _
def Word.low (h : Word G f) (k : ℕ) : Word G (fun t => f t % 2^k) := by
  intro i
  by_cases hi : i < k
  · simpa [Nat.testBit_mod_two_pow,hi] using h i
  · simp [Nat.testBit_mod_two_pow,hi]
    exact kc false
def Word.shl (h : Word G f) (k : ℕ) : Word G (fun t => 2^k * f t) := by
  intro i
  by_cases hi : i ≥ k
  · simpa [Nat.testBit_two_pow_mul,hi] using h (i-k)
  · simp only [Nat.testBit_two_pow_mul, decide_eq_false hi, Bool.false_and]
    exact kc false

def perBit {q : S → ℕ → Bool} (n d : ℕ)
    (compute : ∀ i, i < n → ∀ H, G ≼ₛ H → Σ K, Plan H K d ×' Known K (fun t => q t i)) :
    Σ H, Plan G H (n*d) ×' ∀ i, i < n → Known H (fun t => q t i) := by
  induction n with
  | zero => exact ⟨_, Plan.nil.weaken (by omega), by intro i hi; omega⟩
  | succ n ih =>
    obtain ⟨H,p,h⟩ := ih (fun i hi => compute i (by omega))
    obtain ⟨K,r,w⟩ := compute n (by omega) H p.sub
    rw [Nat.succ_mul]
    refine ⟨_,p.seq r,fun i hi => ?_⟩
    by_cases e : i = n
    · exact e.symm ▸ w
    · exact (h i (by omega)).up r

def mux (ka : Known G a) (kf : Word G f) (kg : Word G g)
    (hf : Fits f n) (hg : Fits g n) :
    Σ H, Plan G H (n*3) ×' Word H (fun t => if a t then f t else g t) := by
  have fits : Fits (fun t => if a t then f t else g t) n := by
    intro t
    dsimp
    split
    · exact hf t
    · exact hg t
  suffices Σ H, Plan G H (n*3) ×' ∀ i, i < n →
      Known H (fun t => (if a t then f t else g t).testBit i) by
    obtain ⟨H,p,h⟩ := this
    exact ⟨_,p,word_of_low fits h⟩
  refine perBit (q := fun t i => (if a t then f t else g t).testBit i) n 3 ?_
  intro i hi H e
  obtain ⟨J,p,w⟩ := gate (ka.inc e) ((kf i).inc e) (· && ·)
  obtain ⟨K,r,z⟩ := gate ((ka.inc e).up p) (((kg i).inc e).up p) (fun b d => !b && d)
  obtain ⟨L,s,l⟩ := gate (w.up r) z (· || ·)
  refine ⟨_,(p.seq r).seq s,?_⟩
  convert l using 1
  funext t
  cases a t <;> simp

private theorem carry (x y : ℕ) (c : Bool) :
    (x+y+c.toNat)/2 = x/2 + y/2 +
      ((x.testBit 0 && y.testBit 0) || ((x.testBit 0 ^^ y.testBit 0) && c)).toNat := by
  simp only [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with hx|hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy|hy <;> cases c <;> simp [hx,hy] <;> omega

private theorem sumBit (x y : ℕ) (c : Bool) :
    (x+y+c.toNat).testBit 0 = ((x.testBit 0 ^^ y.testBit 0) ^^ c) := by
  simp only [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with hx|hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy|hy <;> cases c <;>
    simp [hx,hy] <;> omega

def ripple (n : ℕ) (kf : Word G f) (kg : Word G g) (ka : Known G a) :
    Σ H, Plan G H (n*5) ×' ∀ i, i < n →
      Known H (fun t => (f t+g t+(a t).toNat).testBit i) := by
  induction n generalizing G f g a with
  | zero => exact ⟨_, Plan.nil.weaken (by omega), by intro i hi; omega⟩
  | succ n ih =>
    obtain ⟨_,p,x⟩ := gate (kf 0) (kg 0) (· ^^ ·)
    obtain ⟨_,r,y⟩ := gate x (ka.up p) (· ^^ ·)
    obtain ⟨_,s,z⟩ := gate ((kf 0).up (p.seq r)) ((kg 0).up (p.seq r)) (· && ·)
    obtain ⟨_,u,v⟩ := gate (x.up (r.seq s)) (ka.up ((p.seq r).seq s)) (· && ·)
    obtain ⟨_,w,d⟩ := gate (z.up u) v (· || ·)
    have pre := (((p.seq r).seq s).seq u).seq w
    obtain ⟨H,post,h⟩ := ih ((kf.shr 1).up pre) ((kg.shr 1).up pre) d
    refine ⟨H,(pre.seq post).weaken (by omega),?_⟩
    intro i hi
    cases i with
    | zero =>
      simp only [sumBit]
      exact y.up (((s.seq u).seq w).seq post)
    | succ i =>
      simp only [Nat.testBit_succ, carry]
      exact h i (by omega)

def add (kf : Word G f) (kg : Word G g) (h : Fits (fun t => f t+g t) n) :
    Σ H, Plan G H (n*5) ×' Word H (fun t => f t+g t) := by
  obtain ⟨H,p,w⟩ := ripple n kf kg (kc false)
  exact ⟨_,p,word_of_low h (by simpa using w)⟩

def mul (kf : Word G f) (kg : Word G g) (hf : Fits f n)
    (hg : Fits g m) : Σ H, Plan G H (n*((n+m)*8)) ×' Word H (fun t => f t*g t) := by
  induction n generalizing f with
  | zero =>
    have e : (fun t => f t*g t) = fun _ => 0 := by
      funext t
      have h := hf t
      simp only [pow_zero] at h
      rw [show f t = 0 by omega, zero_mul]
    rw [e, zero_mul]
    exact ⟨_,.nil,wc 0⟩
  | succ n ih =>
    have hd : Fits (fun t => f t/2) n := by
      intro t
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      simpa [pow_succ] using hf t
    obtain ⟨_,p,w⟩ := ih (kf.shr 1) hd
    obtain ⟨_,r,z⟩ := mux ((kf 0).up p) (kg.up p) (wc 0) hg (fun _ => by positivity)
    have e (t : S) : 2^1 * (f t / 2^1 * g t) + (if (f t).testBit 0 then g t else 0) =
        f t*g t := by
      have eq : (if (f t).testBit 0 then g t else 0) = (f t % 2)*g t := by
        rcases Nat.mod_two_eq_zero_or_one (f t) with h|h <;> simp [Nat.testBit_zero,h]
      rw [eq, ← Nat.mul_assoc, ← Nat.add_mul, pow_one, Nat.div_add_mod]
    obtain ⟨_,s,k⟩ := add ((w.shl 1).up r) z (n := n+1+m) (by
      intro t
      dsimp only
      rw [e]
      exact hf.mul hg t)
    refine ⟨_,((p.seq r).seq s).weaken (by nlinarith),?_⟩
    simpa only [e] using k

private theorem borrow (x y : ℕ) (c : Bool) :
    decide (x < y+c.toNat) = decide (x/2 < y/2 +
      ((!x.testBit 0 && y.testBit 0) || ((x.testBit 0 == y.testBit 0) && c)).toNat) := by
  simp only [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with hx|hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy|hy <;> cases c <;>
    simp [hx,hy] <;> omega

def lessCarry (kf : Word G f) (kg : Word G g) (ka : Known G a) (hf : Fits f n)
    (hg : Fits g n) :
    Σ H, Plan G H (n*4) ×' Known H (fun t => decide (f t < g t+(a t).toNat)) := by
  induction n generalizing G a f g with
  | zero =>
    refine ⟨_, Plan.nil.weaken (by omega), ?_⟩
    convert ka using 1
    funext t
    have h := hf t
    have j := hg t
    simp only [pow_zero] at h j
    cases a t <;> simp <;> omega
  | succ n ih =>
    have shrink {x : S → ℕ} (e : Fits x (n+1)) : Fits (fun t => x t / 2^1) n := by
      intro t
      dsimp
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using e t
    obtain ⟨_,p,x⟩ := gate (kf 0) (kg 0) (fun a b => !a && b)
    obtain ⟨_,r,y⟩ := gate ((kf 0).up p) ((kg 0).up p) (· == ·)
    obtain ⟨_,s,z⟩ := gate y (ka.up (p.seq r)) (· && ·)
    obtain ⟨_,u,v⟩ := gate (x.up (r.seq s)) z (· || ·)
    have pre := ((p.seq r).seq s).seq u
    obtain ⟨H,post,h⟩ := ih ((kf.shr 1).up pre) ((kg.shr 1).up pre) v (shrink hf) (shrink hg)
    refine ⟨H,(pre.seq post).weaken (by omega),?_⟩
    convert h using 1
    funext t
    exact borrow _ _ _

def less (kf : Word G f) (kg : Word G g) (hf : Fits f n)
    (hg : Fits g n) : Σ H, Plan G H (n*4) ×' Known H (fun t => decide (f t < g t)) := by
  simpa using lessCarry kf kg (kc false) hf hg

end Net
end ExpLUTSaved.Uniform
