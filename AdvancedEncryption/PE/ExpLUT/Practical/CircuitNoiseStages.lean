import PE.ExpLUT.Practical.CircuitNoiseGates

open AdvancedEncryption.ExpLUT.Practical

/-! Gaussian portions of Setup and Enc. All requested polynomial views are
decoded together from the same physical output. -/
namespace ExpLUTSaved.Noise
open Net CDT CoinLoader.Gates SigabaNeo Cslib Cslib.Probability
noncomputable section
set_option maxHeartbeats 1200000

abbrev Bank (n : ℕ) := ℕ → (q : ℕ) → Option (Fin n → ZMod q)
def Uses {n : ℕ} {X : Type} (k : ℕ) (F : Bank n → X) :=
  ∀ a b, (∀ i, i < k → ∀ q, a i q = b i q) → F a = F b

def physical (B : Config) (n : ℕ) (o : List Bool) : Bank n :=
  fun i q => unpack B n q (i*n) o.tail
def logical (B : Config) (n start : ℕ) (c : List Bool) : Bank n :=
  fun i q => noisePoly B n q c (start+i*n*db)

def Realizes (B : Config) (m start n k : ℕ) {X : Type} (F : Bank n → X) :=
  ∃ C, Implements B m start (k*n) C ∧
    ((program C).compile.run []).map (F ∘ physical B n) =
      (BitString.uniformList m).map (F ∘ logical B n start) ∧
    ∀ c pad : List Bool, c.length = m → pad.length = m+2+(program C).time →
      (fun r => (r.1,F (physical B n r.2))) <$> FiniteTM.replay (program C).compile [] (c++pad)
        = pure (true,F (logical B n start c))

theorem realize (B : Config) (m start n k : ℕ) {X : Type} (F : Bank n → X)
    (hv : Valid B m start (k*n)) (hu : Uses k F) : Realizes B m start n k F := by
  obtain ⟨C,ok⟩ := exists_impl B m start (k*n) hv
  have eq (c : List Bool) (hc : c.length = m) :
      F (physical B n (output B c start (k*n))) = F (logical B n start c) := by
    apply hu
    intro i hi q
    have h : i*n+n ≤ k*n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    exact (ok.2.2.2.2.2 c hc).2 (i*n) n q h
  refine ⟨C,ok,?_,?_⟩
  · rw [ok.2.2.2.1, PMF.map_comp]
    apply PMF.map_congr_on_support
    intro c hc
    exact eq c (BitString.length_of_mem_support_uniformList hc)
  · intro c pad hc hp
    rw [ok.2.2.2.2.1 c pad hc hp,map_pure]
    simp only [eq c hc]

def trap (n mBar tau q : ℕ) (a : Bank n) :=
  Secret.gather fun i : Fin mBar =>
    Secret.gather fun j : Fin tau => a (i.val*tau+j.val) q

theorem trap_uses (n mBar tau q : ℕ) : Uses (mBar*tau) (trap n mBar tau q) := by
  intro a b h
  unfold trap
  apply congrArg Secret.gather
  funext i
  apply congrArg Secret.gather
  funext j
  have e := Nat.mul_le_mul_right tau i.isLt
  rw [Nat.succ_mul] at e
  exact h _ (by omega) _

structure Shape where
  mB : ℕ
  m : ℕ
  helpers : ℕ
  ell : ℕ
  companions : ℕ

def groups (p : Shape) := p.mB+1+p.m+p.helpers+p.ell*p.m+p.companions

def errors (p : Shape) (n q Q : ℕ) (a : Bank n) := do
  let A ← Secret.gather fun i : Fin p.mB => a i.val Q
  let msg ← a p.mB q
  let init ← Secret.gather fun i : Fin p.m => a (p.mB+1+i.val) q
  let b := p.mB+1+p.m
  let h ← Secret.gather fun i : Fin p.helpers => a (b+i.val) q
  let top ← Secret.gather fun i : Fin (p.ell*p.m) => a (b+p.helpers+i.val) q
  let c ← Secret.gather fun i : Fin p.companions => a (b+p.helpers+p.ell*p.m+i.val) Q
  return (A,msg,init,h,top,c)

theorem errors_uses (p : Shape) (n q Q : ℕ) : Uses (groups p) (errors p n q Q) := by
  intro a b h
  unfold groups at h
  have block (k start mod : ℕ) (hk : start+k ≤ p.mB+1+p.m+p.helpers+p.ell*p.m+p.companions) :
      (fun i : Fin k => a (start+i.val) mod) = fun i : Fin k => b (start+i.val) mod :=
    funext fun i => h _ (by omega) _
  have first : (fun i : Fin p.mB => a i.val Q) = fun i : Fin p.mB => b i.val Q :=
    funext fun i => h _ (by omega) _
  unfold errors
  dsimp only
  rw [first,h p.mB (by omega) q,block p.m (p.mB+1) q (by omega),
    block p.helpers (p.mB+1+p.m) q (by omega),
    block (p.ell*p.m) (p.mB+1+p.m+p.helpers) q (by omega),
    block p.companions (p.mB+1+p.m+p.helpers+p.ell*p.m) Q (by omega)]

def encBits (p : Shape) (n : ℕ) (sigma : ℚ) :=
  n*8192 + if sigma = 0 then 0 else groups p*n*db

theorem setup (f : Factors) (sigma : ℚ) (n mBar tau q extra : ℕ) :
    Realizes ⟨sigma,f,none⟩ (mBar*tau*n*db + extra) 0 n (mBar*tau) (trap n mBar tau q) := by
  apply realize _ _ _ _ _ _ _ (trap_uses _ _ _ _)
  intro _
  omega

theorem enc (p : Shape) (f : Factors) (sigma : ℚ) (n q Q cutoff : ℕ) :
    Realizes ⟨sigma,f,some cutoff⟩ (encBits p n sigma) (n*8192) n (groups p)
      (errors p n q Q) := by
  apply realize _ _ _ _ _ _ _ (errors_uses _ _ _ _)
  intro h
  change sigma ≠ 0 at h
  rw [encBits,ite_eq_right h]

theorem family {B : ℕ → Config} {m start count : ℕ → ℕ}
    {C : ∀ i, Circuit (stage (B i) (m i) (start i) (count i))}
    (ok : ∀ i, Implements (B i) (m i) (start i) (count i) (C i))
    (hm : PolyCost m 1) (hc : PolyCost count 1)
    (hu : PolyCost (fun i => unitCost (B i)) 0)
    (hb : PolyCost (fun i => size (B i)) 0) :
    PolyCost (fun i => (program (C i)).compile.cost) 4 := by
  have w : PolyCost (fun i => work (B i) (count i)) 1 :=
    (hc.mul hu).add (hc.mul ((hb.mul (PolyCost.const 4)).add (PolyCost.const 1)))
  have cells : PolyCost (fun i => (C i).cells) 1 :=
    ((hm.add w).add (PolyCost.const 1)).mono (fun i => (ok i).1.le)
  have gates : PolyCost (fun i => (C i).gates.length) 1 :=
    ((w.mul (PolyCost.const 3)).add ((hc.mul hb).add (PolyCost.const 1))).mono
      (fun i => (ok i).2.1)
  exact polynomial C gates cells hm

theorem fixed_sigma (sigma : ℚ) (f : ℕ → Factors) (l : ℕ → Option ℕ)
    (m start count : ℕ → ℕ)
    (hv : ∀ i, Valid ⟨sigma,f i,l i⟩ (m i) (start i) (count i))
    (hm : PolyCost m 1) (hc : PolyCost count 1) :
    ∃ C : ∀ i, Circuit (stage ⟨sigma,f i,l i⟩ (m i) (start i) (count i)),
      (∀ i, Implements ⟨sigma,f i,l i⟩ (m i) (start i) (count i) (C i)) ∧
      PolyCost (fun i => (program (C i)).compile.cost) 4 := by
  choose C h using fun i => exists_impl _ _ _ _ (hv i)
  refine ⟨C,h,family h hm hc ?_ ?_⟩
  · exact PolyCost.const (unitCost ⟨sigma,f 0,l 0⟩)
  · exact PolyCost.const (size ⟨sigma,f 0,l 0⟩)
end
end ExpLUTSaved.Noise
