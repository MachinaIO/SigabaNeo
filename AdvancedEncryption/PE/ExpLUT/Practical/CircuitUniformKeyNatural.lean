import PE.ExpLUT.Practical.CircuitUniformStages

/-! Unsigned saturated subtraction and comparison search. For both
division and square root each output bit costs one product and a comparison. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}

variable {a b : S → ℕ}

def subN (k : ℕ) := k + (k+1)*5 + (k+2)*5 + k*4 + k*3
def minusNat (x : Word G a) (y : Word G b) (h : Fits a k) (g : Fits b k) :
    Σ H, Plan G H (subN k) ×' Word H (fun t => a t - b t) := by
  let c t := 2^k - (b t+1)
  have l : Fits c k := fun t => by unfold c; have := g t; omega
  obtain ⟨D,p,w⟩ := perBit (G := G) (q := fun t => (c t).testBit) k 1 (by
    intro i hi _ e
    simp only [c,Nat.testBit_two_pow_sub_succ (g _),hi,decide_true,Bool.true_and]
    exact gate ((y i).inc e) (kc false) (fun j _ => !j))
  have hl := h.add l
  obtain ⟨_,r,v⟩ := Net.add (x.up p) (word_of_low l w) hl
  have hj : Fits (fun _ : S => 1) (k+1) := fun _ => by dsimp; rw [pow_succ]; have := Nat.two_pow_pos k; omega
  obtain ⟨_,s,z⟩ := Net.add v (wc 1) (hl.add hj)
  obtain ⟨_,e,t⟩ := less (x.up ((p.seq r).seq s)) (y.up ((p.seq r).seq s)) h g
  obtain ⟨_,f,o⟩ := mux t (wc 0) ((z.low k).up e) (n := k)
    (fun _ => Nat.two_pow_pos _) (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [Nat.mul_one] at p
  refine ⟨_,((((p.seq r).seq s).seq e).seq f),?_⟩
  convert o using 1
  funext i
  by_cases ha : a i < b i
  · simp [ha,Nat.sub_eq_zero_of_le ha.le]
  have eq : a i + c i + 1 = a i - b i + 2^k := by unfold c; have := g i; omega
  have lt : a i - b i < 2^k := (Nat.sub_le _ _).trans_lt (h i)
  simp [ha,eq,Nat.mod_eq_of_lt lt]

def bitN (k u : ℕ) := (k+1)*5+u+(k+1)*3
def searchNat (h : Fits a k)
    (cmp : ∀ D, G ≼ₛ D → ∀ z, Word D z → Fits z (k+1) →
      Σ H, Plan D H u ×' Known H (fun t => decide (a t < z t))) :
    Σ H, Plan G H (k*bitN k u) ×' Word H a := by
  have go (j : ℕ) (hj : j ≤ k) : Σ D, Plan G D (j*bitN k u) ×'
      Σ z, Word D z ×' ∀ t, z t ≤ a t ∧ a t < z t + 2^(k-j) := by
    induction j with
    | zero =>
      rw [zero_mul]
      exact ⟨_,.nil,_,wc 0,fun t => ⟨Nat.zero_le _,by simpa using h t⟩⟩
    | succ j ih =>
      obtain ⟨D,p,z,w,l⟩ := ih (by omega)
      let i := k-(j+1)
      have hi : i ≤ k := Nat.sub_le _ _
      have f : Fits (fun t => z t + 2^i) (k+1) := by
        intro t
        dsimp only
        rw [pow_succ]
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hi
        have := (l t).1.trans_lt (h t)
        omega
      obtain ⟨_,r,y⟩ := Net.add w (wc _) f
      obtain ⟨_,s,c⟩ := cmp _ (p.seq r).sub _ y f
      obtain ⟨_,d,v⟩ := mux c (w.up (r.seq s)) (y.up s)
        (fun t => (Nat.le_add_right _ _).trans_lt (f t)) f
      rw [Nat.succ_mul]
      refine ⟨_,p.seq ((r.seq s).seq d),_,v,fun t => ?_⟩
      obtain ⟨hl,hu⟩ := l t
      rw [show k-j=i+1 by unfold i; omega,pow_succ] at hu
      change (if decide (a t < z t + 2^i) then z t else z t + 2^i) ≤ a t ∧
        a t < (if decide (a t < z t + 2^i) then z t else z t + 2^i) + 2^i
      simp only [decide_eq_true_eq]
      split <;> omega
  obtain ⟨_,p,z,w,l⟩ := go k le_rfl
  have e : z = a := funext fun t => by
    have := l t; rw [Nat.sub_self,pow_zero] at this; omega
  exact ⟨_,p,e ▸ w⟩

def cmpN (k : ℕ) := (k+1)*((k+1+(k+1))*8)+(k+1+(k+1))*4

private def prodLess {z w : S → ℕ} (x : Word G a) (y : Word G z) (l : Word G w)
    (h : Fits a k) (f : Fits z (k+1)) (g : Fits w (k+1)) :
    Σ H, Plan G H (cmpN k) ×' Known H (fun t => decide (a t < z t*w t)) := by
  obtain ⟨_,p,v⟩ := Net.mul y l f g
  obtain ⟨_,q,d⟩ := less (x.up p) v (h.pad (by omega)) (f.mul g)
  exact ⟨_,p.seq q,d⟩

def divN (k : ℕ) := k * bitN k (cmpN k + k*4 + (k+1)*4 + 2)
def divNat (x : Word G a) (y : Word G b) (h : Fits a k) (g : Fits b k) :
    Σ H, Plan G H (divN k) ×' Word H (fun t => a t / b t) := by
  apply searchNat (fun t => (Nat.div_le_self _ _).trans_lt (h t))
  intro D e z w f
  obtain ⟨_,p,v⟩ := prodLess (fun i => (x i).inc e)
    w (fun i => (y i).inc e) h f (g.pad (by omega))
  obtain ⟨_,r,j⟩ := less (wc 0) (fun i => ((y i).inc e).up p) (fun _ => Nat.two_pow_pos _) g
  obtain ⟨_,s,d⟩ := less (wc 0) (w.up (p.seq r)) (fun _ => Nat.two_pow_pos _) f
  obtain ⟨_,a1,c⟩ := gate (v.up (r.seq s)) (j.up s) (fun b g => b || !g)
  obtain ⟨_,a2,b1⟩ := gate c (d.up a1) (· && ·)
  refine ⟨_,((((p.seq r).seq s).seq a1).seq a2).weaken ?_,?_⟩
  · exact le_rfl
  convert b1 using 1
  funext t
  by_cases hb : 0 < b t
  · have h' : a t / b t < z t ↔ a t < z t * b t := Nat.div_lt_iff_lt_mul hb
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true hb,
      Bool.not_true,Bool.false_eq_true,or_false]
    exact ⟨fun e => ⟨h'.mp e,Nat.zero_lt_of_lt e⟩,fun e => h'.mpr e.1⟩
  · simp [show b t = 0 by omega]

def sqrtNat (x : Word G a) (h : Fits a k) :
    Σ H, Plan G H (k * bitN k (cmpN k)) ×' Word H (fun t => Nat.sqrt (a t)) := by
  apply searchNat (fun t => (Nat.sqrt_le_self _).trans_lt (h t))
  intro D e z w f
  obtain ⟨_,p,c⟩ := prodLess (fun i => (x i).inc e) w w h f f
  refine ⟨_,p,?_⟩
  convert c using 1
  funext t
  exact decide_eq_decide.mpr (by rw [←not_le,←not_le (a := z t*z t),Nat.le_sqrt])
end
end ExpLUTSaved.Uniform.KeyNet
