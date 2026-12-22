import PE.ExpLUT.Practical.CircuitWordNet

/-! Variable-width modular arithmetic over physical Boolean gates. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.RingNet
open Net Cslib BlockSampler
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
variable {S : Type} {G H : Ctx S} {q n m k u : ℕ}

variable {f : S → ℕ}

def modStep (k : ℕ) := (k+1)*5 + (k+2)*5 + (k+1)*4 + (k+1)*3
theorem reduce (d : ℕ) (hd : 0 < d) (hu : d ≤ 2^k)
    (kf : Word G f) (hf : Fits f n) :
    ∃ H, Plan G H (n*modStep k) ∧ Word H (fun t => f t % d) := by
  have hk : 0 < 2^k := by positivity
  have hk1 : 2^(k+1) = 2^k*2 := pow_succ _ _
  have hk2 : 2^(k+2) = 2^(k+1)*2 := pow_succ _ _
  induction n generalizing f with
  | zero =>
    rw [zero_mul]
    refine ⟨_,.nil,?_⟩
    convert wc 0 using 1
    funext t
    have h := hf t
    rw [pow_zero] at h
    rw [show f t = 0 by omega,Nat.zero_mod]
  | succ n ih =>
    have he : Fits (fun t => f t / 2^1) n := by
      intro t
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2^1)]
      simpa [pow_succ] using hf t
    obtain ⟨_,p,x⟩ := ih (kf.shr 1) he
    have bit : Word G (fun t => f t%2) := kf.low 1
    let r := fun t => 2^1 * (f t / 2^1 % d) + f t%2
    have hr (t : S) : r t < 2*d := by
      have := Nat.mod_lt (f t/2) hd
      unfold r
      rw [pow_one]
      omega
    have h : Fits r (k+1) := fun t => by have := hr t; omega
    obtain ⟨_,q,y⟩ := Net.add (x.shl 1) (bit.up p) h
    have hs : Fits (fun t => r t + (2^(k+1)-d)) (k+2) := fun t => by
      have := h t
      dsimp
      omega
    obtain ⟨_,u,z⟩ := Net.add y (wc _) hs
    obtain ⟨_,v,e⟩ := less (y.up u) (wc d) h (fun _ => by omega)
    obtain ⟨_,w,o⟩ := mux e (y.up (u.seq v)) ((z.low (k+1)).up v) h
      (fun t => Nat.mod_lt _ (by positivity))
    refine ⟨_,((((p.seq q).seq u).seq v).seq w).weaken (by rw [Nat.succ_mul n]; unfold modStep; omega),?_⟩
    convert o using 1
    funext t
    have eh : r t % d = f t % d := by
      unfold r
      rw [pow_one,Nat.add_mod,Nat.mul_mod_mod,← Nat.add_mod,Nat.div_add_mod]
    rw [← eh]
    by_cases hl : r t < d
    · rw [Nat.mod_eq_of_lt hl]
      symm; apply ite_eq_left; exact decide_eq_true hl
    · have h' : (r t+(2^(k+1)-d)) % 2^(k+1) = r t - d := by
        rw [show r t+(2^(k+1)-d) = (r t-d)+2^(k+1) by omega,Nat.add_mod_right,
          Nat.mod_eq_of_lt (by have := h t; omega)]
      rw [Nat.mod_eq_sub_mod (by omega : r t ≥ d),Nat.mod_eq_of_lt (by have := hr t; omega),←h']
      symm; apply ite_eq_right; exact fun h => hl (of_decide_eq_true h)

def divCost (n k : ℕ) := n*(n*modStep (k+1)+(k+1)*4+1)

theorem quotient (d : ℕ) (hd : 0 < d) (hu : d ≤ 2^k)
    (kf : Word G f) (hf : Fits f n) :
    ∃ H, Plan G H (divCost n k) ∧ Word H (fun t => f t / d) := by
  have hu' : d*2 ≤ 2^(k+1) := by rw [pow_succ]; omega
  suffices ∃ H, Plan G H (divCost n k) ∧ ∀ i, i < n →
      Known H (fun t => (f t / d).testBit i) by
    obtain ⟨_,p,w⟩ := this
    exact ⟨_,p,word_of_low (fun t => (Nat.div_le_self _ _).trans_lt (hf t)) w⟩
  apply perBit (q := fun t i => (f t / d).testBit i)
  intro i _ H e
  have w : Word H (fun t => f t / 2^i) := fun j => (kf.shr i j).inc e
  have hw : Fits (fun t => f t / 2^i) n := fun t =>
    (Nat.div_le_self _ _).trans_lt (hf t)
  obtain ⟨_,p,x⟩ := reduce (d*2) (by omega) hu' w hw
  obtain ⟨_,r,b⟩ := less x (wc d) (n := k+1)
    (fun _ => (Nat.mod_lt _ (by omega : 0 < d*2)).trans_le hu')
    (fun _ => by omega)
  obtain ⟨_,s,y⟩ := gate b (kc false) (fun a _ => !a)
  refine ⟨_, (p.seq r).seq s, ?_⟩
  convert y using 1
  funext t
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_div_eq_div_mul,Nat.mul_comm d,
    ← Nat.div_div_eq_div_mul,← Nat.mod_mul_right_div_self]
  have h := Nat.mod_lt (f t / 2^i) (by omega : 0 < d*2)
  have h2 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega :
    f t / 2^i % (d*2) < 2*d)
  have h0 := Nat.div_eq_zero_iff (a := f t / 2^i % (d*2)) (b := d)
  by_cases hlt : f t / 2^i % (d*2) < d
  · simp [hlt,h0.mpr (Or.inr hlt)]
  · simp only [decide_eq_false hlt,Bool.not_false,decide_eq_true_eq]
    exact Nat.le_antisymm (Nat.le_of_lt_succ h2) (Nat.div_pos (le_of_not_gt hlt) hd)

def Z (G : Ctx S) (x : S → ZMod q) := Word G (fun t => (x t).val)
def Vec {α : Type} (n : ℕ) (W : Ctx S → (S → α) → Prop)
    (G : Ctx S) (x : S → Fin n → α) := ∀ i, W G (fun t => x t i)
def Stable {α : Type} (W : Ctx S → (S → α) → Prop) :=
  ∀ ⦃G H⦄, G ⊆ H → ∀ ⦃x⦄, W G x → W H x

theorem sz : Stable (S := S) (@Z S q) := fun _ _ e _ h j => (h j).inc e
theorem sv {α : Type} {W : Ctx S → (S → α) → Prop} (n : ℕ) (h : Stable W) :
    Stable (Vec n W) := fun _ _ e _ w i => h e (w i)

variable {x y : S → ZMod q}
theorem Z.up (w : Z G x) (p : Plan G H u) : Z H x := sz p.sub w
theorem zc (a : ZMod q) : Z G (fun _ => a) := wc _
variable [NeZero q]
theorem zfit (x : S → ZMod q) (hq : q ≤ 2^k) : Fits (fun t => (x t).val) k :=
  fun _ => (ZMod.val_lt _).trans_le hq

theorem cast (hq : q ≤ 2^k) (w : Word G f) (h : Fits f n) :
    ∃ H, Plan G H (n*modStep k) ∧ Z H (fun t => (f t : ZMod q)) := by
  simpa only [Z,ZMod.val_natCast] using reduce q (NeZero.pos _) hq w h

def addCost (k : ℕ) := (k+1)*5 + (k+1)*modStep k
def mulCost (k : ℕ) := k*((k+k)*8)+(k+k)*modStep k

theorem plus (hq : q ≤ 2^k) (a : Z G x) (b : Z G y) :
    ∃ H, Plan G H (addCost k) ∧ Z H (fun t => x t+y t) := by
  have h := (zfit x hq).add (zfit y hq)
  obtain ⟨_,p,w⟩ := Net.add a b h
  obtain ⟨_,r,o⟩ := reduce q (NeZero.pos _) hq w h
  exact ⟨_,p.seq r,by simpa only [Z,ZMod.val_add] using o⟩

theorem times (hq : q ≤ 2^k) (a : Z G x) (b : Z G y) :
    ∃ H, Plan G H (mulCost k) ∧ Z H (fun t => x t*y t) := by
  have h := (zfit x hq).mul (zfit y hq)
  obtain ⟨_,p,w⟩ := Net.mul a b (zfit x hq) (zfit y hq)
  obtain ⟨_,r,o⟩ := reduce q (NeZero.pos _) hq w h
  exact ⟨_,p.seq r,by simpa only [Z,ZMod.val_mul] using o⟩

theorem minus (hq : q ≤ 2^k) (a : Z G x) (b : Z G y) :
    ∃ H, Plan G H (mulCost k+addCost k) ∧ Z H (fun t => x t-y t) := by
  obtain ⟨_,p,w⟩ := times hq (zc (-1)) b
  obtain ⟨_,r,o⟩ := plus hq (a.up p) w
  exact ⟨_,p.seq r,by simpa only [sub_eq_add_neg,neg_one_mul] using o⟩

theorem vector {α : Type} {W : Ctx S → (S → α) → Prop} (st : Stable W)
    {x : S → Fin n → α}
    (h : ∀ i, ∀ D, G ⊆ D → ∃ K, Plan D K u ∧ W K (fun t => x t i)) :
    ∃ H, Plan G H (n*u) ∧ Vec n W H x := by
  suffices ∀ l : Finset (Fin n), ∃ H, Plan G H (l.card*u) ∧
      ∀ i ∈ l, W H (fun t => x t i) by
    simpa only [Finset.card_univ,Fintype.card_fin,Finset.mem_univ,forall_true_left,Vec]
      using this Finset.univ
  intro l
  induction l using Finset.induction_on with
  | empty => exact ⟨_,Plan.nil.weaken (Nat.zero_le _),by simp⟩
  | @insert i l hi ih =>
    obtain ⟨_,p,w⟩ := ih
    obtain ⟨_,r,o⟩ := h i _ p.sub
    rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
    refine ⟨_,p.seq r,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|e
    · exact o
    · exact st r.sub (w _ e)

theorem sum (hq : q ≤ 2^k) {a : S → Fin n → ZMod q}
    (h : ∀ i, ∀ D, G ⊆ D → ∃ K, Plan D K u ∧ Z K (fun t => a t i)) :
    ∃ H, Plan G H (n*(u+addCost k)) ∧ Z H (fun t => ∑ i, a t i) := by
  suffices ∀ l : Finset (Fin n), ∃ H, Plan G H (l.card*(u+addCost k)) ∧
      Z H (fun t => ∑ i ∈ l, a t i) by
    simpa only [Finset.card_univ,Fintype.card_fin] using this Finset.univ
  intro l
  induction l using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨_,Plan.nil.weaken (Nat.zero_le _),zc 0⟩
  | @insert i l hi ih =>
    obtain ⟨_,p,w⟩ := ih
    obtain ⟨_,r,o⟩ := h i _ p.sub
    obtain ⟨_,s,z⟩ := plus hq o (w.up r)
    simp only [Finset.card_insert_of_notMem hi,Nat.succ_mul,Finset.sum_insert hi]
    exact ⟨_,p.seq (r.seq s),z⟩

def convCost (n k : ℕ) := n*(mulCost k + mulCost k + addCost k)
theorem conv (hq : q ≤ 2^k) {a b : S → Fin n → ZMod q}
    (wa : Vec n Z G a) (wb : Vec n Z G b) (i : Fin n) :
    ∃ H, Plan G H (convCost n k) ∧ Z H (fun t => negacyclicMul (a t) (b t) i) := by
  apply sum hq (a := fun t j => rotMatrix (a t) i j * b t j)
  intro j D e
  have w : ∃ H, Plan D H (mulCost k) ∧ Z H (fun t => rotMatrix (a t) i j) := by
    simp only [rotMatrix,Matrix.of_apply]
    by_cases h : j.val ≤ i.val
    · simp only [dite_eq_left h]
      exact ⟨_,Plan.nil.weaken (Nat.zero_le _),sz e (wa _)⟩
    · simp only [dite_eq_right h]
      simpa only [neg_one_mul] using times hq (zc (-1)) (sz e (wa ⟨n+i.val-j.val,by omega⟩))
  obtain ⟨_,p,w⟩ := w
  obtain ⟨_,r,z⟩ := times hq w (sz (e.trans p.sub) (wb j))
  exact ⟨_,p.seq r,z⟩

end
end ExpLUTSaved.RingNet
