import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Butterflies

/-!
# In-place layers of the two 1024-point transforms

The CUDA loops group two layers into one register pass. Each row here
is the complete tile after a layer, including the subarrays that the
recursive transform treats separately.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Transform.Table
open Cslib
open Ownership

noncomputable section

variable {p : ℕ} [Fact p.Prime] (t : Table p)

/-- The output at one index after a single radix-two layer. -/
def layer (f : Bool) (s : ℕ) (x : ℕ → ZMod p) (i : ℕ) : ZMod p :=
  let h := 2^s
  let e := exponent h (i % h)
  if i / h % 2 = 0 then (t.butterfly f e (x i) (x (i+h))).1
  else (t.butterfly f e (x (i-h)) (x i)).2

theorem paired {s i : ℕ} (hl : i / 2^s % 2 = 0) (f : Bool) (x : ℕ → ZMod p) :
    (t.layer f s x i, t.layer f s x (i + 2^s)) =
      t.butterfly f (exponent (2^s) (i%2^s)) (x i) (x (i + 2^s)) := by
  have h : (i / 2^s + 1) % 2 ≠ 0 := by omega
  simp only [layer,hl,Nat.add_div_right _ (by positivity : 0 < 2^s),h,
    Nat.add_mod_right,Nat.add_sub_cancel,↓reduceIte]

/-- A pair of registers in the in-place layer uses the word at the
decoded shared twiddle index. -/
theorem registers {s l g k : ℕ} (hs : Pass s) (hl : l = 0 ∨ l = 1)
    (hg : g < 256) (hk : k < 4) (h : Lower l k) (f : Bool) (x : ℕ → ZMod p) :
    let i := position s g k
    let j := position s g (k + laneHalf l)
    (t.layer f (s+l) x i, t.layer f (s+l) x j) =
      t.butterfly f (staged (twiddle s l i)) (x i) (x j) := by
  obtain ⟨_,even,pair,_⟩ := Ownership.butterfly hs hl hg hk h
  have eq : half s l = 2^(s+l) := by rw [half_eq,pow_add]
  dsimp only
  rw [t.lane hs hl hg hk h,eq,pair,eq]
  rw [eq] at even
  exact t.paired even f x

theorem aligned {s b i : ℕ} (hb : 2^(s+1) ∣ b) (hi : i < 2^s)
    (f : Bool) (x : ℕ → ZMod p) :
    (t.layer f s x (b+i),t.layer f s x (b+(2^s+i))) =
      t.butterfly f (exponent (2^s) i) (x (b+i)) (x (b+(2^s+i))) := by
  obtain ⟨k,rfl⟩ := hb
  rw [pow_succ, Nat.mul_assoc, Nat.add_comm (2^s) i,← Nat.add_assoc]
  rw [t.paired (by rw [Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hi]; omega),
    Nat.mul_add_mod,Nat.mod_eq_of_lt hi]

/-- Both operations in one pass, ordered as in the CUDA register array. -/
def pass (f : Bool) (s : ℕ) (x : ℕ → ZMod p) :=
  if f then t.layer true s (t.layer true (s+1) x)
  else t.layer false (s+1) (t.layer false s x)

def descending : ℕ → (ℕ → ZMod p) → (ℕ → ZMod p)
  | 0, x => x
  | k+1, x => descending k (t.layer true k x)

def ascending : ℕ → (ℕ → ZMod p) → (ℕ → ZMod p)
  | 0, x => x
  | k+1, x => t.layer false k (ascending k x)

theorem descending_pass (k : ℕ) (x : ℕ → ZMod p) :
    t.descending (k+2) x = t.descending k (t.pass true k x) := by
  rw [descending,descending]
  rfl

theorem ascending_pass (k : ℕ) (x : ℕ → ZMod p) :
    t.ascending (k+2) x = t.pass false k (t.ascending k x) := by
  rw [ascending,ascending]
  rfl

private theorem childBases {k b : ℕ} (hb : 2^(k+1) ∣ b) :
    2^k ∣ b ∧ 2^k ∣ b + 2^k := by
  have h : 2^k ∣ b := dvd_trans (pow_dvd_pow 2 (by omega : k ≤ k+1)) hb
  exact ⟨h,dvd_add h dvd_rfl⟩

theorem descending_at {k b i : ℕ} (hb : 2^k ∣ b) (hi : i < 2^k)
    (x y : ℕ → ZMod p) (hxy : ∀ j < 2^k, x (b+j) = y j) :
    t.descending k x (b+i) = t.down k y i := by
  induction k generalizing b i x y with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    exact hxy 0 (by decide)
  | succ k ih =>
    obtain ⟨left,right⟩ := childBases hb
    rw [pow_succ] at hi hxy
    rw [descending,down]
    dsimp only
    split
    · rename_i low
      apply ih left low
      intro j hj
      have h := congrArg Prod.fst (t.aligned hb hj true x)
      simpa only [hxy j (by omega), hxy (2^k+j) (by omega)] using h
    · rw [show b+i = (b+2^k)+(i-2^k) by omega]
      apply ih right (by omega)
      intro j hj
      rw [Nat.add_assoc]
      have h := congrArg Prod.snd (t.aligned hb hj true x)
      simpa only [hxy j (by omega), hxy (2^k+j) (by omega)] using h

theorem ascending_at {k b i : ℕ} (hb : 2^k ∣ b) (hi : i < 2^k)
    (x : ℕ → ZMod p) :
    t.ascending k x (b+i) = t.up k (fun j ↦ x (b+j)) i := by
  induction k generalizing b i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    rfl
  | succ k ih =>
    obtain ⟨left,right⟩ := childBases hb
    rw [pow_succ] at hi
    have words (j : ℕ) (hj : j < 2^k) := t.aligned hb hj false (t.ascending k x)
    have out (j : ℕ) (hj : j < 2^k) := by
      have h := words j hj
      rw [ih left hj,← Nat.add_assoc,ih right hj] at h
      simp only [Nat.add_assoc] at h
      exact h
    rw [ascending,up]
    split
    · rename_i low
      exact congrArg Prod.fst (out i low)
    · rw [show b+i = b+(2^k+(i-2^k)) by omega]
      exact congrArg Prod.snd (out _ (by omega))

theorem descending_transform (x : Negacyclic (ZMod p) 1024) (i : Fin 1024) :
    t.descending 10 (fun j ↦ times (x.coeffs (Fin.ofNat 1024 j)) (t.entry true j)) i =
      t.transform x i := by
  simpa only [Nat.zero_add,transform] using t.descending_at (k := 10) (b := 0) (dvd_zero _)
    i.isLt (fun j ↦ times (x.coeffs (Fin.ofNat 1024 j)) (t.entry true j))
    (fun j ↦ times (x.coeffs (Fin.ofNat 1024 j)) (t.entry true j))
    (fun j _ => by rw [Nat.zero_add])

theorem ascending_restore (x : Fin 1024 → ZMod p) (i : Fin 1024) :
    times (times (t.ascending 10 (fun j ↦ x (Fin.ofNat 1024 j)) i) t.scale)
      (t.entry false i) = (t.restore x).coeffs i := by
  have h := t.ascending_at (k := 10) (b := 0) (dvd_zero _) i.isLt (fun j ↦ x (Fin.ofNat 1024 j))
  simp only [Nat.zero_add] at h
  rw [restore,Negacyclic.coeffs_ofCoeffs,h]

end
end SigabaNeo.Lattices.GPU.Trapdoor.Transform.Table
