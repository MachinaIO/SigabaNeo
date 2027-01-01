import Mathlib.Data.List.GetD
import SigabaNeoStd.Machines.Prog.Arith
import SigabaNeoStd.Probability.Product
import CslibFrontier.Probability.BitString
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Fixed blocks of fair coins

A field is read most significant bit first. The list interface pads missing
bits with false. On a complete field it agrees with the tape machine.
-/

namespace SigabaNeo.CoinBlocks

open Cslib Cslib.Probability SigabaNeo.Probability SigabaNeo.Tape
noncomputable section

/-! ### Coins -/

/-- `n` fair coins. -/
noncomputable abbrev coins (n : ℕ) : PMF (List Bool) := BitString.uniformList n

/-- Coin `i` (`false` past the end). -/
def bit (l : List Bool) (i : ℕ) : Bool := l.getD i false

/-- The `j`-th block of `k` coins: the coins `[k j, k j + k)`. -/
def block (k : ℕ) (l : List Bool) (j : ℕ) : List Bool :=
  List.ofFn fun i : Fin k => bit l (k * j + i)

/-- **Big-endian value** of the first `k` coins: coin `i` has weight `2^{k−1−i}`. -/
def beVal (k : ℕ) (l : List Bool) : ℕ := ∑ i : Fin k, if bit l i then 2 ^ (k - 1 - i) else 0

/-- **The big-endian value of a block of `k` coins** is its `bitsVal`. -/
theorem beVal_eq_bitsVal (c : List Bool) : beVal c.length c = bitsVal c := by
  induction c with
  | nil => simp [beVal, bitsVal]
  | cons b c ih =>
    rw [beVal, List.length_cons, Fin.sum_univ_succ, bitsVal, ← ih, beVal]
    congr 1
    · cases b <;> simp [bit]
    · apply Finset.sum_congr rfl
      intro i _
      have : c.length + 1 - 1 - (i.succ : ℕ) = c.length - 1 - i := by simp; omega
      simp only [bit, Fin.val_succ, List.getD_cons_succ]
      congr 2

theorem block_block (k n : ℕ) (cs : List Bool) (r j : ℕ) (hj : j < n) :
    block k (block (n * k) cs r) j = block k cs (r * n + j) := by
  unfold block
  congr 1
  funext i
  simp only [bit, List.getD_eq_getElem?_getD]
  have hlt : k * j + i < n * k := by
    have := i.isLt
    calc k * j + i < k * j + k := by omega
      _ = k * (j + 1) := by ring
      _ ≤ k * n := Nat.mul_le_mul_left _ hj
      _ = n * k := Nat.mul_comm _ _
  rw [List.getElem?_ofFn, dif_pos hlt]
  simp only [Option.getD_some, List.getD_eq_getElem?_getD]
  congr 2
  ring

/-- A block of coins inside the first `|l|` coins is a slice of `l`. -/
theorem block_append (k j : ℕ) (l l' : List Bool) (h : k * j + k ≤ l.length) :
    block k (l ++ l') j = (l.drop (j * k)).take k := by
  apply List.ext_getElem
  · simp [block]; rw [Nat.mul_comm] at h; omega
  · intro i h1 h2
    simp only [block, List.getElem_ofFn, bit, List.getElem_take,
      List.getElem_drop]
    simp [block] at h1
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega)]
    congr 1
    rw [Nat.mul_comm]

/-- `k` bits, most significant first, as a number below `2^k`. -/
def wordEquiv (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  Equiv.ofBijective
    (fun b ↦ ⟨bitsVal (List.ofFn b), by simpa using bitsVal_lt (List.ofFn b)⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun a b h ↦ List.ofFn_injective
        (eq_of_bitsVal_eq (by simp) (by simpa using congrArg Fin.val h)), by simp⟩)

/-- The big-endian value of `k` uniform bits is uniform below `2^k`. -/
theorem uniformList_map_bitsVal (k : ℕ) :
    (BitString.uniformList k).map bitsVal =
      (PMF.uniformOfFintype (Fin (2 ^ k))).map Fin.val := by
  rw [← PMF.uniformOfFintype_map_equiv (wordEquiv k), BitString.uniformList, PMF.map_comp,
    PMF.map_comp]
  rfl

/-- A continuation that reads a uniform word only through its value. -/
theorem uniformList_bind_bitsVal {α : Type*} (k : ℕ) (F : ℕ → PMF α) :
    (BitString.uniformList k).bind (fun c ↦ F (bitsVal c)) =
      (PMF.uniformOfFintype (Fin (2 ^ k))).bind fun u ↦ F u.val := by
  have h := congrArg (fun p ↦ p.bind F) (uniformList_map_bitsVal k)
  simpa only [PMF.bind_map, Function.comp_def] using h

/-- Three uniform words of the same length read through their values. -/
theorem uniformList_bind_bitsVal₃ {α : Type*} (k : ℕ) (F : ℕ → ℕ → ℕ → PMF α) :
    ((BitString.uniformList k).bind fun c₁ ↦ (BitString.uniformList k).bind fun c₂ ↦
        (BitString.uniformList k).bind fun c₃ ↦ F (bitsVal c₁) (bitsVal c₂) (bitsVal c₃)) =
      (PMF.uniformOfFintype (Fin (2 ^ k))).bind fun u ↦
        (PMF.uniformOfFintype (Fin (2 ^ k))).bind fun v ↦
          (PMF.uniformOfFintype (Fin (2 ^ k))).bind fun r ↦ F u.val v.val r.val := by
  rw [uniformList_bind_bitsVal k (fun u ↦ (BitString.uniformList k).bind fun c₂ ↦
    (BitString.uniformList k).bind fun c₃ ↦ F u (bitsVal c₂) (bitsVal c₃))]
  congr 1
  funext u
  rw [uniformList_bind_bitsVal k (fun v ↦
    (BitString.uniformList k).bind fun c₃ ↦ F u.val v (bitsVal c₃))]
  congr 1
  funext v
  exact uniformList_bind_bitsVal k _

/-- One uniform bit read through its head. -/
theorem uniformList_one_bind {α : Type*} (F : Bool → PMF α) :
    (BitString.uniformList 1).bind (fun c ↦ F (c.headD false)) =
      (PMF.uniformOfFintype Bool).bind F := by
  rw [BitString.uniformList_succ, PMF.bind_bind]
  simp [PMF.pure_map]

/-! ### Fields of a uniform tape -/

/-- A function of a prefix and the rest reads two independent uniform words. -/
theorem uniformList_map_split {α : Type*} (a b : ℕ) (g : List Bool → List Bool → α) :
    (BitString.uniformList (a + b)).map (fun cs ↦ g (cs.take a) (cs.drop a)) =
      (BitString.uniformList a).bind fun x ↦ (BitString.uniformList b).map (g x) :=
  BitString.uniformList_bind_split a b (fun x y ↦ PMF.pure (g x y))

/-- A function of three leading fields and the rest. -/
theorem uniformList_map_split₃ {α : Type*} (a b c d : ℕ)
    (g : List Bool → List Bool → List Bool → List Bool → α) :
    (BitString.uniformList (a + (b + (c + d)))).map
        (fun cs ↦ g (cs.take a) ((cs.drop a).take b) ((cs.drop (a + b)).take c)
          (cs.drop (a + b + c))) =
      (BitString.uniformList a).bind fun x ↦ (BitString.uniformList b).bind fun y ↦
        (BitString.uniformList c).bind fun z ↦ (BitString.uniformList d).map (g x y z) := by
  have h₁ := uniformList_map_split a (b + (c + d))
    (fun x r ↦ g x (r.take b) ((r.drop b).take c) ((r.drop b).drop c))
  have e : (fun cs : List Bool ↦ g (cs.take a) ((cs.drop a).take b) ((cs.drop (a + b)).take c)
      (cs.drop (a + b + c))) = fun cs ↦ g (cs.take a) ((cs.drop a).take b)
        (((cs.drop a).drop b).take c) (((cs.drop a).drop b).drop c) := by
    funext cs
    simp only [List.drop_drop]
  rw [e, h₁]
  congr 1
  funext x
  rw [uniformList_map_split b (c + d) (fun y r ↦ g x y (r.take c) (r.drop c))]
  congr 1
  funext y
  exact uniformList_map_split c d (g x y)

theorem bit_ofFn {k : ℕ} (b : Fin k → Bool) (i : Fin k) : bit (List.ofFn b) i = b i := by
  simp [bit, List.getD_eq_getElem?_getD]

theorem beVal_ofFn (k : ℕ) (b : Fin k → Bool) :
    beVal k (List.ofFn b) = (wordEquiv k b : ℕ) := by
  change beVal k _ = bitsVal (List.ofFn b)
  simpa only [List.length_ofFn] using beVal_eq_bitsVal (List.ofFn b)

theorem beVal_lt (k : ℕ) (l : List Bool) : beVal k l < 2 ^ k := by
  have h : beVal k l = beVal k (List.ofFn fun i : Fin k => bit l i) := by
    unfold beVal; simp only [bit_ofFn]
  rw [h, beVal_ofFn]; exact Fin.isLt _

/-- The first `k` coins as a number below `2^k`. -/
def beFin (k : ℕ) (l : List Bool) : Fin (2 ^ k) := ⟨beVal k l, beVal_lt k l⟩

theorem coins_eq (n : ℕ) : coins n = (PMF.uniformOfFintype (Fin n → Bool)).map List.ofFn := rfl

/-- **`k` coins, big-endian, are uniform below `2^k`.** -/
theorem coins_map_beFin (k : ℕ) : (coins k).map (beFin k) = PMF.uniformOfFintype (Fin (2 ^ k)) := by
  rw [coins_eq, PMF.map_comp, ← PMF.uniformOfFintype_map_equiv (wordEquiv k)]
  congr 1
  funext b
  exact Fin.ext (beVal_ofFn k b)

theorem block_ofFn {n k : ℕ} (b : Fin (n * k) → Bool) (j : Fin n) :
    block k (List.ofFn b) j = List.ofFn fun i : Fin k => b (finProdFinEquiv (j, i)) := by
  unfold block
  congr 1
  funext i
  have hlt : k * (j : ℕ) + i < n * k := by
    have := finProdFinEquiv (j, i) |>.isLt
    simp only [finProdFinEquiv_apply_val] at this
    omega
  rw [show k * (j : ℕ) + i = ((⟨k * j + i, hlt⟩ : Fin (n * k)) : ℕ) from rfl, bit_ofFn]
  congr 1
  ext
  simp only [finProdFinEquiv_apply_val]
  ring

/-- **Blocks of coins are independent**: `n` blocks of `k` coins, each mapped by `f`. -/
theorem coins_map_blocks {α : Type} [Finite α] (n k : ℕ) (f : List Bool → α) :
    (coins (n * k)).map (fun l (j : Fin n) => f (block k l j)) =
      PMF.pi fun _ : Fin n => (coins k).map f := by
  let E : (Fin n → Fin k → Bool) ≃ (Fin (n * k) → Bool) :=
    (Equiv.curry (Fin n) (Fin k) Bool).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))
  have hE : ∀ c (j : Fin n) (i : Fin k), E c (finProdFinEquiv (j, i)) = c j i := by
    intro c j i
    simp [E, Equiv.arrowCongr_apply]
  rw [coins_eq, PMF.map_comp, ← PMF.uniformOfFintype_map_equiv E, PMF.map_comp]
  simp only [coins_eq, PMF.map_comp]
  rw [PMF.pi_map, PMF.pi_uniformOfFintype]
  congr 1
  funext c
  funext j
  simp only [Function.comp_apply, block_ofFn, hE]

/-- **Blocks of coins indexed by a finite type** through an enumeration `e`. -/
theorem coins_map_blocksE {ι α : Type} [Fintype ι] [Finite α] {n : ℕ} (e : ι ≃ Fin n) (k : ℕ)
    (f : List Bool → α) :
    (coins (n * k)).map (fun l (i : ι) => f (block k l (e i))) =
      PMF.pi fun _ : ι => (coins k).map f := by
  have h := congrArg (PMF.map fun v : Fin n → α => v ∘ e) (coins_map_blocks n k f)
  rw [PMF.map_comp, pi_comp_equiv] at h
  exact h

end
end SigabaNeo.CoinBlocks
