import PE.ExpLUT.Practical.CircuitWordNet

open AdvancedEncryption.ExpLUT.Practical

/-! Q64.64 integer tables. Parameters and factors are fixed per circuit.
The rank, bin selection, offset, point weight and acceptance are computed
inside the circuit. The table uses at most 193 entries. -/
namespace ExpLUTSaved.CDT
open Net
noncomputable section
set_option maxHeartbeats 1500000

abbrev Factors := Fin 70 → Fin (2^64)
structure Params where
  center : ℤ
  sigma : ℕ
  factors : Factors

def U : ℕ := 2^64

variable (A : Params)
def inv := U^2 / A.sigma
def shift := if A.sigma / U < 8 then 0 else Nat.log2 (A.sigma / U)
def half := if A.sigma / U < 8 then 12 * (A.sigma / U + 1) else 24

def runFactors (a : ℕ) (is : List (Fin 70)) (w : ℕ) :=
  is.foldl (fun y i => if a.testBit i.val then y * (A.factors i).val / U else y) w
def mass (t : ℕ) :=
  if t < 10*U then runFactors A (t*t/U/2) (List.finRange 70) (U-1) else 0
def weight (z : ℤ) := mass A ((z*U-A.center).natAbs * inv A / U)
def base := A.center / U
def bin (i : ℤ) : ℕ :=
  let j := i / 2 * (2:ℤ)^shift A
  if i = 2 * (half A : ℤ) then 0 else
    weight A (if i % 2 = 0 then base A - j else base A + 1 + j)
def bins := Finset.Icc (0:ℤ) (2*(half A:ℤ))
def total := ∑ i ∈ bins A, bin A i
def cumulative (z : ℤ) := ∑ i ∈ bins A, if i < z then bin A i else 0
def search (r : ℕ) : ℕ → ℤ → ℤ → ℤ
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo < hi then
      let j := (lo+hi)/2
      if r < cumulative A (j+1) then search r fuel lo j
      else search r fuel (j+1) hi
    else lo

def findBin (u : ℕ) := search A (u * total A / U) (2*half A+1) 0 (2*(half A:ℤ)+1)

theorem factors_lt (a : ℕ) (is : List (Fin 70)) (w : ℕ) (h : w < U) :
    runFactors A a is w < U := by
  induction is generalizing w with
  | nil => exact h
  | cons i is ih =>
    apply ih
    dsimp only
    split
    · apply (Nat.div_lt_iff_lt_mul (by unfold U; positivity : 0 < U)).mpr
      exact Nat.mul_lt_mul_of_lt_of_lt h (A.factors i).isLt
    · exact h

theorem mass_lt (t : ℕ) : mass A t < U := by
  unfold mass
  split
  · exact factors_lt A _ _ _ (by unfold U; decide)
  · unfold U; decide

theorem bin_lt (i : ℤ) : bin A i < U := by
  unfold bin
  dsimp only
  split
  · unfold U; decide
  · exact mass_lt A _

theorem half_le : half A ≤ 96 := by
  unfold half
  split <;> omega
theorem table_bound (F : ℤ → ℕ) (h : ∀ i, F i ≤ U) : ∑ i ∈ bins A, F i < 2^72 := by
  refine (Finset.sum_le_card_nsmul _ _ U (fun i _ => h i)).trans_lt ?_
  rw [bins,Int.card_Icc,smul_eq_mul]
  have := half_le A
  unfold U
  omega
theorem total_lt : total A < 2^72 := table_bound A _ fun i => (bin_lt A i).le
theorem cumulative_lt (z : ℤ) : cumulative A z < 2^72 := by
  apply table_bound
  intro i
  split
  · exact (bin_lt A i).le
  · exact Nat.zero_le _

variable {S : Type} {G : Ctx S} {f g : S → ℕ} {n : ℕ}
def fCost := 64*(128*8) + 64*3
theorem factor_net (kf : Word G f) (w : Word G g) (hg : Fits g 64)
    (is : List (Fin 70)) :
    ∃ H, Plan G H (is.length*fCost) ∧ Word H (fun t => runFactors A (f t) is (g t)) := by
  induction is generalizing G g with
  | nil => exact ⟨_,Plan.nil.weaken (by simp),w⟩
  | cons i is ih =>
    have hi : Fits (fun _ : S => (A.factors i).val) 64 := fun _ => (A.factors i).isLt
    obtain ⟨_,p,v⟩ := Net.mul w (wc _) hg hi
    have hp : Fits (fun t => g t * (A.factors i).val / 2^64) 64 := by
      intro t
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^64)).mpr
      exact Nat.mul_lt_mul_of_lt_of_lt (hg t) (hi t)
    obtain ⟨_,r,y⟩ := mux ((kf i.val).up p) (v.shr 64) (w.up p) hp hg
    obtain ⟨H,q,z⟩ := ih (kf.up (p.seq r)) y (fun t => by
      split
      · exact hp t
      · exact hg t)
    exact ⟨_,((p.seq r).seq q).weaken (by rw [List.length_cons,Nat.succ_mul]; unfold fCost; omega),z⟩

def prodCost (n : ℕ) := n*((n+n)*8)
def massCost (n : ℕ) := prodCost n + 70*fCost + n*4 + 64*3

theorem mass_net (kf : Word G f) (hf : Fits f n) (hn : 68 ≤ n) :
    ∃ H, Plan G H (massCost n) ∧ Word H (fun t => mass A (f t)) := by
  obtain ⟨_,p,sq⟩ := Net.mul kf kf hf hf
  obtain ⟨_,r,y⟩ := factor_net A ((sq.shr 64).shr 1) (wc (U-1))
    (fun _ => by unfold U; decide) (List.finRange 70)
  have hcut : Fits (fun _ : S => 10*U) 68 := fun _ => by change 10*2^64 < 2^68; decide
  obtain ⟨_,s,d⟩ := less (kf.up (p.seq r)) (wc _) hf (hcut.pad hn)
  obtain ⟨H,q,z⟩ := mux d (y.up s) (wc 0)
    (n := 64) (fun _ => factors_lt A _ _ _ (by unfold U; decide)) (fun _ => by decide)
  refine ⟨_,(((p.seq r).seq s).seq q).weaken (by simp [massCost,prodCost]),?_⟩
  convert z using 1
  funext t
  unfold mass
  split <;> split <;> first | rfl | (rename_i h g; exact (g (decide_eq_true h)).elim) | (rename_i h g; exact (h (of_decide_eq_true g)).elim)

theorem search_bounds (r fuel : ℕ) (lo hi : ℤ) (h : lo ≤ hi) :
    lo ≤ search A r fuel lo hi ∧ search A r fuel lo hi ≤ hi := by
  induction fuel generalizing lo hi with
  | zero => exact ⟨le_rfl,h⟩
  | succ k ih =>
    rw [search]
    split
    · dsimp only
      split
      · have := ih lo ((lo+hi)/2) (by omega)
        omega
      · have := ih ((lo+hi)/2+1) hi (by omega)
        omega
    · omega

def lookupCost (bits : ℕ) := 136*4 + bits*3

theorem search_net (kf : Word G f) (hf : Fits f 136) (payload : ℤ → ℕ)
    (fuel : ℕ) (lo hi : ℤ) (h : lo ≤ hi) (bound : ∀ j, lo ≤ j → j ≤ hi → payload j < 2^n) :
    ∃ H, Plan G H ((hi-lo).toNat * lookupCost n) ∧
      Word H (fun t => payload (search A (f t) fuel lo hi)) := by
  induction fuel generalizing G lo hi with
  | zero => exact ⟨_,Plan.nil.weaken (Nat.zero_le _),wc (payload lo)⟩
  | succ k ih =>
    by_cases lt : lo < hi
    · let j := (lo+hi)/2
      have left : lo ≤ j := by unfold j; omega
      have right : j+1 ≤ hi := by unfold j; omega
      obtain ⟨_,p,d⟩ := less kf (wc (cumulative A (j+1))) hf
        (fun _ => (cumulative_lt A _).trans_le (by decide))
      obtain ⟨_,r,x⟩ := ih (kf.up p) lo j left (fun i l u => bound i l (by omega))
      obtain ⟨_,s,y⟩ := ih (kf.up (p.seq r)) (j+1) hi right (fun i l u => bound i (by omega) u)
      obtain ⟨H,q,w⟩ := mux (d.up (r.seq s)) (x.up s) y (n := n)
        (fun t => by have := search_bounds A (f t) k lo j left; apply bound <;> omega)
        (fun t => by have := search_bounds A (f t) k (j+1) hi right; apply bound <;> omega)
      refine ⟨_,(((p.seq r).seq s).seq q).weaken ?_,?_⟩
      · have eq : (hi-lo).toNat = (j-lo).toNat + (hi-(j+1)).toNat + 1 := by omega
        rw [eq,Nat.add_mul,Nat.add_mul,one_mul]
        unfold lookupCost
        omega
      · convert w using 1
        funext t
        rw [search, ite_eq_left lt]
        dsimp only [j,decide_eq_true_eq]
        split <;> rename_i h <;> simp [h]
    · refine ⟨_,Plan.nil.weaken (Nat.zero_le _),?_⟩
      simp only [search,ite_eq_right lt]
      exact wc _

theorem index_le (u : ℕ) : 0 ≤ findBin A u ∧ findBin A u ≤ 193 := by
  have := search_bounds A (u*total A/U) (2*half A+1) 0 (2*(half A:ℤ)+1) (by omega)
  have := half_le A
  unfold findBin
  omega

def tableCost := 64*(136*8) + 193*lookupCost 8 + 193*lookupCost 64

theorem lookup_net (kf : Word G f) (hf : Fits f 64) :
    ∃ H, Plan G H tableCost ∧ Word H (fun t => (findBin A (f t)).toNat) ∧
      Word H (fun t => bin A (findBin A (f t))) := by
  obtain ⟨_,p,v⟩ := Net.mul kf (wc (total A)) hf (m := 72) (fun _ => total_lt A)
  have hr : Fits (fun t => f t * total A / 2^64) 136 := fun t =>
    (Nat.div_le_self _ _).trans_lt ((hf.mul (g := fun _ => total A) (m := 72)
      (fun _ => total_lt A)) t)
  have h := half_le A
  obtain ⟨_,r,x⟩ := search_net A (v.shr 64) hr Int.toNat (2*half A+1)
    0 (2*(half A:ℤ)+1) (by omega) (n := 8) (fun i l u => by omega)
  obtain ⟨_,s,y⟩ := search_net A ((v.shr 64).up r) hr (bin A) (2*half A+1)
    0 (2*(half A:ℤ)+1) (by omega) (n := 64) (fun i _ _ => bin_lt A i)
  exact ⟨_,((p.seq r).seq s).weaken (by unfold tableCost lookupCost; omega),x.up s,y⟩
end
end ExpLUTSaved.CDT
