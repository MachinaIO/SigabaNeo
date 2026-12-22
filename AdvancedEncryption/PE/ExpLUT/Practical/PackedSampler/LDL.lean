import PE.ExpLUT.Practical.PackedSampler.Race

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

/-- Legal serializations between block barriers. Each address is
visited by the strided worker assigned in Workers. -/
structure Order where
  divide : ℕ → List (ℕ × ℕ)
  update : ℕ → List (ℕ × ℕ)
  scale : List ℕ
  dn : ∀ k, (divide k).Nodup
  un : ∀ k, (update k).Nodup
  sn : scale.Nodup
  dc : ∀ k i j, (i,j) ∈ divide k ↔ k < i ∧ i<M ∧ j=k
  uc : ∀ k i j, (i,j) ∈ update k ↔ k<j ∧ j ≤ i ∧ i<M
  sc : ∀ k, k ∈ scale ↔ k<M

def rectangle := (List.range M).product (List.range M)
def serialOrder : Order where
  divide := fun k => rectangle.filter fun ij => decide (k< ij.1 ∧ ij.2=k)
  update := fun k => rectangle.filter fun ij => decide (k< ij.2 ∧ ij.2≤ ij.1)
  scale := List.range M
  dn := fun _ => (List.Nodup.product List.nodup_range List.nodup_range).filter _
  un := fun _ => (List.Nodup.product List.nodup_range List.nodup_range).filter _
  sn := List.nodup_range
  dc := by intros;simp [rectangle];omega
  uc := by intros;simp [rectangle];omega
  sc := by simp

def schedule (o : Order) (x : Square) : ℕ → Cells
  | 0 => fun z => x z.1 z.2
  | k+1 => work (work (schedule o x k) (divJob k) (o.divide k)) (updateJob k) (o.update k)

theorem scheduled (o : Order) (x : Square) (hk : k≤M) :
    ∀ i<M, ∀ j, schedule o x k (i,j) = iterate x 0 k i j := by
  induction k with
  | zero => intros;rfl
  | succ k ih =>
    intro i hi j
    let y := work (schedule o x k) (divJob k) (o.divide k)
    let z := publish (iterate x 0 k) k
    have hp (r : ℕ) (hr : r<M) (s : ℕ) : squareOf y r s=z r s := by
      unfold y squareOf z
      rw [divisions _ _ (o.dn k) (o.dc k) hr]
      simp only [publish,squareOf,ih (by omega) r hr,ih (by omega) k (by omega)]
    rw [schedule,rank_one _ _ (o.un k) (o.uc k) hi,iterate,Nat.zero_add,pivotStep]
    change update (squareOf y) k i j = update z k i j
    by_cases h : k<j ∧ j ≤ i
    · simp only [update,h,rawUpdate,hp i hi,hp k (by omega),hp j (by omega)]
    · rw [update,update,ite_eq_right h,ite_eq_right h,hp i hi]

def scheduledBlock (o : Order) (x : Square) : Square :=
  let y := schedule o x M
  fun i j => work (fun k r => y (r,k)) scaleJob o.scale j i

theorem scheduled_eq (o : Order) (x : Square) (hi : i<M) (hj : j ≤ i) :
    scheduledBlock o x i j = scaleColumns (iterate x 0 M) i j := by
  have he := scaled (squareOf (schedule o x M)) o.scale o.sn o.sc hi hj
  simp only [scaleColumns,squareOf,scheduled o x le_rfl i hi,
    scheduled o x le_rfl j (hj.trans_lt hi)] at he
  exact he

theorem block_result (o : Order) {ms : Master} (h : MasterOf ms I)
    (z : Square) (s : Coeff) (i j : Fin M) (hj : j ≤ i) :
    scheduledBlock o (initSquare (cache ms) s z) i j = factorLoop (start I s) i j :=
  (scheduled_eq _ _ i.isLt hj).trans (factor_eq h s z i j hj)

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
