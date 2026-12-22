import PE.ExpLUT.Practical.CircuitUniformScaleLayout
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Calibrated
open ExpLUTSaved.CDT
open ExpLUTSaved.Uniform.KeyNet ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
open ExpLUTSaved.Uniform.Moving
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m k r u v : ℕ} {x : S → ℤ} {i o : S → ℕ}
  {C : S → CDT.Params}

variable {b : ℕ} {c : S → List Bool}

def branchFee (k : ℕ) := 129*3+batchK k 128+bitsK k*3

theorem batchBound (A : CDT.Params) (l : shift A ≤ k) (x : ℤ) (c : List Bool) :
    batch (vary A x) 128 0 c < 2^bitsK k :=
  (batch_lt _ _ _ _).trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (Nat.add_le_add_right l 10) 3))

def selectAux (bank : Control b G C) (l : b ≤ k) (w : Frac G x) (d : Bits G db c)
    (i : ℕ) (h : i ≤ b+9) :
    Σ H, Plan G H (i*branchFee k) ×' Word H (fun t =>
      if index (C t) < i then batch (vary (C t) (x t)) 128 0 (c t) else 0) := by
  induction i generalizing G with
  | zero =>
    simp only [Nat.not_lt_zero,↓reduceIte,zero_mul]
    exact ⟨_,Plan.nil,wc 0⟩
  | succ i ih =>
    obtain ⟨_,p,a⟩ := ih bank w d (by omega)
    let j : Fin (b+9) := ⟨i,h⟩
    obtain ⟨_,q,v⟩ := assign (bank.inc p.sub) j
    obtain ⟨_,r,y⟩ := batchNet (layout j) v ((layout_shift j).trans l) (w.up (p.seq q))
      (d.up (p.seq q).sub) 128 0 le_rfl
    have g : Fits (fun t => if index (C t) < i then
        batch (vary (C t) (x t)) 128 0 (c t) else 0) (bitsK k) := by
      intro t
      dsimp only
      split
      · exact batchBound _ ((bank.bounded t).trans l) _ _
      exact Nat.two_pow_pos _
    have f : Fits (fun t => batch (vary (choose (C t) j.val) (x t)) 128 0 (c t)) (bitsK k) :=
      fun t => batchBound _ ((v.scale t).trans_le ((layout_shift j).trans l)) _ _
    obtain ⟨_,s,z⟩ := mux ((bank.flag j).up ((p.seq q).seq r)) y (a.up (q.seq r)) f g
    refine ⟨_,(p.seq ((q.seq r).seq s)).weaken (by rw [Nat.succ_mul i]; exact le_rfl),?_⟩
    convert z using 1
    funext t
    simp only [j,decide_eq_true_eq,choose]
    split_ifs <;> first | rfl | omega

def selected (bank : Control b G C) (l : b ≤ k) (w : Frac G x) (d : Bits G db c) :
    Σ H, Plan G H ((b+9)*branchFee k) ×' Word H (fun t => batch (vary (C t) (x t)) 128 0 (c t)) := by
  obtain ⟨_,p,y⟩ := selectAux bank l w d (b+9) le_rfl
  have e (t : S) : index (C t) < b+9 := by
    have := bank.bounded t
    unfold index
    split <;> omega
  simp only [ite_eq_left (e _)] at y
  exact ⟨_,p,y⟩

def sampleCost (b n k : ℕ) := (0+toMod n 64)+(b+9)*branchFee k+bitsK k*4+coordK n k
def sampleAll (bank : Control b G C) (l : b ≤ k) (w : I n G x) (d : Bits G db c)
    (h : ∀ t, BlockSampler.IntegerTable.Valid (actual (vary (C t) (x t)))) :
    Build G (sampleCost b n k) (I (outK n k)) (fun t =>
      FiniteSampler.sample (BlockSampler.IntegerTable.table _ (h t)) (c t)) := by
  let B t := vary (C t) (x t)
  let i t := batch (B t) 128 0 (c t)
  obtain ⟨_,p,z⟩ := fractional w
  obtain ⟨_,r,y⟩ := selected (bank.inc p.sub) l z (d.up p.sub)
  have hi : Fits i (bitsK k) := fun t => (batch_lt _ _ _ _).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.add_le_add_right ((bank.bounded t).trans l) 10) 3))
  obtain ⟨_,s,a⟩ := less (wc 0) y (fun _ => Nat.two_pow_pos _) hi
  obtain ⟨_,u,v⟩ := coordNet (layout 0) (sti ((p.seq r).seq s).sub w) (y.up s) hi
  have eq (t : S) : FiniteSampler.sample (BlockSampler.IntegerTable.table _ (h t)) (c t) =
      decode (B t) (i t) := by
    unfold FiniteSampler.sample i
    rw [retries_actual, batch_eq _ _ _ _ (by rw [d.1]; exact le_rfl)]
    simp [FinitePE.slot,List.take_of_length_le (show (c t).length ≤ 192*128 from (d.1 t).le),B]
  refine ⟨_,((p.seq r).seq s).seq u,?_,_,v,?_⟩
  · convert a.up u using 1
    funext t
    dsimp only
    rw [eq]
    change (decode (B t) (i t)).isSome = decide (0 < i t)
    simp only [decode]
    split <;> rename_i l
    · simp [l]
    simp [Nat.pos_of_ne_zero l]
  intro t
  dsimp only
  rw [eq,decode]
  have e (i j : ℕ) : coord (B t) i j = coord (vary (layout 0) (x t)) i j := by
    simp only [B,vary,coord,base]
  split
  · simp
  rw [e]
  intro
  rfl

end ExpLUTSaved.Uniform.Calibrated
