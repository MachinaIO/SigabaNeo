import PE.ExpLUT.Practical.CircuitUniformFactorTree
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Variable
open ExpLUTSaved.CDT
open ExpLUTSaved.Uniform.KeyNet ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
open ExpLUTSaved.Uniform.Moving
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m k r u v : ℕ} {x : S → ℤ} {i o : S → ℕ}
  {F : S → BlockSampler.Factors}

variable (A : CDT.Params) {c : S → List Bool}
def batchNet (bank : Bank G F) (b : shift A ≤ k) (w : Frac G x) (d : Bits G m c)
    (r j : ℕ) (h : j+192*r ≤ m) :
    Σ H, Plan G H (batchK k r) ×' Word H (fun t => batch (vary (withFactors A (F t)) (x t)) r j (c t)) := by
  have wide (t : S) : bits (vary (withFactors A (F t)) (x t)) ≤ bitsK k :=
    Nat.add_le_add_right (Nat.add_le_add_right b 10) 3
  induction r generalizing G j with
  | zero => exact ⟨_,Plan.nil.weaken (Nat.zero_le _),wc 0⟩
  | succ r ih =>
    rw [Nat.mul_succ] at h
    have kw (i : ℕ) (hi : i+64 ≤ m) : Word G (fun t => ExpLUTSaved.Net.read i 64 (c t)) :=
      (d.slice i 64 hi).word.1
    have hw (i : ℕ) (hi : i+64 ≤ m) : Fits (fun t => ExpLUTSaved.Net.read i 64 (c t)) 64 :=
      (d.slice i 64 hi).word.2
    obtain ⟨_,p,a⟩ := attemptNet A bank b w (kw j (by omega)) (kw (j+64) (by omega))
      (kw (j+128) (by omega)) (hw j (by omega)) (hw _ (by omega))
    obtain ⟨_,q,y⟩ := ih (bank.inc p.sub) (w.up p) (d.up p.sub) (j+192) (by omega)
    have hx : Fits (fun t => headCode (vary (withFactors A (F t)) (x t)) (c t) j) (bitsK k) :=
      fun t => (raw_lt _ _ _ _).trans_le (Nat.pow_le_pow_right (by decide) (wide t))
    obtain ⟨_,s,v⟩ := less (wc 0) (a.up q) (fun _ => by positivity) hx
    obtain ⟨_,l,z⟩ := mux v ((a.up q).up s) (y.up s) hx
      (fun t => (batch_lt _ _ _ _).trans_le (Nat.pow_le_pow_right (by decide) (wide t)))
    refine ⟨_,(((p.seq q).seq s).seq l).weaken (by unfold batchK; rw [Nat.succ_mul]; omega),?_⟩
    convert z using 1
    funext t
    rw [batch]
    simp only [decide_eq_true_eq]; rfl

def sampleNet (bank : Bank G F) (b : shift A ≤ k) (w : I n G x) (d : Bits G db c)
    (h : ∀ t, BlockSampler.IntegerTable.Valid (actual (vary (withFactors A (F t)) (x t)))) :
    Build G (sampleK n k) (I (outK n k)) (fun t =>
      FiniteSampler.sample (BlockSampler.IntegerTable.table _ (h t)) (c t)) := by
  let B t := vary (withFactors A (F t)) (x t)
  let i t := batch (B t) 128 0 (c t)
  obtain ⟨_,p,z⟩ := fractional w
  obtain ⟨_,r,y⟩ := batchNet A (bank.inc p.sub) b z (d.up p.sub) 128 0 le_rfl
  have hi : Fits i (bitsK k) := fun t => (batch_lt _ _ _ _).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.add_le_add_right b 10) 3))
  obtain ⟨_,s,a⟩ := less (wc 0) y (fun _ => Nat.two_pow_pos _) hi
  obtain ⟨_,u,v⟩ := coordNet A (sti ((p.seq r).seq s).sub w) (y.up s) hi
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
  split <;> simp [B,i]
  rfl

end ExpLUTSaved.Uniform.Variable
