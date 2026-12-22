import PE.ExpLUT.Practical.CircuitUniformKeySearch

/-! Fixed-tape rejection at arbitrary signed centers. The first accepted
label determines the signed coordinate. Zero propagates exhaustion. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.CDT
open ExpLUTSaved.Uniform.KeyNet ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {S : Type} {G H : Ctx S} {n m k r u v : ℕ} {x : S → ℤ} {i o : S → ℕ}

variable (A : ExpLUTSaved.CDT.Params) {c : S → List Bool}

def batchK (k r : ℕ) := r * (tryK k+bitsK k*4+bitsK k*3)
def batchNet (b : shift A ≤ k) (w : Frac G x) (d : Bits G m c)
    (r j : ℕ) (h : j+192*r ≤ m) :
    Σ H, Plan G H (batchK k r) ×' Word H (fun t => batch (vary A (x t)) r j (c t)) := by
  have wide (t : S) : bits (vary A (x t)) ≤ bitsK k :=
    Nat.add_le_add_right (Nat.add_le_add_right b 10) 3
  induction r generalizing G j with
  | zero => exact ⟨_,Plan.nil.weaken (Nat.zero_le _),wc 0⟩
  | succ r ih =>
    rw [Nat.mul_succ] at h
    have kw (i : ℕ) (hi : i+64 ≤ m) : Word G (fun t => ExpLUTSaved.Net.read i 64 (c t)) :=
      (d.slice i 64 hi).word.1
    have hw (i : ℕ) (hi : i+64 ≤ m) : Fits (fun t => ExpLUTSaved.Net.read i 64 (c t)) 64 :=
      (d.slice i 64 hi).word.2
    obtain ⟨_,p,a⟩ := attemptNet A b w (kw j (by omega)) (kw (j+64) (by omega))
      (kw (j+128) (by omega)) (hw j (by omega)) (hw _ (by omega))
    obtain ⟨_,q,y⟩ := ih (w.up p) (d.up p.sub) (j+192) (by omega)
    have hx : Fits (fun t => headCode (vary A (x t)) (c t) j) (bitsK k) :=
      fun t => (raw_lt _ _ _ _).trans_le (Nat.pow_le_pow_right (by decide) (wide t))
    obtain ⟨_,s,v⟩ := less (wc 0) (a.up q) (fun _ => by positivity) hx
    obtain ⟨_,l,z⟩ := mux v ((a.up q).up s) (y.up s) hx
      (fun t => (batch_lt _ _ _ _).trans_le (Nat.pow_le_pow_right (by decide) (wide t)))
    refine ⟨_,(((p.seq q).seq s).seq l).weaken (by unfold batchK; rw [Nat.succ_mul]; omega),?_⟩
    convert z using 1
    funext t
    rw [batch]
    simp only [decide_eq_true_eq]; rfl

def offsetK (n k : ℕ) := max (n+65) (bitsK k)
def outK (n k : ℕ) := offsetK n k+2
def coordK (n k : ℕ) :=
  let a := offsetK n k
  baseCost n+subN (bitsK k)+addI a+addI a+addI (a+1)+(outK n k*3+outK n k*3)

def coordNet (w : I n G x) (a : Word G i) (l : Fits i (bitsK k)) :
    Σ H, Plan G H (coordK n k) ×' I (outK n k) H
      (fun t => coord (vary A (x t)) (i t) (i t/2-1)) := by
  have b : Fits (fun t => i t/2) (bitsK k) := fun t => (Nat.div_le_self _ _).trans_lt (l t)
  have h : Fits (fun _ : S => 1) (bitsK k) := fun _ =>
    lt_of_lt_of_le (by decide : 1 < 2^1)
      (Nat.pow_le_pow_right (by decide) (by unfold bitsK; omega))
  obtain ⟨_,p,z⟩ := integral w
  obtain ⟨_,r,y⟩ := minusNat ((a.shr 1).up p) (wc _) b h
  have o := iNat y (fun t => (Nat.sub_le _ _).trans_lt (b t))
  let j := offsetK n k
  have x1 := (sti r.sub z).expand (le_max_left (n+65) (bitsK k))
  have x2 := o.expand (le_max_right (n+65) (bitsK k))
  obtain ⟨_,s,f⟩ := plusI x1 x2.flip
  obtain ⟨_,d,g⟩ := plusI (sti s.sub x1)
    (iconst 1 (k := j) (lt_of_lt_of_le (by decide : (1:ℤ).natAbs < 2^1)
      (Nat.pow_le_pow_right (by decide) (by unfold j offsetK; omega))))
  obtain ⟨_,u,v⟩ := plusI g ((sti (s.seq d).sub x2).expand (Nat.le_succ _))
  let all := (((p.seq r).seq s).seq d).seq u
  obtain ⟨_,t,y⟩ := iMux ((a 0).up all) v ((sti (d.seq u).sub f).expand (Nat.le_succ _))
  refine ⟨_,all.seq t,?_⟩
  convert y using 1
  · rfl
  funext t
  rcases Nat.mod_two_eq_zero_or_one (i t) with e|e <;>
    simp [coord,base,vary,Nat.testBit_zero,e,sub_eq_add_neg]

def sampleK (n k : ℕ) := (0+toMod n 64)+batchK k 128+bitsK k*4+coordK n k
def sampleNet (b : shift A ≤ k) (w : I n G x) (d : Bits G db c)
    (h : ∀ t, BlockSampler.IntegerTable.Valid (actual (vary A (x t)))) :
    Build G (sampleK n k) (I (outK n k)) (fun t =>
      FiniteSampler.sample (BlockSampler.IntegerTable.table _ (h t)) (c t)) := by
  let B t := vary A (x t)
  let i t := batch (B t) 128 0 (c t)
  obtain ⟨_,p,z⟩ := fractional w
  obtain ⟨_,r,y⟩ := batchNet A b z (d.up p.sub) 128 0 le_rfl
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

end
end ExpLUTSaved.Uniform.Moving
