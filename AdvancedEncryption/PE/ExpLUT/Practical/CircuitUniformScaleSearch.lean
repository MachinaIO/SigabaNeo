import PE.ExpLUT.Practical.CircuitUniformScale
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Calibrated
open ExpLUTSaved.CDT
open ExpLUTSaved.Uniform.KeyNet ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
open ExpLUTSaved.Uniform.Moving
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m k r u v : ℕ} {x : S → ℤ} {i o : S → ℕ}
  {C : S → CDT.Params}

variable (A : CDT.Params)
def searchNet (bank : Data G A C) (b : shift A ≤ k) (w : Frac G x) {f : S → ℕ} (kf : Word G f)
    (hf : Fits f 136) (payload : S → ℤ → ℕ)
    (run : ∀ j : ℤ, 0 ≤ j → j ≤ 193 → Calc G u Word (fun t => payload t j))
    (bound : ∀ t j, 0 ≤ j → j ≤ 193 → payload t j < 2^n)
    (fuel : ℕ) (lo hi : ℤ) (hl : 0 ≤ lo) (hr : hi ≤ 193) (h : lo ≤ hi) :
    Σ H, Plan G H (tree k n u (hi-lo).toNat) ×' Word H
      (fun t => payload t (search (vary (C t) (x t)) (f t) fuel lo hi)) := by
  have leaf (a : ℕ) : u ≤ tree k n u a :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _)
  induction fuel generalizing G lo hi with
  | zero =>
    obtain ⟨_,p,v⟩ := run lo hl (h.trans hr) G (Sub.refl _)
    exact ⟨_,p.weaken (leaf _),v⟩
  | succ j ih =>
    by_cases l : lo < hi
    · let d := (lo+hi)/2
      have hd : lo ≤ d := by unfold d; omega
      have hu : d+1 ≤ hi := by unfold d; omega
      obtain ⟨_,a,y⟩ := cumulativeNet A bank b w (d+1)
      obtain ⟨_,p,c⟩ := less (kf.up a) y hf
        (fun _ => (cumulative_lt _ _).trans_le (by decide))
      have q := a.seq p
      obtain ⟨_,r,z⟩ := ih (bank.inc q.sub) (w.up q) (kf.up q)
        (fun j l h _ g => run j l h _ (q.sub.trans g)) lo d hl (by omega) hd
      have qr := q.seq r
      obtain ⟨_,s,v⟩ := ih (bank.inc qr.sub) (w.up qr) (kf.up qr)
        (fun j l h _ g => run j l h _ (qr.sub.trans g)) (d+1) hi (by omega) hr hu
      obtain ⟨_,g,o⟩ := mux (c.up (r.seq s)) (z.up s) v (n := n)
        (fun t => by have := search_bounds (vary (C t) (x t)) (f t) j lo d hd; apply bound <;> omega)
        (fun t => by have := search_bounds (vary (C t) (x t)) (f t) j (d+1) hi hu; apply bound <;> omega)
      refine ⟨_,((qr.seq s).seq g).weaken ?_,?_⟩
      · have e : (hi-lo).toNat = (d-lo).toNat+(hi-(d+1)).toNat+1 := by omega
        unfold tree branch
        rw [e]; simp only [Nat.add_mul,one_mul]; omega
      convert o using 1
      funext t
      rw [search,ite_eq_left l]
      simp only [d,decide_eq_true_eq]
      split <;> rfl
    obtain ⟨_,p,v⟩ := run lo hl (h.trans hr) G (Sub.refl _)
    simp only [search,ite_eq_right l]
    exact ⟨_,p.weaken (leaf _),v⟩

def findNet (bank : Data G A C) (b : shift A ≤ k) (w : Frac G x) {f : S → ℕ} (kf : Word G f)
    (hf : Fits f 64) :
    Σ H, Plan G H (tableK k) ×' Word H (fun t => (findBin (vary (C t) (x t)) (f t)).toNat) ×'
      Word H (fun t => bin (vary (C t) (x t)) (findBin (vary (C t) (x t)) (f t))) := by
  have a : Fits (fun t => total (vary (C t) (x t))) 72 := fun _ => total_lt _
  obtain ⟨D,r,y⟩ := totalNet A bank b w (bins A) (Finset.Subset.refl _)
  have hy : Word D (fun t => total (vary (C t) (x t))) := by
    simp only [total,bank.same]
    exact y
  obtain ⟨_,p,z⟩ := Net.mul (kf.up r) hy hf a
  have l := r.seq p
  have ht : Fits (fun t => f t * total (vary (C t) (x t)) / 2^64) 136 := fun t =>
    (Nat.div_le_self _ _).trans_lt (hf.mul a t)
  have g := half_le A
  obtain ⟨_,s,i⟩ := searchNet A (bank.inc l.sub) b (w.up l) (z.shr 64) ht (fun _ j => j.toNat)
    (fun _ _ _ _ _ => ⟨_,.nil,wc _⟩) (n := 8) (fun _ _ _ _ => by omega)
    (2*half A+1) 0 (2*(half A:ℤ)+1) le_rfl (by omega) (by omega)
  obtain ⟨_,q,v⟩ := searchNet A (bank.inc (l.seq s).sub) b (w.up (l.seq s)) ((z.shr 64).up s) ht
    (fun t => bin (vary (C t) (x t))) (u := massK k)
    (fun j hj gj _ e => binNet (x := x) A (bank.inc ((l.seq s).sub.trans e)) b (fun i => ((w.up (l.seq s)) i).inc e) j hj gj)
    (n := 64) (fun _ _ _ _ => bin_lt _ _) (2*half A+1) 0 (2*(half A:ℤ)+1)
    le_rfl (by omega) (by omega)
  have d : (2*(half A:ℤ)+1-0).toNat ≤ 193 := by omega
  simp only [findBin,bank.last]
  refine ⟨_,((l.seq s).seq q).weaken ?_,i.up q,v⟩
  unfold tableK tree
  gcongr

def attemptNet (bank : Data G A C) (b : shift A ≤ k) (h : Frac G x) {u v w : S → ℕ}
    (ku : Word G u) (kv : Word G v) (kw : Word G w) (hu : Fits u 64) (hw : Fits w 64) :
    Σ H, Plan G H (tryK k) ×' Word H (fun t => CDT.raw (vary (C t) (x t)) (u t) (v t) (w t)) := by
  let B t := vary (C t) (x t)
  let j := fun t => findBin (B t) (u t)
  let i := fun t => (j t).toNat
  let o := fun t => off A (i t) (v t)
  obtain ⟨_,p,kj,kb⟩ := findNet A bank b h ku hu
  have ho : Fits o (widthK k) := fun t => (off_lt A _ _ (by
    have := index_le (B t) (u t)
    unfold i j
    omega)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right b 10))
  obtain ⟨_,q,ko⟩ := Net.add ((kj.shr 1).shl (shift A)) ((kv.low (shift A)).up p) ho
  obtain ⟨_,s,km⟩ := massNet A (bank.inc (p.seq q).sub) (h.up (p.seq q)) (kj.up q) ko ho
  have hb : Fits (fun t => bin (B t) (j t)) 64 := fun _ => bin_lt _ _
  obtain ⟨_,a,ka⟩ := Net.mul (kb.up (q.seq s)) (kw.up ((p.seq q).seq s)) hb hw
  have ha : Fits (fun t => bin (B t) (j t) * w t / 2^64) 128 :=
    fun t => (Nat.div_le_self _ _).trans_lt (hb.mul hw t)
  obtain ⟨_,d,kc⟩ := less (ka.shr 64) (km.up a) ha
    (fun _ => (mass_lt _ _).trans_le (by unfold U; decide))
  obtain ⟨_,c,kd⟩ := gate (Net.kc (decide (shift A = 0))) kc (· || ·)
  have rest := (((q.seq s).seq a).seq d).seq c
  obtain ⟨_,f,low⟩ := mux ((kj 0).up rest) (wc 3) (wc 2) (n := 2)
    (fun _ => by decide) (fun _ => by decide)
  have hl : Fits (fun t => label (i t) (o t)) (bitsK k) := by
    intro t
    have := ho t
    simp only [label,bitsK,pow_add]
    split <;> omega
  obtain ⟨_,e,kl⟩ := Net.add (((ko.shl 1).up (((s.seq a).seq d).seq c)).up f) low hl
  obtain ⟨_,g,kf⟩ := mux (kd.up (f.seq e)) kl (wc 0) hl (fun _ => by positivity)
  simp only [CDT.raw,bank.offset,bank.steps]
  refine ⟨_,((((p.seq rest).seq f).seq e).seq g).weaken ?_,kf⟩
  unfold tryK acceptCost
  omega

end ExpLUTSaved.Uniform.Calibrated
