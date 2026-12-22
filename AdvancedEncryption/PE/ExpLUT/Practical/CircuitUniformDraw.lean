import PE.ExpLUT.Practical.CircuitUniformTape

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Draw
open ExpLUTSaved.Uniform.Net ExpLUTSaved.CDT
open ExpLUTSaved.Net (read_lt)
variable (A : ExpLUTSaved.CDT.Params)
variable {S : Type} {G : Ctx S} {f g : S → ℕ} {n : ℕ}
def factor_net (kf : Word G f) (w : Word G g) (hg : Fits g 64)
    (is : List (Fin 70)) :
    Σ H, Plan G H (is.length*fCost) ×' Word H (fun t => runFactors A (f t) is (g t)) := by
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

def mass_net (kf : Word G f) (hf : Fits f n) (hn : 68 ≤ n) :
    Σ H, Plan G H (massCost n) ×' Word H (fun t => mass A (f t)) := by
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

def search_net (kf : Word G f) (hf : Fits f 136) (payload : ℤ → ℕ)
    (fuel : ℕ) (lo hi : ℤ) (h : lo ≤ hi) (bound : ∀ j, lo ≤ j → j ≤ hi → payload j < 2^n) :
    Σ H, Plan G H ((hi-lo).toNat * lookupCost n) ×'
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

def lookup_net (kf : Word G f) (hf : Fits f 64) :
    Σ H, Plan G H tableCost ×' Word H (fun t => (findBin A (f t)).toNat) ×'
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
variable {i o u v w : S → ℕ}
def scale_net (ki : Word G i) (ko : Word G o) (ho : Fits o (width A)) :
    Σ H, Plan G H (scaleCost A) ×' Word H (fun t => scale A (i t) (o t)) ×'
      Fits (fun t => scale A (i t) (o t)) (tBits A) := by
  have hp : U < 2^65 := by unfold U; decide
  obtain ⟨_,p,b⟩ := mux (ki 0) (wc (U-frac A)) (wc (frac A)) (n := 65)
    (fun _ => (Nat.sub_le _ _).trans_lt hp) (fun _ => (frac_le A).trans_lt hp)
  have h : Fits (fun t => 2^64*o t + bias A (i t)) (width A+65) := by
    intro t
    rw [pow_add]
    have h1 := Nat.mul_le_mul_left (2^64) (ho t)
    have h2 := bias_le A (i t)
    unfold U at h2
    dsimp
    omega
  obtain ⟨_,r,d⟩ := Net.add ((ko.shl 64).up p) b h
  have hv : Fits (fun _ : S => inv A) 129 :=
    fun _ => (Nat.div_le_self _ _).trans_lt (by unfold U; decide)
  obtain ⟨_,s,e⟩ := Net.mul d (wc _) h hv
  exact ⟨_,(p.seq r).seq s,e.shr 64, fun t => (Nat.div_le_self _ _).trans_lt (h.mul hv t)⟩

def attempt_net (ku : Word G u) (kv : Word G v) (kw : Word G w)
    (hu : Fits u 64) (hw : Fits w 64) :
    Σ H, Plan G H (attemptCost A) ×' Word H (fun t => raw A (u t) (v t) (w t)) := by
  let j := fun t => findBin A (u t)
  let i := fun t => (j t).toNat
  let o := fun t => off A (i t) (v t)
  obtain ⟨_,p,kj,kb⟩ := lookup_net A ku hu
  have ho : Fits o (width A) := fun t => off_lt A _ _ (by
    have := index_le A (u t)
    unfold i j
    omega)
  obtain ⟨_,q,ko⟩ := Net.add ((kj.shr 1).shl (shift A)) ((kv.low (shift A)).up p) ho
  obtain ⟨_,r,kt,ht⟩ := scale_net A (kj.up q) ko ho
  obtain ⟨_,s,km⟩ := mass_net A kt ht (by unfold tBits; omega)
  have hb : Fits (fun t => bin A (j t)) 64 := fun _ => bin_lt A _
  obtain ⟨_,a,ka⟩ := Net.mul (kb.up ((q.seq r).seq s)) (kw.up (((p.seq q).seq r).seq s)) hb hw
  have ha : Fits (fun t => bin A (j t) * w t / 2^64) 128 :=
    fun t => (Nat.div_le_self _ _).trans_lt (hb.mul hw t)
  obtain ⟨_,b,kc⟩ := less (ka.shr 64) (km.up a) ha
    (fun _ => (mass_lt A _).trans_le (by unfold U; decide))
  obtain ⟨_,c,kd⟩ := gate (Net.kc (decide (shift A = 0))) kc (· || ·)
  have rest := ((((q.seq r).seq s).seq a).seq b).seq c
  obtain ⟨_,d,low⟩ := mux ((kj 0).up rest) (wc 3) (wc 2) (n := 2)
    (fun _ => by decide) (fun _ => by decide)
  have hl : Fits (fun t => label (i t) (o t)) (bits A) := fun t => label_lt A _ _ (ho t)
  obtain ⟨_,e,kl⟩ := Net.add (((ko.shl 1).up ((((r.seq s).seq a).seq b).seq c)).up d) low hl
  obtain ⟨_,f,kf⟩ := mux (kd.up (d.seq e)) kl (wc 0) hl (fun _ => by positivity)
  refine ⟨_,((((p.seq rest).seq d).seq e).seq f).weaken ?_,kf⟩
  unfold attemptCost weightCost acceptCost
  omega
def batch_net {m : ℕ} {S : Type} {G : Ctx S} {coin : S → List Bool} (h : Bus G m coin)
    (r i : ℕ) (hi : i+192*r ≤ m) :
    Σ H, Plan G H (batchCost A r) ×' Word H (fun t => batch A r i (coin t)) := by
  induction r generalizing G i with
  | zero => exact ⟨_,Plan.nil.weaken (Nat.zero_le _),wc 0⟩
  | succ r ih =>
    rw [Nat.mul_succ] at hi
    have kw (j : ℕ) (hj : j+64 ≤ m) : Word G (fun t => ExpLUTSaved.Net.read j 64 (coin t)) :=
      fun k => h.word j 64 hj k
    have hw (j : ℕ) (hj : j+64 ≤ m) : Fits (fun t : S => ExpLUTSaved.Net.read j 64 (coin t)) 64 :=
      fun t => read_lt _ _ _ (by rw [h.1 t]; exact hj)
    obtain ⟨_,p,x⟩ := attempt_net A (kw i (by omega)) (kw (i+64) (by omega))
      (kw (i+128) (by omega)) (hw i (by omega)) (hw _ (by omega))
    obtain ⟨_,q,y⟩ := ih (h.trans p.sub) (i+192) (by omega)
    have hx : Fits (fun t : S => headCode A (coin t) i) (bits A) :=
      fun _ => raw_lt A _ _ _
    obtain ⟨_,s,v⟩ := less (wc 0) (x.up q) (fun _ => by positivity) hx
    obtain ⟨_,d,z⟩ := mux v ((x.up q).up s) (y.up s) hx (fun _ => batch_lt A _ _ _)
    refine ⟨_,(((p.seq q).seq s).seq d).weaken (by unfold batchCost; rw [Nat.succ_mul]; omega),?_⟩
    convert z using 1
    funext t
    rw [batch]
    split <;> rename_i e
    · symm; apply ite_eq_left; exact decide_eq_true e
    · symm; apply ite_eq_right; exact fun he => e (of_decide_eq_true he)

open ExpLUTSaved.Noise
variable (B : Config)
def cut_net (l : Option ℕ) (kf : Word G f) (hf : Fits f n) :
    Σ H, Plan G H (cutCost n) ×' Word H (fun t => cut l (f t)) := by
  cases l with
  | none => exact ⟨_,Plan.nil.weaken (Nat.zero_le _),kf⟩
  | some a =>
    by_cases h : 2*a+2 < 2^n
    · obtain ⟨_,p,x⟩ := less (wc (2*a+2)) kf (fun _ => h) hf
      obtain ⟨_,r,y⟩ := mux x (wc 0) (kf.up p) (fun _ => by positivity) hf
      refine ⟨_,p.seq r,?_⟩
      convert y using 1
      funext t
      rw [cut]
      split
      · rename_i e; symm; apply ite_eq_left; exact decide_eq_true e
      · rename_i e; symm; apply ite_eq_right; exact fun j => e (of_decide_eq_true j)
    · refine ⟨_,Plan.nil.weaken (Nat.zero_le _),?_⟩
      convert kf using 1
      funext t
      rw [cut]
      exact ite_eq_right (fun e => h (e.trans (hf t)))

def code_net {m : ℕ} {S : Type} {D : Ctx S} {coin : S → List Bool} (h : Bus D m coin)
    (i : ℕ) (hi : B.sigma ≠ 0 → i+db ≤ m) :
    Σ H, Plan D H (unitCost B) ×' Word H (fun t => code B (coin t) i) := by
  by_cases hz : B.sigma = 0
  · simp only [code,ite_eq_left hz]
    exact ⟨_,Plan.nil.weaken (Nat.zero_le _), wc 2⟩
  by_cases hv : 0 < total (params B)
  · obtain ⟨_,p,x⟩ := batch_net (params B) h 128 i (hi hz)
    obtain ⟨_,r,z⟩ := cut_net B.limit x (n := size B) (fun t => batch_lt _ _ _ _)
    simp only [code,ite_eq_right hz,ite_eq_left hv,unitCost]
    exact ⟨_,p.seq r,z⟩
  · simp only [code,ite_eq_right hz,ite_eq_right hv]
    exact ⟨_,Plan.nil.weaken (Nat.zero_le _), wc 0⟩

end Draw

end ExpLUTSaved.Uniform
