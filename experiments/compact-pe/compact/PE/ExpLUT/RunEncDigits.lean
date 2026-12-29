import PE.ExpLUT.RunEncScaleRows
import PE.ExpLUT.RunEncSchoolbook

/-!
# Transpose binary digits one coefficient at a time

The first K cells of x1 are dead after the row correction. Use them for
one scalar decomposition, then scatter it into the K output rings before
advancing to the next coefficient. The remainder of x1 is untouched.
-/

noncomputable section
set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Digits
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Schoolbook

def decode (x : RB) : Node :=
  .call ⟨GDec, GDec.tm⟩ [1,1,"K"]
    [⟨x.name, ⟨0, [("r", .mul "C2" "N"), ("j", "N"), ("ci", 1)]⟩⟩]
    [⟨"x1", ⟨0, []⟩⟩]

def scatter : Node :=
  .copy ⟨"VA", ⟨0, [("j", .mul "C2" "N"), ("r", .mul "K" "N"), ("i", "N"), ("ci", 1)]⟩⟩
    ⟨"x1", ⟨0, [("i", 1)]⟩⟩ 1

def one (x : RB) : Node :=
  .loop "ci" "N" (.seq [decode x, .loop "i" "K" scatter])

def transpose (x : RB) : Node :=
  .loop "j" "C2" (.loop "r" 2 (one x))

variable {D : Dims}

theorem offset (f : ℕ → Rg D) (j r i : ℕ) (hr : r < 2) (hi : i < D.K) :
    binaryDigit (f (r * C2 D + j)) i = ginvF D f (j * C2 D + r * D.K + i) := by
  have hk := D.K_pos
  have h : r * D.K + i < 2 * D.K := by
    have := Nat.mul_le_mul_right D.K hr
    rw [Nat.succ_mul] at this
    omega
  have hm : (j * C2 D + r * D.K + i) % D.K = i := by
    rw [show j * C2 D + r * D.K + i = i + D.K * (j * 2 + r) by unfold C2; ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  unfold ginvF
  rw [hm, show j * C2 D + r * D.K + i = r * D.K + i + 2 * D.K * j by unfold C2; ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h,
    Nat.add_comm (r * D.K) i, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hi,
    zero_add, zero_add]

def slice (v : Rg D) (c i : ℕ) := coeff (binaryDigit v i) c

theorem meaning (v : Rg D) {c : ℕ} (hc : c < D.N) (cs : List Bool) :
    GDec.meaning [1,1,D.K] [word D (coeff v c)] cs =
      [rlist 1 D.K D.K (fun i => scalar D (slice v c i))] := by
  show [rlist 1 D.K (1 * D.K) fun i => binaryDigit
      (relems 1 D.K (word D (coeff v c)) (i / D.K)) (i % D.K)] = _
  rw [Nat.one_mul]
  refine congrArg (fun l => [l]) (rlist_congr fun i hi => ?_)
  rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, word, read_scalar]
  apply Negacyclic.ext
  funext k
  simp only [slice, coeff, dite_eq_left hc, coeffs_binaryDigit, scalar, Negacyclic.coeffs_algebraMap]
  simp

theorem space (D : Dims) (κ : ℕ) : D.K ≤ RB.x1.len D κ * D.N := by
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ D.N_pos)
  simp only [RB.len, C2]
  omega

def scratch (w : ℕ → Rg D) (v : Rg D) (c : ℕ) :=
  pack D (upd (flat D w) 0 D.K (slice v c))

theorem write_scratch (w : ℕ → Rg D) (v : Rg D) (c κ : ℕ) :
    wr (rlist D.N D.K (RB.x1.len D κ) w).toArray 0
      (rlist 1 D.K D.K (fun i => scalar D (slice v c i))) =
    (rlist D.N D.K (RB.x1.len D κ) (scratch w v c)).toArray := by
  rw [flatten, flatten, scratch, flat_pack]
  have h := wr_rlist (N := 1) (o := 0) (n := D.K) (L := RB.x1.len D κ * D.N)
    (fun r => scalar D (flat D w r)) (fun i => scalar D (slice v c i)) (by simpa using space D κ)
  rw [Nat.zero_mul] at h
  rw [h]
  congr 1
  refine rlist_congr fun r _ => ?_
  by_cases h : r < D.K <;> simp [upd,h]

/-- In the block starting at p, coefficients below c are complete.
At coefficient c the first i digits have been copied. -/
def panel (old : ℕ → Rg D) (p : ℕ) (v : Rg D) (c i : ℕ) (r : ℕ) : Rg D :=
  Negacyclic.ofCoeffs fun k =>
    if p ≤ r ∧ r < p + D.K ∧ (k.val < c ∨ k.val = c ∧ r < p + i)
    then slice v k.val (r - p) else (old r).coeffs k

theorem panel_start (old : ℕ → Rg D) (p : ℕ) (v : Rg D) :
    panel old p v 0 0 = old := by
  funext r
  apply Negacyclic.ext
  funext k
  rw [panel, Negacyclic.coeffs_ofCoeffs, ite_eq_right (by omega)]

theorem panel_next (old : ℕ → Rg D) (p : ℕ) (v : Rg D) (c : ℕ) :
    panel old p v c D.K = panel old p v (c+1) 0 := by
  funext r
  apply Negacyclic.ext
  funext k
  simp only [panel, Negacyclic.coeffs_ofCoeffs]
  split_ifs <;> first | rfl | omega

theorem panel_done (old : ℕ → Rg D) (p : ℕ) (v : Rg D) :
    panel old p v D.N 0 = upd old p D.K (fun i => binaryDigit v i) := by
  funext r
  apply Negacyclic.ext
  funext k
  simp only [panel, Negacyclic.coeffs_ofCoeffs, k.isLt, true_or, and_true, upd, slice,
    coeff, dite_true]
  split <;> rfl

theorem panel_step (old : ℕ → Rg D) (p : ℕ) (v : Rg D) {c i : ℕ}
    (hc : c < D.N) (hi : i < D.K) :
    pack D (Function.update (flat D (panel old p v c i)) ((p+i)*D.N+c) (slice v c i)) =
      panel old p v c (i+1) := by
  funext r
  apply Negacyclic.ext
  funext k
  rw [Schoolbook.pack, Negacyclic.coeffs_ofCoeffs]
  by_cases h : r = p+i ∧ k.val = c
  · obtain ⟨rfl, rfl⟩ := h
    rw [Function.update_self, panel, Negacyclic.coeffs_ofCoeffs, ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  · have hne : r * D.N + k.val ≠ (p+i)*D.N+c := by
      intro he
      have ha := congrArg (· / D.N) he
      simp only [Nat.add_comm (_ * D.N), Nat.add_mul_div_right _ _ D.N_pos,
        Nat.div_eq_of_lt hc, Nat.div_eq_of_lt k.isLt, Nat.zero_add] at ha
      rw [ha] at he
      exact h ⟨ha, Nat.add_left_cancel he⟩
    rw [Function.update_of_ne hne, flat_at _ _ k.isLt, coeff, dite_eq_left k.isLt]
    simp only [panel, Negacyclic.coeffs_ofCoeffs]
    split_ifs <;> first | rfl | omega

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable {κ S : ℕ} {H : Handler m} {env : String → ℕ} {s : Store} {σ : RB → ℕ → Rg D}
variable (hH0 : H.coins 0 = pure [])

set_option maxHeartbeats 800000 in
include hH0 in
theorem out_decode {x : RB} {r j c : ℕ} (v : Rg D) (hr : Rep D κ s σ)
    (hn : env "N" = D.N) (hk : env "K" = D.K) (hC : env "C2" = C2 D)
    (hrow : env "r" = r) (hcol : env "j" = j) (hci : env "ci" = c)
    (hc : c < D.N) (hsrc : r * C2 D + j + 1 ≤ x.len D κ) (hv : σ x (r * C2 D + j) = v) :
    Out D κ S H (decode x) env s (Function.update σ .x1 (scratch (σ .x1) v c)) := by
  let a : Index := ⟨0, [("r", .mul "C2" "N"), ("j", "N"), ("ci", 1)]⟩
  have ha : a.eval κ env = (r*C2 D+j)*D.N+c := by
    simp [a, Index.eval, Size.eval, hrow, hcol, hn, hC, hci]; ring
  have hb : (r*C2 D+j)*D.N+c < x.len D κ * D.N := by
    have := Nat.mul_le_mul_right D.N hsrc
    rw [Nat.succ_mul] at this
    omega
  have hp : pvOf κ env [1,1,"K"] = [1,1,D.K] := by simp [pvOf, Size.eval, hk]
  have hz : (⟨0,[]⟩ : Index).eval κ env = 0 := rfl
  have hm : ((rlist D.N D.K (x.len D κ) (σ x)).drop (a.eval κ env)).take 1 =
      word D (coeff v c) := by rw [ha, read_word _ hb, flat_at _ _ hc, hv]
  have hcount : (pt "y" (.mul "n" "N") "K").count.eval 0 (GDec.env (pvOf κ env [1,1,"K"])) = 1 :=
    by rw [hp]; rfl
  have hwidth : (pt "y" (.mul "n" "N") "K").width.eval 0 (GDec.env (pvOf κ env [1,1,"K"])) = D.K :=
    by rw [hp]; rfl
  have h := run_call_1_1 (explutCircuit S) κ H (op := ⟨GDec, GDec.tm⟩) (ps := [1,1,"K"])
    (s := s) (env := env) (r0 := ⟨x.name,a⟩) (r := ⟨RB.x1.name,⟨0,[]⟩⟩)
    (p0 := pt "y" (.mul "n" "N") "K") (Y := fun _ => rlist 1 D.K D.K (fun i => scalar D (slice v c i)))
    rfl rfl (hr x) (by simp only [ha, hcount, size_rb]; exact hb)
    (by simp only [hcount,hwidth,hm]; exact word_lt _)
    rfl (by simp only [hcount,hm]; rw [hp]; exact meaning v hc)
    (hr .x1) (RB.buffer S .x1) (by intro cs; simp only [hz,length_rlistE,size_rb,Nat.zero_add,Nat.mul_one]; exact space D κ)
    (by intro cs; simp only [Size.eval,hk]; exact rlist_lt_sf _ _ _ _)
  apply out_of_put hr
  refine h.trans ?_
  have hzero : GDec.randAt (pvOf κ env [1,1,"K"]) = 0 := by rw [hp]; rfl
  simp only [hzero, hH0, LawfulFailure.pure_eq, pure_bind, hz, write_scratch]

theorem out_scatter {src dst : Index} {i q : ℕ} (hr : Rep D κ s σ)
    (hk : env "K" = D.K) (hs : src.eval κ env = i) (hi : i < D.K)
    (hd : dst.eval κ env = q) (hq : q < RB.VA.len D κ * D.N) :
    Out D κ S H (.copy ⟨RB.VA.name,dst⟩ ⟨RB.x1.name,src⟩ 1) env s
      (Function.update σ .VA (pack D (Function.update (flat D (σ .VA)) q
        (flat D (σ .x1) i)))) := by
  have hb := hi.trans_le (space D κ)
  have h := run_copy (explutCircuit S) κ H (s := s) (env := env)
    (d := ⟨RB.VA.name,dst⟩) (src := ⟨RB.x1.name,src⟩) (c := 1)
    (hr .x1) (by simp only [hs,Size.eval,size_rb]; exact hb)
    (hr .VA) (RB.buffer S .VA) (by simp only [hd,Size.eval,size_rb]; exact hq)
    (by simp only [hs,Size.eval,read_word _ hb,hk]; exact word_lt _)
  apply out_of_put hr
  rw [h]
  simp only [hs,hd,Size.eval,read_word _ hb,write_word _ hq]

set_option maxHeartbeats 800000 in
theorem scatter_loop {r j c : ℕ} (old : ℕ → Rg D) (v : Rg D)
    (hr : Rep D κ s (Function.update σ .VA (panel old (j*C2 D+r*D.K) v c 0)))
    (hn : env "N" = D.N) (hk : env "K" = D.K) (hC : env "C2" = C2 D)
    (hrow : env "r" = r) (hcol : env "j" = j) (hci : env "ci" = c)
    (hc : c < D.N) (hdst : j*C2 D+r*D.K+D.K ≤ G4 D)
    (hs : ∀ i < D.K, flat D (σ .x1) i = slice v c i) :
    Out D κ S H (.loop "i" "K" scatter) env s
      (Function.update σ .VA (panel old (j*C2 D+r*D.K) v (c+1) 0)) := by
  let p := j*C2 D+r*D.K
  let I := fun i t => Rep D κ t (Function.update σ .VA (panel old p v c i)) ∧
    ∀ a, (∀ b : RB, b.name ≠ a) → t.lookup a = s.lookup a
  have init : I 0 s := ⟨hr, fun _ _ => rfl⟩
  have hK : ("K" : Size).eval κ env = D.K := hk
  suffices step : ∀ i < ("K" : Size).eval κ env, ∀ t, I i t →
      ∃ b, Node.run (explutCircuit S) κ H scatter (bindVar env "i" i) t =
        pure b ∧ I (i+1) b by
    obtain ⟨t,ht,hr',hl⟩ := ex_loop init step
    rw [hK, panel_next] at hr'
    exact ⟨t,ht,hr',hl⟩
  intro i hi t ht
  rw [hK] at hi
  have hq : (p+i)*D.N+c < RB.VA.len D κ * D.N := by
    have h := Nat.mul_le_mul_right D.N (show p+i+1 ≤ G4 D by unfold p; omega)
    rw [Nat.succ_mul] at h
    simp only [RB.len]
    omega
  have ho := out_scatter (S := S) (H := H) (env := bindVar env "i" i)
    (src := ⟨0, [("i", 1)]⟩)
    (dst := ⟨0, [("j", .mul "C2" "N"), ("r", .mul "K" "N"), ("i", "N"), ("ci", 1)]⟩)
    ht.1 (by simp [bindVar,hk]) (by simp [Index.eval,Size.eval,bindVar]) hi
    (by simp [p, Index.eval, Size.eval, bindVar, hrow, hcol, hci, hn, hk, hC]; ring) hq
  rw [Function.update_self, Function.update_of_ne (show RB.x1 ≠ RB.VA by decide),
    hs i hi, panel_step old p v hc hi, Function.update_idem] at ho
  obtain ⟨b,hb,hrb,hl⟩ := ho
  exact ⟨b,hb,hrb,fun a h => (hl a h).trans (ht.2 a h)⟩

set_option maxHeartbeats 1000000 in
include hH0 in
theorem emit {x : RB} (v : Rg D) (hr : Rep D κ s σ)
    (hn : env "N" = D.N) (hk : env "K" = D.K) (hC : env "C2" = C2 D)
    {r j : ℕ} (hrow : env "r" = r) (hcol : env "j" = j)
    (hsrc : r * C2 D + j + 1 ≤ x.len D κ) (hdst : j * C2 D + r * D.K + D.K ≤ G4 D)
    (hx : x ≠ .VA) (hx1 : x ≠ .x1) (hv : σ x (r * C2 D + j) = v) :
    ∃ w, Out D κ S H (one x) env s (Function.update (Function.update σ .x1 w) .VA
      (upd (σ .VA) (j * C2 D + r * D.K) D.K (fun i => binaryDigit v i))) := by
  let p := j*C2 D+r*D.K
  let state := fun c w => Function.update (Function.update σ .x1 w) .VA (panel (σ .VA) p v c 0)
  let I := fun c t => ∃ w, Rep D κ t (state c w) ∧
    ∀ a, (∀ b : RB, b.name ≠ a) → t.lookup a = s.lookup a
  have init : I 0 s := by
    exact ⟨σ .x1, by simpa only [state, panel_start, Function.update_eq_self] using hr,
      fun _ _ => rfl⟩
  have hN : ("N" : Size).eval κ env = D.N := hn
  suffices step : ∀ c < ("N" : Size).eval κ env, ∀ t, I c t →
      ∃ b, Node.run (explutCircuit S) κ H (.seq [decode x, .loop "i" "K" scatter])
        (bindVar env "ci" c) t = pure b ∧ I (c+1) b by
    obtain ⟨t,ht,w,hr',hl⟩ := ex_loop init step
    unfold state at hr'
    rw [hN, panel_done] at hr'
    exact ⟨w,t,ht,hr',hl⟩
  intro c hc t ht
  rw [hN] at hc
  obtain ⟨w,ht,hlt⟩ := ht
  let e := bindVar env "ci" c
  have hn' : e "N" = D.N := by simp [e,bindVar,hn]
  have hk' : e "K" = D.K := by simp [e,bindVar,hk]
  have hC' : e "C2" = C2 D := by simp [e,bindVar,hC]
  have hr' : e "r" = r := by simp [e,bindVar,hrow]
  have hj' : e "j" = j := by simp [e,bindVar,hcol]
  have hci : e "ci" = c := by simp [e,bindVar]
  apply ex_seq
  refine ex_out (out_decode (x := x) hH0 v ht hn' hk' hC' hr' hj' hci hc hsrc
    (by simp [state,hx,hx1,hv])) fun a ha hla => ?_
  have ha' : Rep D κ a (state c (scratch w v c)) := by
    unfold state at ha ⊢
    rw [Function.update_of_ne (show RB.x1 ≠ RB.VA by decide), Function.update_self,
      Function.update_comm (show RB.VA ≠ RB.x1 by decide), Function.update_idem] at ha
    exact ha
  refine ex_out (scatter_loop (σ := Function.update σ .x1 (scratch w v c)) (σ .VA) v
    ha' hn' hk' hC' hr' hj' hci hc hdst ?_) fun b hb hlb => ?_
  · intro i hi
    simp [scratch, upd, hi]
  exact ex_nil ⟨scratch w v c, hb, fun x h => (hlb x h).trans ((hla x h).trans (hlt x h))⟩

set_option maxHeartbeats 1100000 in
include hH0 in
theorem run {x : RB} (f : ℕ → Rg D) (hr : Rep D κ s σ)
    (hn : env "N" = D.N) (hk : env "K" = D.K) (hc : env "C2" = C2 D)
    (hb : 2 * C2 D ≤ x.len D κ) (hx : x ≠ .VA) (hx1 : x ≠ .x1)
    (hf : ∀ r < 2 * C2 D, σ x (0 + r) = f r) :
    ∃ w, Out D κ S H (transpose x) env s
      (Function.update (Function.update σ .x1 w) .VA (upd (σ .VA) 0 (C2 D * (2 * D.K)) (ginvF D f))) := by
  let state := fun n w => Function.update (Function.update σ .x1 w) .VA (upd (σ .VA) 0 n (ginvF D f))
  let I := fun n t => ∃ w, Rep D κ t (state n w) ∧
    ∀ a, (∀ b : RB, b.name ≠ a) → t.lookup a = s.lookup a
  have hi : I (0 * C2 D) s := by
    have he : upd (σ .VA) 0 (0 * C2 D) (ginvF D f) = σ .VA := by funext r; simp [upd]
    exact ⟨σ .x1, by simpa only [state, he, Function.update_eq_self] using hr, fun _ _ => rfl⟩
  have hC : ("C2" : Size).eval κ env = C2 D := hc
  suffices hrow : ∀ j < ("C2" : Size).eval κ env, ∀ t, I (j * C2 D) t →
      ∃ t', Node.run (explutCircuit S) κ H (.loop "r" 2 (one x)) (bindVar env "j" j) t =
        pure t' ∧ I ((j + 1) * C2 D) t' by
    obtain ⟨t, ht, w, hrep, hl⟩ := ex_loop (I := fun j => I (j * C2 D)) hi hrow
    rw [hC] at hrep
    exact ⟨w, t, ht, hrep, hl⟩
  intro j hj t ht
  rw [hC] at hj
  let e := bindVar env "j" j
  suffices step : ∀ r < (2 : Size).eval κ e, ∀ a, I (j * C2 D + r * D.K) a →
      ∃ b, Node.run (explutCircuit S) κ H (one x) (bindVar e "r" r) a =
        pure b ∧ I (j * C2 D + (r+1)*D.K) b by
    have hz : I (j * C2 D + 0 * D.K) t := by simpa
    obtain ⟨b, hb, hi'⟩ := ex_loop (I := fun r => I (j * C2 D + r * D.K)) hz step
    rw [Nat.succ_mul]
    exact ⟨b, hb, hi'⟩
  intro r hr' a ha
  change r < 2 at hr'
  have hs : r * C2 D + j < 2 * C2 D := by
    have := Nat.mul_le_mul_right (C2 D) hr'
    rw [Nat.succ_mul] at this
    omega
  have hd : j * C2 D + r * D.K + D.K ≤ G4 D := by
    have hu := Nat.mul_le_mul_right (C2 D) hj
    have hv := Nat.mul_le_mul_right D.K hr'
    rw [Nat.succ_mul, show C2 D * C2 D = G4 D by unfold C2 G4; ring] at hu
    rw [Nat.succ_mul] at hv
    change _ ≤ 2 * D.K at hv
    unfold C2 at hu ⊢
    omega
  obtain ⟨w,ha,hla⟩ := ha
  obtain ⟨w',b,hb,hrb,hl⟩ := emit (S := S) (env := bindVar e "r" r) (x := x)
    (j := j) (r := r) hH0 (f (r*C2 D+j)) ha
    (by simp [e,bindVar,hn]) (by simp [e,bindVar,hk]) (by simp [e,bindVar,hc])
    (by simp [bindVar]) (by simp [e,bindVar]) (hs.trans_le hb) hd hx hx1
    (by simpa [state,hx,hx1] using hf _ hs)
  refine ⟨b,hb,w',?_, fun a' hz => (hl a' hz).trans (hla a' hz)⟩
  simp only [state, Function.update_self] at hrb
  rw [Function.update_comm (show RB.VA ≠ RB.x1 by decide), Function.update_idem,
    Function.update_idem] at hrb
  rw [ScaleRows.append_write _ _ _ _ _ (fun i hi => offset f j r i hr' hi)] at hrb
  rw [Nat.succ_mul, ← Nat.add_assoc]
  exact hrb

end AdvancedCryptography.ExpLUT.Arch.EncRun.Digits
