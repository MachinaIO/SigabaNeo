import PE.ExpLUT.RunEncDigits
import SigabaNeo.Trusted.Circuit.Cost

/-!
# Streaming the attribute digit matrix in output order

For digit i, unpack one canonical coefficient at offset 1+i in x1.
The bit at K is then the required digit, since Unpack is big-endian.
The inner loop advances both the input and output by one coefficient.
-/

noncomputable section
set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.DigitPlane
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Schoolbook

def unpack (x : RB) : Node :=
  .call ⟨Unpack, Unpack.tm⟩ [1,"K"]
    [⟨x.name, ⟨0, [("r", .mul "C2" "N"), ("j", "N"), ("ci", 1)]⟩⟩]
    [⟨"x1", ⟨1, [("i", 1)]⟩⟩]

def scatter : Node :=
  .copy ⟨"VA", ⟨0, [("j", .mul "C2" "N"), ("r", .mul "K" "N"), ("i", "N"), ("ci", 1)]⟩⟩
    ⟨"x1", ⟨"K", []⟩⟩ 1

def transpose (x : RB) : Node :=
  .loop "j" "C2" (.loop "r" 2 (.loop "i" "K" (.loop "ci" "N" (.seq [unpack x, scatter]))))

variable {D : Dims}

def bits (v : Rg D) (c t : ℕ) := Digits.slice v c (D.K - 1 - t)

theorem meaning (v : Rg D) {c : ℕ} (hc : c < D.N) (cs : List Bool) :
    Unpack.meaning [1,D.K] [word D (coeff v c)] cs =
      [rlist 1 D.K D.K (fun t => scalar D (bits v c t))] := by
  rw [word_eq]
  change [fit (1 * D.K) (bitsToNats (unchunk D.K [(coeff v c).val]))] = _
  rw [Ops.fit_of_length (by simp [bitsToNats, Ops.length_unchunk]), scalar_list (D := D) (bits v c)]
  simp only [unchunk, List.flatMap_singleton, bitsToNats]
  congr 1
  refine List.ext_getElem (by simp) ?_
  intro t ht ht'
  have : Fact (1 < D.q) := ⟨D.one_lt_q⟩
  simp only [Component.bitsBE, List.getElem_map, List.getElem_reverse, List.getElem_range,
    List.length_map, List.length_range, bits, Digits.slice, coeff, dite_eq_left hc,
    coeffs_binaryDigit]
  split <;> simp_all [ZMod.val_one, Nat.mod_eq_of_lt (D.one_lt_q.trans_le D.q_le)]

/-- All writes fit in the first 2K cells. The slot K is in every window. -/
theorem space (D : Dims) (κ : ℕ) : 2 * D.K ≤ RB.x1.len D κ * D.N :=
  Nat.le_mul_of_pos_right _ D.N_pos

def window (w : ℕ → Rg D) (v : Rg D) (c i : ℕ) :=
  pack D (upd (flat D w) (1+i) D.K (bits v c))

theorem read_window (w : ℕ → Rg D) (v : Rg D) (c : ℕ) {i : ℕ} (hi : i < D.K) :
    flat D (window w v c i) D.K = Digits.slice v c i := by
  rw [window, flat_pack, upd, ite_eq_left (by omega), bits,
    show D.K - 1 - (D.K - (1+i)) = i by omega]

theorem write_window (w : ℕ → Rg D) (v : Rg D) (c κ : ℕ) {i : ℕ} (hi : i < D.K) :
    wr (rlist D.N D.K (RB.x1.len D κ) w).toArray (1+i)
      (rlist 1 D.K D.K (fun t => scalar D (bits v c t))) =
    (rlist D.N D.K (RB.x1.len D κ) (window w v c i)).toArray := by
  rw [flatten, flatten, window, flat_pack]
  have h := wr_rlist (N := 1) (o := 1+i) (n := D.K) (L := RB.x1.len D κ * D.N)
    (fun r => scalar D (flat D w r)) (fun t => scalar D (bits v c t))
    (le_trans (by omega) (space D κ))
  rw [Nat.mul_one] at h
  rw [h]
  congr 1
  refine rlist_congr fun r _ => ?_
  simp only [upd]
  split <;> rfl

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable {κ S : ℕ} {H : Handler m} {env : String → ℕ} {s : Store} {σ : RB → ℕ → Rg D}
variable (hH0 : H.coins 0 = pure [])

set_option maxHeartbeats 800000 in
include hH0 in
theorem out_unpack {x : RB} {r j c i : ℕ} (v : Rg D) (hr : Rep D κ s σ)
    (hn : env "N" = D.N) (hk : env "K" = D.K) (hC : env "C2" = C2 D)
    (hrow : env "r" = r) (hcol : env "j" = j) (hci : env "ci" = c) (hd : env "i" = i)
    (hc : c < D.N) (hi : i < D.K) (hsrc : r * C2 D + j < x.len D κ)
    (hv : σ x (r * C2 D + j) = v) :
    Out D κ S H (unpack x) env s (Function.update σ .x1 (window (σ .x1) v c i)) := by
  let a : Index := ⟨0, [("r", .mul "C2" "N"), ("j", "N"), ("ci", 1)]⟩
  let b : Index := ⟨1, [("i", 1)]⟩
  have ha : a.eval κ env = (r*C2 D+j)*D.N+c := by
    simp [a, Index.eval, Size.eval, hrow, hcol, hn, hC, hci]; ring
  have hb : (r*C2 D+j)*D.N+c < x.len D κ * D.N := by
    have := Nat.mul_le_mul_right D.N hsrc
    rw [Nat.succ_mul] at this
    omega
  have hp : pvOf κ env [1,"K"] = [1,D.K] := by simp [pvOf, Size.eval, hk]
  have hz : b.eval κ env = 1+i := by simp [b, Index.eval, Size.eval, hd]
  have hm : ((rlist D.N D.K (x.len D κ) (σ x)).drop (a.eval κ env)).take 1 =
      word D (coeff v c) := by rw [ha, read_word _ hb, flat_at _ _ hc, hv]
  have hcount : (pt "y" "n" "w").count.eval 0 (Unpack.env (pvOf κ env [1,"K"])) = 1 :=
    by rw [hp]; rfl
  have hwidth : (pt "y" "n" "w").width.eval 0 (Unpack.env (pvOf κ env [1,"K"])) = D.K :=
    by rw [hp]; rfl
  have h := run_call_1_1 (explutCircuit S) κ H (op := ⟨Unpack, Unpack.tm⟩) (ps := [1,"K"])
    (s := s) (env := env) (r0 := ⟨x.name,a⟩) (r := ⟨RB.x1.name,b⟩)
    (p0 := pt "y" "n" "w") (Y := fun _ => rlist 1 D.K D.K (fun t => scalar D (bits v c t)))
    rfl rfl (hr x) (by simp only [ha, hcount, size_rb]; exact hb)
    (by simp only [hcount,hwidth,hm]; exact word_lt _)
    rfl (by simp only [hcount,hm]; rw [hp]; exact meaning v hc)
    (hr .x1) (RB.buffer S .x1) (by
      intro cs
      simp only [hz,length_rlistE,size_rb,Nat.mul_one]
      exact le_trans (by omega) (space D κ))
    (by intro cs; simp only [Size.eval,hk]; exact rlist_lt_sf _ _ _ _)
  apply out_of_put hr
  refine h.trans ?_
  have hzero : Unpack.randAt (pvOf κ env [1,"K"]) = 0 := by rw [hp]; rfl
  simp only [hzero, hH0, LawfulFailure.pure_eq, pure_bind, hz, write_window _ _ _ _ hi]

theorem out_scatter {q : ℕ} (hr : Rep D κ s σ) (hk : env "K" = D.K)
    (hd : (⟨0, [("j", .mul "C2" "N"), ("r", .mul "K" "N"), ("i", "N"), ("ci", 1)]⟩ :
      Index).eval κ env = q) (hq : q < RB.VA.len D κ * D.N) :
    Out D κ S H scatter env s
      (Function.update σ .VA (pack D (Function.update (flat D (σ .VA)) q
        (flat D (σ .x1) D.K)))) := by
  have hb : D.K < RB.x1.len D κ * D.N := lt_of_lt_of_le (by have := D.K_pos; omega) (space D κ)
  have hs : (⟨"K", []⟩ : Index).eval κ env = D.K := by simp [Index.eval, Size.eval, hk]
  unfold scatter
  apply out_of_put hr
  rw [run_copy (explutCircuit S) κ H (hr .x1) (by simp only [hs,Size.eval,size_rb]; exact hb)
    (hr .VA) (RB.buffer S .VA) (by simp only [hd,Size.eval,size_rb]; exact hq)
    (by simp only [hs,Size.eval,read_word _ hb,hk]; exact word_lt _)]
  simp only [hs,hd,Size.eval,read_word _ hb,write_word _ hq]
  rfl

/-- The scatter traverses the flat destination in increasing order. -/
def filled (old f : ℕ → Rg D) (n : ℕ) : ℕ → Rg D :=
  pack D fun p => if p < n then flat D (ginvF D f) p else flat D old p

theorem filled_zero (old f : ℕ → Rg D) : filled old f 0 = old := by
  simp [filled]

theorem filled_done (old f : ℕ → Rg D) (L : ℕ) :
    filled old f (L * D.N) = upd old 0 L (ginvF D f) := by
  funext r
  apply Negacyclic.ext
  funext c
  have h : r * D.N + c.val < L * D.N ↔ r < L := by
    constructor
    · intro h
      by_contra! h'
      have := Nat.mul_le_mul_right D.N h'
      omega
    · intro h
      have := Nat.mul_le_mul_right D.N h
      rw [Nat.succ_mul] at this
      omega
  by_cases hr : r < L <;> simp [filled, Schoolbook.pack, h, flat_at _ _ c.isLt, coeff, upd, hr]

theorem filled_step (old f : ℕ → Rg D) (p : ℕ) :
    pack D (Function.update (flat D (filled old f p)) p (flat D (ginvF D f) p)) =
      filled old f (p+1) := by
  unfold filled
  rw [flat_pack]
  congr 1
  funext q
  by_cases h : q = p
  · subst q; simp
  simp only [Function.update_of_ne h, show q < p + 1 ↔ q < p by omega]

def state (σ : RB → ℕ → Rg D) (f : ℕ → Rg D) (n : ℕ) (w : ℕ → Rg D) :=
  Function.update (Function.update σ .x1 w) .VA (filled (σ .VA) f n)

/-- Each loop advances a contiguous interval of VA. The scratch contents may
vary from step to step, and every other buffer is preserved. -/
def Advances (κ S : ℕ) (H : Handler m) (σ : RB → ℕ → Rg D) (f : ℕ → Rg D)
    (env : String → ℕ) (body : Node) (a b : ℕ) : Prop :=
  ∀ s w, Rep D κ s (state σ f a w) → ∃ w', Out D κ S H body env s (state σ f b w')

variable {f : ℕ → Rg D}

theorem advance_loop {name : String} {sz : Size} {body : Node} {n a b : ℕ}
    (p : ℕ → ℕ) (hlen : sz.eval κ env = n) (ha : p 0 = a) (hb : p n = b)
    (step : ∀ i < n, Advances κ S H σ f (bindVar env name i) body (p i) (p (i+1))) :
    Advances κ S H σ f env (.loop name sz body) a b := by
  subst a b
  intro s w hr
  let I := fun i t => ∃ w, Rep D κ t (state σ f (p i) w) ∧
    ∀ x, (∀ b : RB, b.name ≠ x) → t.lookup x = s.lookup x
  have init : I 0 s := ⟨w, hr, fun _ _ => rfl⟩
  have next : ∀ i < sz.eval κ env, ∀ t, I i t →
      ∃ t', Node.run (explutCircuit S) κ H body (bindVar env name i) t = pure t' ∧ I (i+1) t' := by
    intro i hi t ht
    obtain ⟨w, hr, hl⟩ := ht
    obtain ⟨w', t', he, hr', hl'⟩ := step i (hlen ▸ hi) t w hr
    exact ⟨t',he,w',hr',fun x hx => (hl' x hx).trans (hl x hx)⟩
  obtain ⟨t,he,w',hr',hl⟩ := ex_loop init next
  rw [hlen] at hr'
  exact ⟨w',t,he,hr',hl⟩

set_option maxHeartbeats 900000 in
include hH0 in
theorem advance_cell {x : RB} {r j i c : ℕ}
    (hn : env "N" = D.N) (hk : env "K" = D.K) (hC : env "C2" = C2 D)
    (hrow : env "r" = r) (hcol : env "j" = j) (hd : env "i" = i) (hci : env "ci" = c)
    (hr : r < 2) (hj : j < C2 D) (hi : i < D.K) (hc : c < D.N)
    (hb : 2 * C2 D ≤ x.len D κ) (hx : x ≠ .VA) (hx1 : x ≠ .x1)
    (hf : ∀ r < 2 * C2 D, σ x (0 + r) = f r) :
    Advances κ S H σ f env (.seq [unpack x, scatter])
      ((j*C2 D+r*D.K+i)*D.N+c) ((j*C2 D+r*D.K+i)*D.N+(c+1)) := by
  intro s w ht
  have hs : r*C2 D+j < 2*C2 D := by
    have := Nat.mul_le_mul_right (C2 D) hr
    rw [Nat.succ_mul] at this
    omega
  have hv : j*C2 D+r*D.K+i < G4 D := by
    have hu := Nat.mul_le_mul_right (C2 D) hj
    have hw := Nat.mul_le_mul_right D.K hr
    rw [Nat.succ_mul, show C2 D * C2 D = G4 D by unfold C2 G4; ring] at hu
    rw [Nat.succ_mul] at hw
    unfold C2 at hu ⊢
    omega
  let q := (j*C2 D+r*D.K+i)*D.N+c
  have hq : q < RB.VA.len D κ * D.N := by
    have := Nat.mul_le_mul_right D.N hv
    rw [Nat.succ_mul] at this
    simp only [RB.len, q]
    omega
  let v := f (r*C2 D+j)
  have hv' : Digits.slice v c i = flat D (ginvF D f) q := by
    rw [flat_at _ _ hc, ← Digits.offset f j r i hr hi]
    rfl
  refine ⟨window w v c i, ?_⟩
  apply ex_seq
  refine ex_out (out_unpack (x := x) hH0 v ht hn hk hC hrow hcol hci hd hc hi (hs.trans_le hb)
    (by simpa [state,hx,hx1,v] using hf _ hs)) fun a ha hla => ?_
  have ho := out_scatter (S := S) (H := H) ha hk
    (by simp [q, Index.eval, Size.eval, hrow, hcol, hd, hci, hC, hn, hk]; ring) hq
  simp only [state, Function.update_self, Function.update_of_ne (show RB.x1 ≠ RB.VA by decide),
    Function.update_of_ne (show RB.VA ≠ RB.x1 by decide), read_window _ _ _ hi, hv', q,
    filled_step] at ho
  rw [Function.update_comm (show RB.VA ≠ RB.x1 by decide), Function.update_idem,
    Function.update_idem] at ho
  refine ex_out ho fun b hb hlb => ?_
  exact ex_nil ⟨by simpa only [state, ← Nat.add_assoc] using hb,
    fun x hx => (hlb x hx).trans (hla x hx)⟩

set_option maxHeartbeats 1000000 in
include hH0 in
theorem run {x : RB} (f : ℕ → Rg D) (hr : Rep D κ s σ)
    (hn : env "N" = D.N) (hk : env "K" = D.K) (hc : env "C2" = C2 D)
    (hb : 2 * C2 D ≤ x.len D κ) (hx : x ≠ .VA) (hx1 : x ≠ .x1)
    (hf : ∀ r < 2 * C2 D, σ x (0 + r) = f r) :
    ∃ w, Out D κ S H (transpose x) env s
      (Function.update (Function.update σ .x1 w) .VA
        (upd (σ .VA) 0 (C2 D * (2 * D.K)) (ginvF D f))) := by
  suffices h : Advances κ S H σ f env (transpose x) 0 (C2 D * (2 * D.K) * D.N) by
    obtain ⟨w, hw⟩ := h s (σ .x1)
      (by simpa only [state, filled_zero, Function.update_eq_self] using hr)
    exact ⟨w, by simpa only [state, filled_done] using hw⟩
  unfold transpose
  refine advance_loop (n := C2 D) (fun j => j*C2 D*D.N) hc (by simp) rfl ?_
  intro j hj
  refine advance_loop (n := 2) (fun r => (j*C2 D+r*D.K)*D.N) rfl (by simp)
    (by rw [Nat.succ_mul j]) ?_
  intro r hr
  refine advance_loop (n := D.K) (fun i => (j*C2 D+r*D.K+i)*D.N)
    (by simp [Size.eval,bindVar,hk]) (by simp) (by rw [Nat.succ_mul r, Nat.add_assoc]) ?_
  intro i hi
  refine advance_loop (n := D.N) (fun c => (j*C2 D+r*D.K+i)*D.N+c)
    (by simp [Size.eval,bindVar,hn]) (by simp) (by rw [← Nat.add_assoc, Nat.succ_mul]) ?_
  intro c hci
  exact advance_cell hH0 (by simp [bindVar,hn]) (by simp [bindVar,hk]) (by simp [bindVar,hc])
    (by simp [bindVar]) (by simp [bindVar]) (by simp [bindVar]) (by simp [bindVar])
    hr hj hi hci hb hx hx1 hf

/-! ### Local work, including loop glue and the outer κ repetitions -/

set_option maxRecDepth 20000
set_option maxHeartbeats 400000

theorem work_order :
    ((Node.loop "t" .kappa (transpose .Cm)).work explut).order = some ⟨6, 3⟩ := by
  decide +kernel

theorem old_order :
    ((Node.loop "t" .kappa (Digits.transpose .Cm)).work explut).order = some ⟨8, 5⟩ := by
  decide +kernel

theorem work_theta :
    IsTheta ((Node.loop "t" .kappa (transpose .Cm)).work explut).evalK ⟨6, 3⟩ :=
  Size.order_sound work_order

end AdvancedCryptography.ExpLUT.Arch.EncRun.DigitPlane
