import PE.ExpLUT.Impl.WideDigit
import PE.ExpLUT.WideParams
import PE.ExpLUT.RunShortDot
import PE.ExpLUT.RunShortDotSafe

/-!
# Transposed wide gadget inverse

C2 is the input column count n. E is the digit width h and tau is the
number of digits per coefficient. N and K retain their ring meanings.
Scan the two input rows separately to charge the stride n*N only twice.
Each call writes directly to the transposed destination.
-/

noncomputable section
set_option linter.overlappingInstances false
set_option maxRecDepth 10000

namespace AdvancedCryptography.ExpLUT.Arch.WideInverse
open SigabaNeo SigabaNeo.Circuit Cslib ShortDot

def src (x : String) : Ref :=
  ⟨x, ⟨0, [("wr", .mul "C2" "N"), ("wj", "N"), ("wc", 1)]⟩⟩

def dst (z : String) : Ref :=
  ⟨z, ⟨0, [("wj", .mul (.mul 2 "tau") "N"), ("wr", .mul "tau" "N"),
    ("wi", "N"), ("wc", 1)]⟩⟩

def cell (x z : String) : Node :=
  .call ⟨WideDigit, WideDigit.tm⟩ ["K","E","wi"] [src x] [dst z]

def inverse (x z : String) : Node :=
  .loop "wr" 2 (.loop "wj" "C2" (.loop "wi" "tau" (.loop "wc" "N" (cell x z))))

def nodes (x z : String) : List Node := [inverse x z]

def pos (τ r j i : ℕ) := j * (2 * τ) + (r * τ + i)

theorem block_lt {j n N c : ℕ} (hj : j < n) (hc : c < N) : j*N+c < n*N := by
  have := Nat.mul_le_mul_right N hj
  rw [Nat.succ_mul] at this
  omega

theorem split_index {j N c : ℕ} (hc : c < N) :
    (j*N+c) / N = j ∧ (j*N+c) % N = c := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc,
    Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  exact ⟨rfl,rfl⟩

variable {n N K h τ r j i c : ℕ}

theorem pos_lt (hr : r < 2) (hj : j < n) (hi : i < τ) :
    pos τ r j i < n * (2 * τ) :=
  block_lt hj (block_lt hr hi)

/-- Ring function in the original GInvT layout, with tau columns per row. -/
def output [NeZero (modQ K)] (n h τ : ℕ) (f : ℕ → RR N K) (q : ℕ) : RR N K :=
  Wide.window h (f (q % (2*τ) / τ * n + q / (2*τ))) (q % τ)

theorem output_pos [NeZero (modQ K)] (f : ℕ → RR N K) (hr : r < 2) (hi : i < τ) :
    output n h τ f (pos τ r j i) = Wide.window h (f (r*n+j)) i := by
  have hq := split_index (j := j) (block_lt hr hi)
  have hm : pos τ r j i % τ = i := by
    rw [show pos τ r j i = (j*2+r)*τ+i by unfold pos; ring]
    exact (split_index hi).2
  rw [output, hm, pos, hq.1, hq.2, (split_index hi).1]

theorem window_val [NeZero (modQ K)] (a : RR N K) (h i : ℕ) (c : Fin N) :
    ((Wide.window h a i).coeffs c).val = WideDigitTM.value K h i (a.coeffs c).val := by
  rw [Wide.window, Negacyclic.coeffs_ofCoeffs]
  exact (WideDigitTM.residue h i (a.coeffs c)).symm

def localEnv (e : String → ℕ) (r j i c : ℕ) :=
  bindVar (bindVar (bindVar (bindVar e "wr" r) "wj" j) "wi" i) "wc" c

variable {impl : Implementation} {κ : ℕ} {e : String → ℕ} {x z : String}

theorem offsets (κ : ℕ) (e : String → ℕ) (x z : String) (r j i c : ℕ) :
    (src x).idx.eval κ (localEnv e r j i c) = (r*e "C2"+j)*e "N"+c ∧
    (dst z).idx.eval κ (localEnv e r j i c) = pos (e "tau") r j i * e "N"+c := by
  simp [src, dst, Index.eval, Size.eval, localEnv, bindVar, pos]
  constructor <;> ring

theorem shape (hh : h ≤ K) (i : ℕ) : OutShape WideDigit [K,h,i] := by
  refine outShape_one _ _ (pt "d" 1 "K") rfl
    (fun xs _ => [WideDigitTM.value K h i ((port xs 0).getD 0 0)]) (fun _ _ => rfl)
    (fun _ _ => rfl) ?_
  intro xs cs y hy
  rw [List.mem_singleton] at hy
  subst y
  exact (WideDigitTM.value_lt _ _ _ _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hh)

theorem buffer_at {a : String} {b : Buffer} (hb : impl.buffer? a = some b)
    (hr : NoBufVar impl "wr") (hj : NoBufVar impl "wj")
    (hi : NoBufVar impl "wi") (hc : NoBufVar impl "wc") :
    b.length.eval κ (localEnv e r j i c) = b.length.eval κ e ∧
    b.width.eval κ (localEnv e r j i c) = b.width.eval κ e := by
  unfold localEnv
  rw [(eval_bind_buf hc hb _ _).1, (eval_bind_buf hc hb _ _).2,
    (eval_bind_buf hi hb _ _).1, (eval_bind_buf hi hb _ _).2,
    (eval_bind_buf hj hb _ _).1, (eval_bind_buf hj hb _ _).2,
    (eval_bind_buf hr hb _ _).1, (eval_bind_buf hr hb _ _).2]
  exact ⟨rfl,rfl⟩

theorem safe (hr : NoBufVar impl "wr") (hj : NoBufVar impl "wj")
    (hi : NoBufVar impl "wi") (hc : NoBufVar impl "wc") (hh : e "E" ≤ e "K")
    (hx : BufOK (fun b => 2 * e "C2" * e "N" ≤ b.length.eval κ e ∧
      b.width.eval κ e ≤ e "K") (impl.buffer? x))
    (hz : BufOK (fun b => e "C2" * (2 * e "tau") * e "N" ≤ b.length.eval κ e ∧
      e "K" ≤ b.width.eval κ e) (impl.buffer? z)) :
    Safe impl κ (inverse x z) e := by
  refine ⟨hr, fun r ar => ⟨hj, fun j aj => ⟨hi, fun i ai => ⟨hc, fun c ac => ?_⟩⟩⟩⟩
  change r < 2 at ar
  change j < e "C2" at aj
  change i < e "tau" at ai
  change c < e "N" at ac
  have hp : (["K","E","wi"] : List Size).map (·.eval κ (localEnv e r j i c)) =
      [e "K",e "E",i] := rfl
  change Safe impl κ (cell x z) (localEnv e r j i c)
  rw [cell, Safe, hp]
  refine ⟨rfl, rfl, ?_, fun _ => rfl, shape hh i, ?_⟩
  · intro q hq
    change q ∈ [(pt "x" 1 "K",src x)] at hq
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨b,hb,hl,hw⟩ := (bufOK_iff _ _).mp hx
    refine (bufOK_iff _ _).mpr ⟨b,hb,?_⟩
    have he := buffer_at (κ := κ) (e := e) (r := r) (j := j) (i := i) (c := c) hb hr hj hi hc
    rw [he.1, he.2]
    refine ⟨?_, hw⟩
    change (src x).idx.eval κ (localEnv e r j i c) + 1 ≤ _
    rw [(offsets κ e x z r j i c).1]
    exact (block_lt (block_lt ar aj) ac).trans_le hl
  · intro q hq
    change q ∈ [(pt "d" 1 "K",dst z)] at hq
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨b,hb,hl,hw⟩ := (bufOK_iff _ _).mp hz
    refine (bufOK_iff _ _).mpr ⟨b,hb,?_⟩
    have he := buffer_at (κ := κ) (e := e) (r := r) (j := j) (i := i) (c := c) hb hr hj hi hc
    rw [he.1, he.2]
    refine ⟨?_, hw⟩
    change (dst z).idx.eval κ (localEnv e r j i c) + 1 ≤ _
    rw [(offsets κ e x z r j i c).2]
    exact (block_lt (pos_lt ar aj ai) ac).trans_le hl

/-- The traversal order and the output order differ by a transposition. -/
def ord (n τ N r j i c : ℕ) := ((r*n+j)*τ+i)*N+c

theorem unpack_eq {a b x y m : ℕ} (hx : x < m) (hy : y < m)
    (hxy : a*m+x = b*m+y) : a = b ∧ x = y := by
  have ha := (split_index (j := a) hx).1
  rw [hxy, (split_index hy).1] at ha
  subst b
  exact ⟨rfl,Nat.add_left_cancel hxy⟩

theorem same_ord {r' j' i' c' : ℕ} (hj : j < n) (hj' : j' < n)
    (hi : i < τ) (hi' : i' < τ) (hc : c < N) (hc' : c' < N)
    (he : ord n τ N r j i c = ord n τ N r' j' i' c') :
    r = r' ∧ j = j' ∧ i = i' ∧ c = c' := by
  obtain ⟨h1,hc₁⟩ := unpack_eq hc hc' he
  obtain ⟨h2,hi₁⟩ := unpack_eq hi hi' h1
  obtain ⟨hr₁,hj₁⟩ := unpack_eq hj hj' h2
  exact ⟨hr₁,hj₁,hi₁,hc₁⟩

theorem same_dst {r' j' i' c' : ℕ} (hr : r < 2) (hr' : r' < 2)
    (hi : i < τ) (hi' : i' < τ) (hc : c < N) (hc' : c' < N)
    (he : pos τ r j i * N + c = pos τ r' j' i' * N + c') :
    r = r' ∧ j = j' ∧ i = i' ∧ c = c' := by
  obtain ⟨h1,hc₁⟩ := unpack_eq hc hc' he
  obtain ⟨hj₁,h2⟩ := unpack_eq (block_lt hr hi) (block_lt hr' hi') h1
  obtain ⟨hr₁,hi₁⟩ := unpack_eq hi hi' h2
  exact ⟨hr₁,hj₁,hi₁,hc₁⟩

/-- All words visited so far, plus a frame condition on the unused suffix. -/
structure Written (s : Store) (x z : String) (n τ N K h k : ℕ) (t : Store) : Prop where
  keep : ∀ b, b ≠ z → t.lookup b = s.lookup b
  tail : ∀ p, n * (2*τ) * N ≤ p → wv t z p = wv s z p
  words : ∀ r < 2, ∀ j < n, ∀ i < τ, ∀ c < N, ord n τ N r j i c < k →
    wv t z (pos τ r j i * N + c) = WideDigitTM.value K h i (wv s x ((r*n+j)*N+c))

theorem advance {s t u : Store} (hr : r < 2) (hj : j < n) (hi : i < τ) (hc : c < N)
    (ht : Written s x z n τ N K h (ord n τ N r j i c) t)
    (keep : ∀ b, b ≠ z → u.lookup b = t.lookup b)
    (hu : ∀ p, wv u z p = if p = pos τ r j i * N + c then
      WideDigitTM.value K h i (wv s x ((r*n+j)*N+c)) else wv t z p) :
    Written s x z n τ N K h (ord n τ N r j i c + 1) u := by
  refine ⟨fun b hb => (keep b hb).trans (ht.keep b hb), ?_, ?_⟩
  · intro p hp
    have := block_lt (pos_lt hr hj hi) hc
    rw [hu, ite_eq_right (by omega), ht.tail p hp]
  · intro r' ar j' aj i' ai c' ac hlt
    rw [hu]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | he
    · have hne : pos τ r' j' i' * N + c' ≠ pos τ r j i * N + c := by
        intro eq
        obtain ⟨rfl,rfl,rfl,rfl⟩ := same_dst ar hr ai hi ac hc eq
        exact (Nat.lt_irrefl _) hlt'
      rw [ite_eq_right hne]
      exact ht.words r' ar j' aj i' ai c' ac hlt'
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := same_ord aj hj ai hi ac hc he
      rw [ite_eq_left rfl]

section Execution
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (coins : ∀ a, NF.P (H.coins a))
variable {s : Store}

/-- Lift a loop invariant over the binding and unbinding of the counter. -/
theorem blocks {v : String} {d : Size} {b : Node} {limit : ℕ}
    (hsafe : Safe impl κ (.loop v d b) e) (hd : d.eval κ e = limit)
    (I : ℕ → Store → Prop) (base : ℕ) (hs : Fits impl κ e s) (init : I base s)
    (step : ∀ k < limit, ∀ t, Safe impl κ b (bindVar e v k) →
      Fits impl κ (bindVar e v k) t → I (base+k) t →
      Good NF (fun u => Fits impl κ (bindVar e v k) u ∧ I (base+(k+1)) u)
        (Node.run impl κ H b (bindVar e v k) t)) :
    Good NF (fun u => Fits impl κ e u ∧ I (base+limit) u)
      (Node.run impl κ H (.loop v d b) e s) := by
  obtain ⟨hv,body⟩ := hsafe
  subst limit
  refine good_loop impl κ H NF (fun k t => Fits impl κ e t ∧ I (base+k) t) ?_ ⟨hs,init⟩
  rintro k hk t ⟨ht,ht'⟩
  exact good_mono NF (fun u hu => ⟨(fits_bindVar impl κ k hv u).mp hu.1, hu.2⟩)
    (step k hk t (body k hk) ((fits_bindVar impl κ k hv t).mpr ht) ht')

include coins in
theorem run_cell {t : Store} (hxz : x ≠ z)
    (hr : r < 2) (hj : j < e "C2") (hi : i < e "tau") (hc : c < e "N")
    (hsafe : Safe impl κ (cell x z) (localEnv e r j i c))
    (ht : Fits impl κ (localEnv e r j i c) t)
    (prev : Written s x z (e "C2") (e "tau") (e "N") (e "K") (e "E")
      (ord (e "C2") (e "tau") (e "N") r j i c) t) :
    Good NF (fun u => Fits impl κ (localEnv e r j i c) u ∧
      Written s x z (e "C2") (e "tau") (e "N") (e "K") (e "E")
        (ord (e "C2") (e "tau") (e "N") r j i c + 1) u)
      (Node.run impl κ H (cell x z) (localEnv e r j i c) t) := by
  let v := WideDigitTM.value (e "K") (e "E") i (wv s x ((r*e "C2"+j)*e "N"+c))
  have ⟨ha,hb⟩ := offsets κ e x z r j i c
  unfold cell at hsafe ⊢
  have ho := hsafe
  obtain ⟨-, -, -, -, -, out⟩ := ho
  obtain ⟨B,hB,hl,-⟩ := (bufOK_iff _ _).mp
    (out (pt "d" 1 "K",dst z) (List.mem_singleton.mpr rfl))
  obtain ⟨a,hza,hsz,-⟩ := ht z B hB
  have hfit : (dst z).idx.eval κ (localEnv e r j i c) + [v].length ≤ a.size := by
    rw [hsz]; exact hl
  refine good_mono NF ?_ (call1_vals impl κ H NF coins hsafe ht (Y := [v]) fun cs => ?_)
  · rintro u ⟨huf,keep,hw⟩
    refine ⟨huf,advance hr hj hi hc prev keep ?_⟩
    intro p
    have hwrite : u.lookup z = some (wr a ((dst z).idx.eval κ (localEnv e r j i c)) [v]) :=
      hw a hza
    change wv u z p = if p = pos (e "tau") r j i * e "N" + c then v else wv t z p
    rw [wv, hwrite, Option.getD_some, getD_wr _ _ _ hfit, hb, wv, hza, Option.getD_some]
    by_cases he : p = pos (e "tau") r j i * e "N" + c
    · subst p; simp [v]
    · rw [ite_eq_right (by simp; omega), ite_eq_right he]
  · change [[WideDigitTM.value (e "K") (e "E") i ((rdRef κ t (localEnv e r j i c) (src x) 1).getD 0 0)]] = [[v]]
    rw [rdRef_one, ha]
    change [[WideDigitTM.value (e "K") (e "E") i (wv t x _)]] = [[v]]
    rw [wv_congr (prev.keep x hxz)]

include coins in
theorem run_words (hxz : x ≠ z) (hsafe : Safe impl κ (inverse x z) e)
    (hs : Fits impl κ e s) :
    Good NF (fun u => Fits impl κ e u ∧
      Written s x z (e "C2") (e "tau") (e "N") (e "K") (e "E")
        (2 * e "C2" * e "tau" * e "N") u)
      (Node.run impl κ H (inverse x z) e s) := by
  let I := Written s x z (e "C2") (e "tau") (e "N") (e "K") (e "E")
  have init : I (0 * e "C2" * e "tau" * e "N") s := by
    simp only [Nat.zero_mul]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  refine blocks impl κ H NF hsafe (limit := 2) rfl
    (fun k => I (k * e "C2" * e "tau" * e "N")) 0 hs init ?_
  intro r hr a sa fa ia
  simp only [Nat.zero_add, Nat.succ_mul] at ia ⊢
  refine blocks impl κ H NF sa (limit := e "C2") rfl
    (fun k => I (k * e "tau" * e "N")) (r*e "C2") fa ia ?_
  intro j hj b sb fb ib
  rw [← Nat.add_assoc, Nat.succ_mul]
  refine blocks impl κ H NF sb (limit := e "tau") rfl
    (fun k => I (k * e "N")) ((r*e "C2"+j)*e "tau") fb ib ?_
  intro i hi d sd fd id'
  rw [← Nat.add_assoc, Nat.succ_mul]
  refine blocks impl κ H NF sd (limit := e "N") rfl I
    (((r*e "C2"+j)*e "tau"+i)*e "N") fd id' ?_
  intro c hc t st ft it
  rw [← Nat.add_assoc]
  exact run_cell impl κ H NF coins hxz hr hj hi hc st ft it

end Execution

section Transfer
variable {s t : Store} {q : ℕ}

theorem decompose {a b p : ℕ} (hp : p < a*b) :
    ∃ j < a, ∃ i < b, p = j*b+i := by
  have hb : 0 < b := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hp)
  exact ⟨p/b, (Nat.div_lt_iff_lt_mul hb).mpr hp, p%b, Nat.mod_lt _ hb,
    (Nat.div_add_mod' p b).symm⟩

theorem cover (hq : q < n*(2*τ)) :
    ∃ r < 2, ∃ j < n, ∃ i < τ, q = pos τ r j i := by
  obtain ⟨j,hj,u,hu,rfl⟩ := decompose hq
  obtain ⟨r,hr,i,hi,rfl⟩ := decompose hu
  exact ⟨r,hr,j,hj,i,hi,rfl⟩

/-- Equality of raw words to canonical coefficients on the live input prefix. -/
def Represents (s : Store) (x : String) (m : ℕ) (f : ℕ → RR N K) : Prop :=
  ∀ j < m, ∀ c : Fin N, wv s x (j*N+c.val) = ((f j).coeffs c).val

variable [NeZero (modQ K)]

omit [NeZero (modQ K)] in
theorem represents_rv
    (hcan : ∀ p < n*N, wv s x p < modQ K) :
    Represents s x n (rv N K s x) := by
  intro j hj c
  rw [rv_eq, Negacyclic.coeffs_ofCoeffs, ZMod.val_natCast_of_lt (hcan _ (block_lt hj c.isLt))]

theorem read_rlist {f : ℕ → RR N K} (hj : j < n) (c : Fin N) :
    (rlist N K n f).getD (j*N+c.val) 0 = ((f j).coeffs c).val := by
  have hlt : ((f j).coeffs c).val < 2 ^ K := (ZMod.val_lt _).trans_le (Nat.sub_le _ _)
  rw [getD_rlist f hj c.isLt]
  simp [rcoefs, List.getD_eq_getElem?_getD, Nat.mod_eq_of_lt hlt]

theorem represents_hasR {f : ℕ → RR N K} {l : ℕ} (hx : HasR N K s x l f) (hn : n ≤ l) :
    Represents s x n f := by
  intro j hj c
  rw [wv, hx, Option.getD_some, List.toList_toArray, read_rlist (hj.trans_le hn)]

theorem transfer {f : ℕ → RR N K} (hf : Represents s x (2*n) f)
    (ht : Written s x z n τ N K h (2*n*τ*N) t) :
    Represents t z (n*(2*τ)) (output n h τ f) := by
  intro q hq c
  obtain ⟨r,hr,j,hj,i,hi,rfl⟩ := cover hq
  rw [ht.words r hr j hj i hi c c.isLt (block_lt (block_lt (block_lt hr hj) hi) c.isLt),
    hf _ (block_lt hr hj), output_pos f hr hi, window_val]

theorem represents_eq {f : ℕ → RR N K} (hf : Represents t z n f) (hq : q < n) :
    rv N K t z q = f q := by
  apply Negacyclic.ext
  funext c
  rw [rv_eq, Negacyclic.coeffs_ofCoeffs, hf _ hq, ZMod.natCast_zmod_val]

theorem transfer_ring {f : ℕ → RR N K} (hf : Represents s x (2*n) f)
    (ht : Written s x z n τ N K h (2*n*τ*N) t) :
    RingOut N K s t z 0 (n*(2*τ)) (output n h τ f) := by
  refine ⟨ht.keep, fun q hq => ?_, fun p hp => ?_⟩
  · rw [Nat.zero_add]; exact represents_eq (transfer hf ht) hq
  · have hle := Nat.mul_le_mul_right N (show n*(2*τ) ≤ p by omega)
    rw [rv_eq, rv_eq]
    congr 1
    funext c
    rw [ht.tail _ (hle.trans (Nat.le_add_right _ _))]

/-- Exact prefix write even when the destination is larger than the result. -/
theorem transfer_write {f : ℕ → RR N K} {a b : Array ℕ}
    (hf : Represents s x (2*n) f) (ht : Written s x z n τ N K h (2*n*τ*N) t)
    (ha : s.lookup z = some a) (hb : t.lookup z = some b)
    (hsz : b.size = a.size) (hl : n*(2*τ)*N ≤ a.size) :
    t.lookup z = some (wr a 0 (rlist N K (n*(2*τ)) (output n h τ f))) := by
  let ys := rlist N K (n*(2*τ)) (output n h τ f)
  have hlen : ys.length = n*(2*τ)*N := length_rlist_sf _ _ _ _
  have hfit : 0 + ys.length ≤ a.size := by omega
  rw [hb]
  refine congrArg some ?_
  apply Array.toList_inj.mp
  refine List.ext_getElem (by rw [Array.length_toList, Array.length_toList,
    size_wr _ _ _ hfit, hsz]) ?_
  intro p hp hp'
  rw [← List.getD_eq_getElem _ 0 hp, ← List.getD_eq_getElem _ 0 hp',
    getD_wr _ _ _ hfit, hlen, Nat.zero_add, Nat.sub_zero]
  by_cases hlt : p < n*(2*τ)*N
  · rw [ite_eq_left ⟨Nat.zero_le _, hlt⟩]
    obtain ⟨q,hq,c,hc,rfl⟩ := decompose hlt
    have he := transfer hf ht q hq ⟨c,hc⟩
    rw [wv, hb, Option.getD_some] at he
    exact he.trans (read_rlist hq ⟨c,hc⟩).symm
  · rw [ite_eq_right (by omega)]
    have he := ht.tail p (Nat.le_of_not_gt hlt)
    rwa [wv, hb, wv, ha, Option.getD_some, Option.getD_some] at he

end Transfer

section Contracts
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (coins : ∀ a, NF.P (H.coins a))
variable {s : Store} [NeZero (modQ K)]

include coins in
/-- The ring view used in decryption, for a canonical input prefix. -/
theorem dec (hxz : x ≠ z) (hsafe : Safe impl κ (inverse x z) e)
    (hs : Fits impl κ e s) (hn : e "C2" = n) (ht : e "tau" = τ) (hh : e "E" = h)
    (hN : e "N" = N) (_hK : e "K" = K)
    (hcan : ∀ p < 2*n*N, wv s x p < modQ K) :
    Good NF (fun t => Fits impl κ e t ∧
      RingOut N K s t z 0 (n*(2*τ)) (output n h τ (rv N K s x)) ∧
      Represents t z (n*(2*τ)) (output n h τ (rv N K s x)))
      (Node.run impl κ H (inverse x z) e s) := by
  refine good_mono NF ?_ (run_words impl κ H NF coins hxz hsafe hs)
  rintro t ⟨hf,hw⟩
  rw [hn,ht,hN,hh,_hK] at hw
  exact ⟨hf,transfer_ring (represents_rv hcan) hw,transfer (represents_rv hcan) hw⟩

include coins in
/-- The exact array view for key generation. The old suffix is preserved. -/
theorem key (hxz : x ≠ z) (hsafe : Safe impl κ (inverse x z) e)
    (hs : Fits impl κ e s) (hn : e "C2" = n) (ht : e "tau" = τ) (hh : e "E" = h)
    (hN : e "N" = N) (_hK : e "K" = K)
    {l p : ℕ} {f g : ℕ → RR N K} (hx : HasR N K s x l f) (hz : HasR N K s z p g)
    (hl : 2*n ≤ l) (hp : n*(2*τ) ≤ p) {B : Buffer} (hB : impl.buffer? z = some B) :
    Good NF (fun t => Fits impl κ e t ∧ (∀ b, b ≠ z → t.lookup b = s.lookup b) ∧
      HasR N K t z p (patch g 0 (n*(2*τ)) (output n h τ f)))
      (Node.run impl κ H (inverse x z) e s) := by
  refine good_mono NF ?_ (run_words impl κ H NF coins hxz hsafe hs)
  rintro t ⟨hf,hw⟩
  rw [hn,ht,hN,hh,_hK] at hw
  refine ⟨hf,hw.keep,?_⟩
  obtain ⟨a,ha,hza,-⟩ := hs z B hB
  obtain ⟨b,hb,hzb,-⟩ := hf z B hB
  rw [hz] at ha
  cases ha
  have hwrite := transfer_write (represents_hasR hx hl) hw hz hb (hzb.trans hza.symm)
    (by simpa using Nat.mul_le_mul_right N hp)
  unfold HasR
  rw [hwrite, ← Nat.zero_mul N, wr_rlist g _ (show 0 + n*(2*τ) ≤ p by omega), Nat.zero_mul]

end Contracts

open Dim

/-- The matrix view at the shorter gadget width in the wide setting. -/
theorem ginv {D : Dims} (hcover : D.K ≤ h*τ)
    (A : Matrix (Fin 2) (Col τ) (Rg D)) (f : ℕ → Rg D)
    (hf : ∀ a : Fin 2, ∀ b : Col τ, f (a.val*(2*τ) + (b.1.val*τ + b.2.val)) = A a b)
    (b d : Col τ) :
    output (2*τ) h τ f (pos τ d.1.val (b.1.val*τ + b.2.val) d.2.val) =
      (Wide.instanceOf D hcover).ginv A d b := by
  rw [output_pos f d.1.isLt d.2.isLt, hf d.1 b]
  exact (ginv_apply (S := Wide.instanceOf D hcover) A d b).symm

section Work
/-- A local instantiation of the subcircuit for computing Node.work.
The dimensions are the stage-16 expressions with the wide column count. -/
def localCircuit (S : ℕ) : Implementation where
  name := "WideInverse"
  sizes := [("b", .clog2 (.mul (.const S) 256)),
    ("u", .mul (.add "b" 16) (.add .kappa 1)),
    ("E", .add (.add "b" 16) (.mul 4 (.clog2 (.add .kappa 1)))),
    ("tau", .mul 8 "u"), ("C2", .mul 2 "tau"),
    ("K", .mul "E" "tau"),
    ("N", .pow2 (.add (.add "b" 1) (.mul 2 (.clog2 (.add .kappa 1)))))]
  buffers := [⟨"M", .mul (.mul 2 "C2") "N", "K"⟩,
    ⟨"V", .mul (.mul "C2" (.mul 2 "tau")) "N", "K"⟩]
  algorithms := [⟨"inverse",["M"],["V"],inverse "M" "V"⟩]

theorem valid (S : ℕ) : (localCircuit S).Valid := by rfl

/-- One counter and twice the stride of each reference per loop round.
The cost expression substitutes tau for the upper bound on wi. -/
def work (n τ N K h : ℕ) : ℕ :=
  let call := K+h+(τ+h*τ)+(K+K)
  let coeff := N * (call + (1+2*K+2*K))
  let digit := τ * (coeff + (1+2*(N*K)))
  let col := n * (digit + (1+2*(N*K)+2*(2*τ*N*K)))
  2 * (col + (1+2*(n*N*K)+2*(τ*N*K)))

/-- Keep the five named dimensions symbolic when extracting the work polynomial.
Both buffers have width K. Their lengths never enter the linear movement rule. -/
def symbolic : Implementation := { localCircuit 1 with sizes := [] }

theorem symbolic_work (κ : ℕ) (e : String → ℕ) :
    ((inverse "M" "V").work symbolic).eval κ e =
      work (e "C2") (e "tau") (e "N") (e "K") (e "E") := by
  rfl

theorem work_bounds (hn : 0 < n) (ht : 0 < τ) (hN : 0 < N) (hh : 0 < h)
    (hk : K = h*τ) :
    2*n*τ*N*K ≤ work n τ N K h ∧ work n τ N K h ≤ 52*n*τ*N*K := by
  have hk' : 0 < K := hk.symm ▸ Nat.mul_pos hh ht
  have h1 : h ≤ K := hk.symm ▸ Nat.le_mul_of_pos_right _ ht
  have h2 : τ ≤ K := hk.symm ▸ Nat.le_mul_of_pos_left _ hh
  have h3 : K ≤ N*K := Nat.le_mul_of_pos_left _ hN
  have h4 : N*K ≤ τ*(N*K) := Nat.le_mul_of_pos_left _ ht
  have h5 : τ*(N*K) ≤ n*(τ*(N*K)) := Nat.le_mul_of_pos_left _ hn
  have h6 := Nat.mul_le_mul_left n h4
  have hc := Nat.mul_le_mul_left N (show K+h+(τ+h*τ)+(K+K)+(1+2*K+2*K) ≤ 11*K by omega)
  have hd := Nat.mul_le_mul_left τ (show
      N*(K+h+(τ+h*τ)+(K+K)+(1+2*K+2*K)) + (1+2*(N*K)) ≤ 14*(N*K) by
    rw [show N*(11*K) = 11*(N*K) by ring] at hc
    omega)
  have hj := Nat.mul_le_mul_left n (show
      τ*(N*(K+h+(τ+h*τ)+(K+K)+(1+2*K+2*K)) + (1+2*(N*K))) +
        (1+2*(N*K)+2*(2*τ*N*K)) ≤ 21*(τ*(N*K)) by
    rw [show τ*(14*(N*K)) = 14*(τ*(N*K)) by ring] at hd
    rw [show 2*τ*N*K = 2*(τ*(N*K)) by ring]
    omega)
  simp only [work]
  constructor
  · simp only [Nat.mul_add, Nat.mul_assoc]
    omega
  · rw [show n*(21*(τ*(N*K))) = 21*(n*(τ*(N*K))) by ring] at hj
    rw [show 52*n*τ*N*K = 52*(n*(τ*(N*K))) by ring,
      show n*N*K = n*(N*K) by ring, show τ*N*K = τ*(N*K) by ring]
    omega

end Work
end AdvancedCryptography.ExpLUT.Arch.WideInverse
