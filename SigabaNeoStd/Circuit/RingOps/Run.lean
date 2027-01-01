import SigabaNeoStd.Encode.ListIndex
import SigabaNeoStd.Circuit.RingOps.Buffers
import SigabaNeoStd.Circuit.RingOps.Impl

/-! # Execution on ring views of buffers -/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Run

/-!
`rv N K s b r`: ring element `r` of buffer `b` (elements `r N … r N + N − 1`, read modulo
`2^K − 1`). A call whose single output is `rlist N K n g` written at element `o N` sets the ring
elements `o, …, o + n − 1` of its output buffer to `g` and keeps the others (`ring_call`); its
inputs, read at element `o' N`, are the ring elements `o', o' + 1, …` of their buffers
(`relems_rdRef`).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSimpArgs false

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib

/-- Ring element `r` of buffer `b`. -/
def rv (N K : ℕ) (s : Store) (b : String) (r : ℕ) : RR N K :=
  relems N K ((s.lookup b).getD #[]).toList r

/-! ### Lists -/

theorem relem_congr {N K : ℕ} {L L' : List ℕ} (h : ∀ i < N, L.getD i 0 = L'.getD i 0) :
    relem N K L = relem N K L' := by
  apply Negacyclic.ext
  funext i
  simp only [relem, Negacyclic.coeffs_ofCoeffs, h i i.isLt]

theorem getD_drop' (L : List ℕ) (k i : ℕ) : (L.drop k).getD i 0 = L.getD (k + i) 0 := by
  simp [List.getD_eq_getElem?_getD]

theorem relems_congr {N K : ℕ} {L L' : List ℕ} {p p' : ℕ}
    (h : ∀ i < N, L.getD (p * N + i) 0 = L'.getD (p' * N + i) 0) :
    relems N K L p = relems N K L' p' := by
  unfold relems
  exact relem_congr fun i hi => by rw [getD_drop', getD_drop', h i hi]

theorem getD_take' (L : List ℕ) (c j : ℕ) (h : j < c) : (L.take c).getD j 0 = L.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]

/-- Ring element `r` of a read of `c` elements at element `o N`. -/
theorem relems_read {N K : ℕ} (L : List ℕ) (o c r : ℕ) (hr : (r + 1) * N ≤ c) :
    relems N K ((L.drop (o * N)).take c) r = relems N K L (o + r) :=
  relems_congr fun i hi => by
    rw [getD_take' _ _ _ (by nlinarith), getD_drop']
    congr 1; ring

theorem getD_wr (a : Array ℕ) (i : ℕ) (ys : List ℕ) (h : i + ys.length ≤ a.size) (j : ℕ) :
    (wr a i ys).toList.getD j 0 =
      if i ≤ j ∧ j < i + ys.length then ys.getD (j - i) 0 else a.toList.getD j 0 := by
  have hi : (a.toList.take i).length = i := by simp; omega
  simp only [wr, List.toList_toArray]
  by_cases h1 : j < i
  · rw [ite_eq_right (by omega), List.append_assoc, List.getD_append _ _ _ _ (by omega),
      getD_take' _ _ _ h1]
  · by_cases h2 : j < i + ys.length
    · rw [ite_eq_left ⟨by omega, h2⟩, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), hi,
        List.getD_append _ _ _ _ (by omega)]
    · rw [ite_eq_right (by omega), List.getD_append_right _ _ _ _ (by simp; omega), getD_drop']
      simp only [List.length_append, hi]
      congr 1; omega

theorem getD_rlist {N K n : ℕ} (f : ℕ → RR N K) {r i : ℕ} (hr : r < n) (hi : i < N) :
    (rlist N K n f).getD (r * N + i) 0 = (rcoefs N K (f r)).getD i 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [rlist, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at ih ⊢
    have hlen : ((List.range n).flatMap fun r => rcoefs N K (f r)).length = n * N := by
      simp [List.length_flatMap, Nat.mul_comm]
    by_cases hrn : r < n
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; nlinarith), ih hrn]
    · have : r = n := by omega
      subst this
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]

/-- The ring elements of an array after `n N` elements `ys` are written at element `o N`. -/
theorem relems_wr {N K n : ℕ} (a : Array ℕ) (o : ℕ) (ys : List ℕ) (hlen : ys.length = n * N)
    (h : o * N + n * N ≤ a.size) (p : ℕ) :
    relems N K (wr a (o * N) ys).toList p =
      if o ≤ p ∧ p < o + n then relems N K ys (p - o) else relems N K a.toList p := by
  split_ifs with hp
  · refine relems_congr fun i hi => ?_
    have h1 : o * N ≤ p * N := Nat.mul_le_mul_right _ hp.1
    have h2 : (p + 1) * N ≤ (o + n) * N := Nat.mul_le_mul_right _ (by omega)
    rw [getD_wr _ _ _ (by rw [hlen]; exact h), ite_eq_left ⟨by omega, by rw [hlen]; nlinarith⟩]
    congr 1
    rw [Nat.sub_mul]; omega
  · refine relems_congr fun i hi => ?_
    rw [getD_wr _ _ _ (by rw [hlen]; exact h), hlen]
    rcases not_and_or.mp hp with h1 | h1
    · have : (p + 1) * N ≤ o * N := Nat.mul_le_mul_right _ (by omega)
      rw [ite_eq_right (by intro h'; nlinarith)]
    · have : (o + n) * N ≤ p * N := Nat.mul_le_mul_right _ (by omega)
      rw [ite_eq_right (by intro h'; nlinarith)]

/-- The ring elements of an array after `n` ring elements `g` are written at element `o N`. -/
theorem relems_wr_rlist {N K n : ℕ} (hK : 0 < K) (a : Array ℕ) (o : ℕ) (g : ℕ → RR N K)
    (h : o * N + n * N ≤ a.size) (p : ℕ) :
    relems N K (wr a (o * N) (rlist N K n g)).toList p =
      if o ≤ p ∧ p < o + n then g (p - o) else relems N K a.toList p := by
  have hlen : (rlist N K n g).length = n * N := length_rlist N K n g
  split_ifs with hp
  · rw [← relems_rlist hK g (show p - o < n by omega)]
    refine relems_congr fun i hi => ?_
    have h1 : o * N ≤ p * N := Nat.mul_le_mul_right _ hp.1
    have h2 : (p + 1) * N ≤ (o + n) * N := Nat.mul_le_mul_right _ (by omega)
    rw [getD_wr _ _ _ (by rw [hlen]; exact h), ite_eq_left ⟨by omega, by rw [hlen]; nlinarith⟩]
    congr 1
    rw [Nat.sub_mul]; omega
  · refine relems_congr fun i hi => ?_
    rw [getD_wr _ _ _ (by rw [hlen]; exact h), hlen]
    rcases not_and_or.mp hp with h1 | h1
    · have : (p + 1) * N ≤ o * N := Nat.mul_le_mul_right _ (by omega)
      rw [ite_eq_right (by intro h'; nlinarith)]
    · have : (o + n) * N ≤ p * N := Nat.mul_le_mul_right _ (by omega)
      rw [ite_eq_right (by intro h'; nlinarith)]

/-! ### Stores -/

theorem rv_of_lookup {N K : ℕ} {s : Store} {b : String} {a : Array ℕ} (h : s.lookup b = some a)
    (r : ℕ) : rv N K s b r = relems N K a.toList r := by
  simp [rv, h]

theorem rv_congr {N K : ℕ} {s s' : Store} {b : String} (h : s'.lookup b = s.lookup b) (r : ℕ) :
    rv N K s' b r = rv N K s b r := by
  simp [rv, h]

/-- Ring element `r` of an input port read at element `o N`. -/
theorem relems_rdRef {N K κ : ℕ} {s : Store} {env : String → ℕ} {ref : Ref} {o c r : ℕ}
    (hidx : ref.idx.eval κ env = o * N) (hr : (r + 1) * N ≤ c) :
    relems N K (rdRef κ s env ref c) r = rv N K s ref.buf (o + r) := by
  unfold rdRef rv
  rw [hidx]
  exact relems_read _ _ _ _ hr

section Blocks

variable {N K : ℕ} (cs : List Bool)

theorem rcoefs_mod (a : RR N K) : (rcoefs N K a).map (· % 2 ^ K) = rcoefs N K a := by
  simp [rcoefs, List.map_ofFn, Function.comp_def]

theorem rlist_mod (n : ℕ) (f : ℕ → RR N K) : (rlist N K n f).map (· % 2 ^ K) = rlist N K n f := by
  simp only [rlist, List.map_flatMap, rcoefs_mod]

theorem meaning_Mask (n v : ℕ) (f : ℕ → RR N K) :
    Mask.meaning [n * N, K] [[v], rlist N K n f] cs =
      [rlist N K n fun r => if v = 0 then 0 else f r] := by
  rw [show Mask.meaning [n * N, K] [[v], rlist N K n f] cs =
    [if v = 0 then zeros (n * N) else (fit (n * N) (rlist N K n f)).map (· % 2 ^ K)] from rfl]
  by_cases hv : v = 0
  · simp only [hv, ite_true]
    rw [rlist_zero]; rfl
  · simp only [hv, ite_false, fit_of_length (length_rlist N K n f), rlist_mod]

end Blocks

/-! ### Rotating blocks of ring elements -/

/-- Pull back a position along the block rotation, preserving its offset within the block. -/
def rotEntry {α : Type*} (W d e : ℕ) (f : ℕ → α) (p : ℕ) : α :=
  f (((p / d + W - e % W) % W) * d + p % d)

theorem rotEntry_at {α : Type*} {W d e i r : ℕ} {f : ℕ → α} (hr : r < d) :
    rotEntry W d e f (i * d + r) = f (((i + W - e % W) % W) * d + r) := by
  have hd : (i * d + r) / d = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < d), Nat.div_eq_of_lt hr,
      Nat.zero_add]
  rw [rotEntry, hd, Nat.mul_add_mod_of_lt hr]

open SigabaNeo.Encode in
theorem meaning_RotBlocks_many {N K : ℕ} (cs : List Bool) (W d e neg : ℕ) (f : ℕ → RR N K) :
    RotBlocks.meaning [W, d * N, K, e, neg] [rlist N K (W * d) f] cs =
      [rlist N K (W * d) (rotEntry W d (expOf W e neg) f)] := by
  have hl : (rlist N K (W * d) f).length = W * (d * N) := by
    rw [length_rlist, Nat.mul_assoc]
  change [(List.range W).flatMap fun i ↦
    (((fit (W * (d * N)) (rlist N K (W * d) f)).drop
      ((i + W - expOf W e neg % W) % W * (d * N))).take (d * N)).map (· % 2 ^ K)] = _
  rw [fit_of_length hl]
  congr 1
  conv_rhs => rw [rlist, range_mul, List.flatMap_assoc]
  refine List.flatMap_congr fun i hi ↦ ?_
  have hW : 0 < W := Nat.zero_lt_of_lt (List.mem_range.mp hi)
  have hb := mul_add_le_mul (n := d) (Nat.mod_lt (i + W - expOf W e neg % W) hW)
  rw [List.flatMap_map, ← Nat.mul_assoc, slice_rlist f hb]
  rw [rlist_mod]
  exact rlist_congr (g := fun r ↦ rotEntry W d (expOf W e neg) f (i * d + r))
    fun _ hr ↦ (rotEntry_at hr).symm

theorem meaning_RotBlocks {N K : ℕ} (cs : List Bool) (W s neg : ℕ) (f : ℕ → RR N K) :
    RotBlocks.meaning [W, N, K, s, neg] [rlist N K W f] cs =
      [rlist N K W fun i => f ((i + W - expOf W s neg % W) % W)] := by
  have h : rotEntry W 1 (expOf W s neg) f = fun i => f ((i + W - expOf W s neg % W) % W) := by
    funext i
    simp [rotEntry, Nat.mod_one]
  simpa only [h, Nat.mul_one, Nat.one_mul] using meaning_RotBlocks_many cs W 1 s neg f

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))

/-- The ring facts after a write of `rlist N K n g` at element `o N`. -/
def RingOut (N K : ℕ) (s s' : Store) (b : String) (o n : ℕ) (g : ℕ → RR N K) : Prop :=
  (∀ c, c ≠ b → s'.lookup c = s.lookup c) ∧ (∀ r < n, rv N K s' b (o + r) = g r) ∧
    ∀ p, (p + 1 ≤ o ∨ o + n ≤ p) → rv N K s' b p = rv N K s b p

include hc in
/-- **A call with one ring output.** -/
theorem ring_call {op : Op} {ps : List Size} {ins : List Ref} {out : Ref} {env : String → ℕ}
    {s : Store} (hsafe : Safe impl κ (.call op ps ins [out]) env) (hs : Fits impl κ env s)
    {N K n o : ℕ} (hK : 0 < K) (g : ℕ → RR N K)
    (hmean : ∀ cs, op.component.meaning (ps.map (·.eval κ env))
      ((op.component.inputs.zip ins).map fun q => rdRef κ s env q.2
        (q.1.count.eval 0 (op.component.env (ps.map (·.eval κ env))))) cs = [rlist N K n g])
    (hidx : out.idx.eval κ env = o * N) :
    Good NF (fun s' => Fits impl κ env s' ∧ RingOut N K s s' out.buf o n g)
      (Node.run impl κ H (.call op ps ins [out]) env s) := by
  have hsafe' := hsafe
  obtain ⟨-, hlo, -, -, hshape, hout⟩ := hsafe'
  refine good_mono NF ?_ (good_call_vals impl κ H NF hc hsafe hs (by simp))
  rintro s' ⟨hfit, hkeep, cs, hval⟩
  rw [hmean cs] at hval
  have hlo' : op.component.outputs.length = 1 := by simpa using hlo.symm
  obtain ⟨p0, hp0⟩ : ∃ p0, op.component.outputs = [p0] := by
    match h : op.component.outputs, hlo' with
    | [p0], _ => exact ⟨p0, rfl⟩
  have hout0 := hout (p0, out) (by rw [hp0]; simp)
  obtain ⟨B, hB, hB1, -⟩ := (bufOK_iff _ _).mp hout0
  obtain ⟨a, ha, hsz, -⟩ := hs out.buf B hB
  obtain ⟨a', ha', hs'⟩ := hval (out, rlist N K n g) (by simp)
  rw [ha] at ha'
  cases ha'
  have hlen : (rlist N K n g).length = p0.count.eval 0 (op.component.env (ps.map (·.eval κ env))) := by
    have h2 := (hshape ((op.component.inputs.zip ins).map (fun q => rdRef κ s env q.2
      (q.1.count.eval 0 (op.component.env (ps.map (·.eval κ env)))))) cs).2
    rw [hmean, hp0] at h2
    exact (h2 (p0, rlist N K n g) (by simp)).1
  have hfit' : o * N + n * N ≤ a.size := by
    rw [hsz, ← length_rlist N K n g, hlen, ← hidx]; exact hB1
  refine ⟨hfit, fun c hc' => hkeep c (by simpa using hc'), fun r hr => ?_, fun p hp => ?_⟩
  · rw [rv_of_lookup hs', hidx, relems_wr_rlist hK a o g hfit', ite_eq_left ⟨by omega, by omega⟩]
    simp
  · rw [rv_of_lookup hs', hidx, relems_wr_rlist hK a o g hfit', ite_eq_right (by omega),
      rv_of_lookup ha]

/-- **A copy of `c N` elements** at element `os N` to element `od N`. -/
theorem copy_ring {d src : Ref} {c : Size} {env : String → ℕ} {s : Store}
    (hsafe : Safe impl κ (.copy d src c) env) (hs : Fits impl κ env s) {N K n os od : ℕ}
    (hcnt : c.eval κ env = n * N) (hsrc : src.idx.eval κ env = os * N)
    (hd : d.idx.eval κ env = od * N) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ x, x ≠ d.buf → s'.lookup x = s.lookup x) ∧
      (∀ r < n, rv N K s' d.buf (od + r) = rv N K s src.buf (os + r)) ∧
      ∀ p, (p + 1 ≤ od ∨ od + n ≤ p) → rv N K s' d.buf p = rv N K s d.buf p)
      (Node.run impl κ H (.copy d src c) env s) := by
  obtain ⟨b1, hb1, h1⟩ := (bufOK_iff _ _).mp hsafe
  obtain ⟨b2, hb2, hi1, hi2, hw⟩ := (bufOK_iff _ _).mp h1
  obtain ⟨a1, ha1, hsz1, haw, hrd⟩ := readRef_fits impl κ (m := m) hs hb1 hi1
  obtain ⟨a2, ha2, hsz2, -⟩ := hs d.buf b2 hb2
  rw [Node.run_copy, hrd, LawfulFailure.pure_eq, pure_bind]
  have hlen : ((a1.toList.drop (src.idx.eval κ env)).take (c.eval κ env)).length = n * N := by
    simp only [List.length_take, List.length_drop, Array.length_toList]; rw [hcnt]; omega
  have hl : d.idx.eval κ env + ((a1.toList.drop (src.idx.eval κ env)).take (c.eval κ env)).length ≤
      a2.size := by
    rw [hsz2]; exact le_trans (by simp) hi2
  have hw' : ∀ y ∈ (a1.toList.drop (src.idx.eval κ env)).take (c.eval κ env),
      y < 2 ^ b2.width.eval κ env := fun y hy =>
    lt_of_lt_of_le (haw y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
      (Nat.pow_le_pow_right (by norm_num) hw)
  rw [writeRef_eq impl κ ha2 hb2 hl hw', LawfulFailure.pure_eq]
  have hput : (s.put d.buf (wr a2 (d.idx.eval κ env)
      ((a1.toList.drop (src.idx.eval κ env)).take (c.eval κ env)))).lookup d.buf =
      some (wr a2 (d.idx.eval κ env) ((a1.toList.drop (src.idx.eval κ env)).take (c.eval κ env))) :=
    lookup_put_self' s _ _ (by rw [ha2]; rfl)
  have hl' : od * N + n * N ≤ a2.size := by rw [← hd, ← hlen]; exact hl
  refine good_pure NF ⟨fits_put impl κ hs hb2 ha2 hl hw', fun x hx => lookup_put_ne' _ _ _ _ hx,
    fun r hr => ?_, fun p hp => ?_⟩
  · rw [rv_of_lookup hput, hd, relems_wr a2 od _ hlen hl', ite_eq_left ⟨by omega, by omega⟩,
      Nat.add_sub_cancel_left, hsrc, hcnt, relems_read _ _ _ _ (Nat.mul_le_mul_right _ hr),
      rv_of_lookup ha1]
  · rw [rv_of_lookup hput, hd, relems_wr a2 od _ hlen hl', ite_eq_right (by omega), rv_of_lookup ha2]

/-! ### The ring Components -/

section Components

variable {env : String → ℕ} {s : Store} {N K : ℕ} (hK : 0 < K)

include hc hK in
theorem radd_ring {ps : List Size} {x y z : Ref} {n ox oy oz : ℕ}
    (hsafe : Safe impl κ (.call ⟨RAdd, RAdd.tm⟩ ps [x, y] [z]) env) (hs : Fits impl κ env s)
    (hps : ps.map (·.eval κ env) = [n, N, K]) (hx : x.idx.eval κ env = ox * N)
    (hy : y.idx.eval κ env = oy * N) (hz : z.idx.eval κ env = oz * N) :
    Good NF (fun s' => Fits impl κ env s' ∧ RingOut N K s s' z.buf oz n
      (fun r => rv N K s x.buf (ox + r) + rv N K s y.buf (oy + r)))
      (Node.run impl κ H (.call ⟨RAdd, RAdd.tm⟩ ps [x, y] [z]) env s) := by
  refine ring_call impl κ H NF hc hsafe hs hK _ (fun cs => ?_) hz
  rw [hps]
  have hrd : (RAdd.inputs.zip [x, y]).map (fun q => rdRef κ s env q.2
      (q.1.count.eval 0 (RAdd.env [n, N, K]))) = [rdRef κ s env x (n * N), rdRef κ s env y (n * N)] := by
    simp only [RAdd, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
      Size.eval, Component.env, lookup_cons_ite]
    simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]
  change RAdd.meaning _ _ cs = _
  rw [hrd]
  change [rlist N K n fun r => relems N K (rdRef κ s env x (n * N)) r + relems N K (rdRef κ s env y (n * N)) r] = _
  refine congrArg (fun l => [l]) (rlist_congr fun r hr => ?_)
  rw [relems_rdRef hx (Nat.mul_le_mul_right _ hr), relems_rdRef hy (Nat.mul_le_mul_right _ hr)]

include hc hK in
theorem rsub_ring {ps : List Size} {x y z : Ref} {n ox oy oz : ℕ}
    (hsafe : Safe impl κ (.call ⟨RSub, RSub.tm⟩ ps [x, y] [z]) env) (hs : Fits impl κ env s)
    (hps : ps.map (·.eval κ env) = [n, N, K]) (hx : x.idx.eval κ env = ox * N)
    (hy : y.idx.eval κ env = oy * N) (hz : z.idx.eval κ env = oz * N) :
    Good NF (fun s' => Fits impl κ env s' ∧ RingOut N K s s' z.buf oz n
      (fun r => rv N K s x.buf (ox + r) - rv N K s y.buf (oy + r)))
      (Node.run impl κ H (.call ⟨RSub, RSub.tm⟩ ps [x, y] [z]) env s) := by
  refine ring_call impl κ H NF hc hsafe hs hK _ (fun cs => ?_) hz
  rw [hps]
  have hrd : (RSub.inputs.zip [x, y]).map (fun q => rdRef κ s env q.2
      (q.1.count.eval 0 (RSub.env [n, N, K]))) = [rdRef κ s env x (n * N), rdRef κ s env y (n * N)] := by
    simp only [RSub, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
      Size.eval, Component.env, lookup_cons_ite]
    simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]
  change RSub.meaning _ _ cs = _
  rw [hrd]
  change [rlist N K n fun r => relems N K (rdRef κ s env x (n * N)) r - relems N K (rdRef κ s env y (n * N)) r] = _
  refine congrArg (fun l => [l]) (rlist_congr fun r hr => ?_)
  rw [relems_rdRef hx (Nat.mul_le_mul_right _ hr), relems_rdRef hy (Nat.mul_le_mul_right _ hr)]

include hc hK in
theorem matMulT_ring {ps : List Size} {x y z : Ref} {mm n p ox oy oz : ℕ}
    (hsafe : Safe impl κ (.call ⟨MatMulT, MatMulT.tm⟩ ps [x, y] [z]) env) (hs : Fits impl κ env s)
    (hps : ps.map (·.eval κ env) = [mm, n, p, N, K]) (hx : x.idx.eval κ env = ox * N)
    (hy : y.idx.eval κ env = oy * N) (hz : z.idx.eval κ env = oz * N) :
    Good NF (fun s' => Fits impl κ env s' ∧ RingOut N K s s' z.buf oz (mm * p)
      (fun r => ∑ c ∈ Finset.range n,
        rv N K s x.buf (ox + (r / p * n + c)) * rv N K s y.buf (oy + (r % p * n + c))))
      (Node.run impl κ H (.call ⟨MatMulT, MatMulT.tm⟩ ps [x, y] [z]) env s) := by
  refine ring_call impl κ H NF hc hsafe hs hK _ (fun cs => ?_) hz
  rw [hps]
  have hrd : (MatMulT.inputs.zip [x, y]).map (fun q => rdRef κ s env q.2
      (q.1.count.eval 0 (MatMulT.env [mm, n, p, N, K]))) = [rdRef κ s env x (mm * n * N), rdRef κ s env y (p * n * N)] := by
    simp only [MatMulT, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
      Size.eval, Component.env, lookup_cons_ite]
    simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]
  change MatMulT.meaning _ _ cs = _
  rw [hrd]
  change [rlist N K (mm * p) fun r => ∑ c ∈ Finset.range n, relems N K (rdRef κ s env x (mm * n * N)) (r / p * n + c) * relems N K (rdRef κ s env y (p * n * N)) (r % p * n + c)] = _
  refine congrArg (fun l => [l]) (rlist_congr fun r hr => Finset.sum_congr rfl fun c hc' => ?_)
  have hc'' := Finset.mem_range.mp hc'
  have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hr)
  have h1 : r / p < mm := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have h2 : r % p < p := Nat.mod_lt _ hp
  rw [relems_rdRef hx (Nat.mul_le_mul_right _ (show r / p * n + c + 1 ≤ mm * n by nlinarith)),
    relems_rdRef hy (Nat.mul_le_mul_right _ (show r % p * n + c + 1 ≤ p * n by nlinarith))]

include hc hK in
theorem vecMat_ring {ps : List Size} {x y z : Ref} {mm n ox oy oz : ℕ}
    (hsafe : Safe impl κ (.call ⟨VecMat, VecMat.tm⟩ ps [x, y] [z]) env) (hs : Fits impl κ env s)
    (hps : ps.map (·.eval κ env) = [mm, n, N, K]) (hx : x.idx.eval κ env = ox * N)
    (hy : y.idx.eval κ env = oy * N) (hz : z.idx.eval κ env = oz * N) :
    Good NF (fun s' => Fits impl κ env s' ∧ RingOut N K s s' z.buf oz n
      (fun c => ∑ a ∈ Finset.range mm,
        rv N K s x.buf (ox + a) * rv N K s y.buf (oy + (a * n + c))))
      (Node.run impl κ H (.call ⟨VecMat, VecMat.tm⟩ ps [x, y] [z]) env s) := by
  refine ring_call impl κ H NF hc hsafe hs hK _ (fun cs => ?_) hz
  rw [hps]
  have hrd : (VecMat.inputs.zip [x, y]).map (fun q => rdRef κ s env q.2
      (q.1.count.eval 0 (VecMat.env [mm, n, N, K]))) = [rdRef κ s env x (mm * N), rdRef κ s env y (mm * n * N)] := by
    simp only [VecMat, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
      Size.eval, Component.env, lookup_cons_ite]
    simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]
  change VecMat.meaning _ _ cs = _
  rw [hrd]
  change [rlist N K n fun c => ∑ a ∈ Finset.range mm, relems N K (rdRef κ s env x (mm * N)) a * relems N K (rdRef κ s env y (mm * n * N)) (a * n + c)] = _
  refine congrArg (fun l => [l]) (rlist_congr fun c hc' => Finset.sum_congr rfl fun a ha => ?_)
  have ha' := Finset.mem_range.mp ha
  rw [relems_rdRef hx (Nat.mul_le_mul_right _ (show a + 1 ≤ mm by omega)),
    relems_rdRef hy (Nat.mul_le_mul_right _ (show a * n + c + 1 ≤ mm * n by nlinarith))]

include hc hK in
theorem aut_ring {ps : List Size} {x z : Ref} {n W j neg ox oz : ℕ}
    (hsafe : Safe impl κ (.call ⟨Aut, Aut.tm⟩ ps [x] [z]) env) (hs : Fits impl κ env s)
    (hps : ps.map (·.eval κ env) = [n, N, K, W, j, neg]) (hx : x.idx.eval κ env = ox * N)
    (hz : z.idx.eval κ env = oz * N) :
    Good NF (fun s' => Fits impl κ env s' ∧ RingOut N K s s' z.buf oz n
      (fun r => sigmaE N K W (expOf W j neg) (rv N K s x.buf (ox + r))))
      (Node.run impl κ H (.call ⟨Aut, Aut.tm⟩ ps [x] [z]) env s) := by
  refine ring_call impl κ H NF hc hsafe hs hK _ (fun cs => ?_) hz
  rw [hps]
  have hrd : (Aut.inputs.zip [x]).map (fun q => rdRef κ s env q.2
      (q.1.count.eval 0 (Aut.env [n, N, K, W, j, neg]))) = [rdRef κ s env x (n * N)] := by
    simp only [Aut, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
      Size.eval, Component.env, lookup_cons_ite]
    simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]
  change Aut.meaning _ _ cs = _
  rw [hrd]
  change [rlist N K n fun r => sigmaE N K W (expOf W j neg) (relems N K (rdRef κ s env x (n * N)) r)] = _
  refine congrArg (fun l => [l]) (rlist_congr fun r hr => ?_)
  rw [relems_rdRef hx (Nat.mul_le_mul_right _ hr)]

include hc hK in
theorem gInvT_ring {ps : List Size} {x z : Ref} {n ox oz : ℕ}
    (hsafe : Safe impl κ (.call ⟨GInvT, GInvT.tm⟩ ps [x] [z]) env) (hs : Fits impl κ env s)
    (hps : ps.map (·.eval κ env) = [n, N, K]) (hx : x.idx.eval κ env = ox * N)
    (hz : z.idx.eval κ env = oz * N) :
    Good NF (fun s' => Fits impl κ env s' ∧ RingOut N K s s' z.buf oz (n * (2 * K))
      (fun q => binaryDigit (rv N K s x.buf (ox + (q % (2 * K) / K * n + q / (2 * K)))) (q % K)))
      (Node.run impl κ H (.call ⟨GInvT, GInvT.tm⟩ ps [x] [z]) env s) := by
  refine ring_call impl κ H NF hc hsafe hs hK _ (fun cs => ?_) hz
  rw [hps]
  have hrd : (GInvT.inputs.zip [x]).map (fun q => rdRef κ s env q.2
      (q.1.count.eval 0 (GInvT.env [n, N, K]))) = [rdRef κ s env x (2 * n * N)] := by
    simp only [GInvT, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
      Size.eval, Component.env, lookup_cons_ite]
    simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]
  change GInvT.meaning _ _ cs = _
  rw [hrd]
  change [rlist N K (n * (2 * K)) fun q => binaryDigit (relems N K (rdRef κ s env x (2 * n * N)) (q % (2 * K) / K * n + q / (2 * K))) (q % K)] = _
  refine congrArg (fun l => [l]) (rlist_congr fun q hq => ?_)
  have h1 : q % (2 * K) / K < 2 := by
    rw [Nat.div_lt_iff_lt_mul hK]; have := Nat.mod_lt q (show 0 < 2 * K by omega); omega
  have h2 : q / (2 * K) < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  rw [relems_rdRef hx (Nat.mul_le_mul_right _
    (show q % (2 * K) / K * n + q / (2 * K) + 1 ≤ 2 * n by nlinarith))]

include hc hK in
theorem scaleG_ring {ps : List Size} {x y z : Ref} {mm ox oy oz : ℕ}
    (hsafe : Safe impl κ (.call ⟨ScaleG, ScaleG.tm⟩ ps [x, y] [z]) env) (hs : Fits impl κ env s)
    (hps : ps.map (·.eval κ env) = [mm, N, K]) (hx : x.idx.eval κ env = ox * N)
    (hy : y.idx.eval κ env = oy * N) (hz : z.idx.eval κ env = oz * N) :
    Good NF (fun s' => Fits impl κ env s' ∧ RingOut N K s s' z.buf oz (mm * (2 * K))
      (fun q => rv N K s x.buf (ox + q / (2 * K)) * rv N K s y.buf (oy + q % (2 * K) / K) *
        gad N K (q % K)))
      (Node.run impl κ H (.call ⟨ScaleG, ScaleG.tm⟩ ps [x, y] [z]) env s) := by
  refine ring_call impl κ H NF hc hsafe hs hK _ (fun cs => ?_) hz
  rw [hps]
  have hrd : (ScaleG.inputs.zip [x, y]).map (fun q => rdRef κ s env q.2
      (q.1.count.eval 0 (ScaleG.env [mm, N, K]))) = [rdRef κ s env x (mm * N), rdRef κ s env y (2 * N)] := by
    simp only [ScaleG, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
      Size.eval, Component.env, lookup_cons_ite]
    simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]
  change ScaleG.meaning _ _ cs = _
  rw [hrd]
  change [rlist N K (mm * (2 * K)) fun q => relems N K (rdRef κ s env x (mm * N)) (q / (2 * K)) * relems N K (rdRef κ s env y (2 * N)) (q % (2 * K) / K) * gad N K (q % K)] = _
  refine congrArg (fun l => [l]) (rlist_congr fun q hq => ?_)
  have h1 : q % (2 * K) / K < 2 := by
    rw [Nat.div_lt_iff_lt_mul hK]; have := Nat.mod_lt q (show 0 < 2 * K by omega); omega
  have h2 : q / (2 * K) < mm := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  rw [relems_rdRef hx (Nat.mul_le_mul_right _ (show q / (2 * K) + 1 ≤ mm by omega)),
    relems_rdRef hy (Nat.mul_le_mul_right _ (show q % (2 * K) / K + 1 ≤ 2 by omega))]

end Components

end Run

end SigabaNeo.Circuit.RingOps
