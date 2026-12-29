import PE.ExpLUT.RunKeyBad

/-!
# Buffers of ring elements, for the run of `keyGen`

A buffer of `n` ring elements holds `rlist N K n f` (the canonical coefficients of `f 0, …,
f (n − 1)`). Reads at ring boundaries give `rlist` of a shifted function (`slice_rlist`), the Components
read the ring elements back (`relems_rlist_RunKeyGenBuf`), and writes at ring boundaries patch the function
(`wr_rlist`).

* `call1_vals`: a call with one output, its value written;
* `good_loop`: a loop with an invariant indexed by the iteration count.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit Cslib

/-! ### Lists of ring elements -/

section RList

variable {N K : ℕ}

@[simp] theorem length_rcoefs' (a : RR N K) : (rcoefs N K a).length = N := by simp [rcoefs]

@[simp] theorem rlist_zero' (f : ℕ → RR N K) : rlist N K 0 f = [] := by simp [rlist]

theorem rlist_add (n m : ℕ) (f : ℕ → RR N K) :
    rlist N K (n + m) f = rlist N K n f ++ rlist N K m (fun r => f (n + r)) := by
  simp only [rlist, List.range_add, List.flatMap_append, List.flatMap_map]

theorem rlist_congr {n : ℕ} {f g : ℕ → RR N K} (h : ∀ r < n, f r = g r) :
    rlist N K n f = rlist N K n g := by
  simp only [rlist]
  exact List.flatMap_congr fun r hr => by rw [h r (List.mem_range.mp hr)]

theorem rlist_succ' (n : ℕ) (f : ℕ → RR N K) :
    rlist N K (n + 1) f = rlist N K n f ++ rcoefs N K (f n) := by
  rw [rlist_add]; simp [rlist]

theorem drop_rlist {n o : ℕ} (f : ℕ → RR N K) (h : o ≤ n) :
    (rlist N K n f).drop (o * N) = rlist N K (n - o) (fun r => f (o + r)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [rlist_add, List.drop_left' (by simp), Nat.add_sub_cancel_left]

theorem take_rlist {n m : ℕ} (f : ℕ → RR N K) (h : m ≤ n) :
    (rlist N K n f).take (m * N) = rlist N K m f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [rlist_add, List.take_left' (by simp)]

/-- **A slice at ring boundaries.** -/
theorem slice_rlist {n o m : ℕ} (f : ℕ → RR N K) (h : o + m ≤ n) :
    ((rlist N K n f).drop (o * N)).take (m * N) = rlist N K m (fun r => f (o + r)) := by
  rw [drop_rlist f (by omega), take_rlist _ (by omega)]

theorem neZero_modQ' {K : ℕ} (hK : 0 < K) : NeZero (modQ K) :=
  ⟨by have := Nat.one_lt_two_pow (n := K) (by omega); simp only [modQ]; omega⟩

theorem relem_rcoefs_append (hK : 0 < K) (a : RR N K) (ys : List ℕ) :
    relem N K (rcoefs N K a ++ ys) = a := by
  have := neZero_modQ' hK
  apply Negacyclic.ext
  funext i
  have hq : (a.coeffs i).val < 2 ^ K := (ZMod.val_lt _).trans_le (Nat.sub_le _ _)
  simp only [relem, Negacyclic.coeffs_ofCoeffs, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (show (i : ℕ) < (rcoefs N K a).length by simp)]
  simp [rcoefs, Nat.mod_eq_of_lt hq]

/-- **The Components read back the ring elements.** -/
theorem relems_rlist_RunKeyGenBuf (hK : 0 < K) {n r : ℕ} (f : ℕ → RR N K) (hr : r < n) :
    relems N K (rlist N K n f) r = f r := by
  unfold relems
  rw [drop_rlist f hr.le]
  obtain ⟨m, hm⟩ : ∃ m, n - r = m + 1 := ⟨n - r - 1, by omega⟩
  rw [hm, show m + 1 = 1 + m by omega, rlist_add]
  simp only [rlist, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Nat.add_zero]
  exact relem_rcoefs_append hK _ _

/-- A function patched on `[o, o + m)`. -/
def patch {α : Type*} (f : ℕ → α) (o m : ℕ) (g : ℕ → α) : ℕ → α :=
  fun r => if o ≤ r ∧ r < o + m then g (r - o) else f r

theorem patch_in {α : Type*} (f : ℕ → α) {o m : ℕ} (g : ℕ → α) {r : ℕ} (h1 : o ≤ r)
    (h2 : r < o + m) : patch f o m g r = g (r - o) := by
  simp [patch, h1, h2]

theorem patch_out {α : Type*} (f : ℕ → α) {o m : ℕ} (g : ℕ → α) {r : ℕ} (h : r < o ∨ o + m ≤ r) :
    patch f o m g r = f r := by
  unfold patch; rw [if_neg]; omega

/-- **A write at ring boundaries.** -/
theorem wr_rlist {n o m : ℕ} (f g : ℕ → RR N K) (h : o + m ≤ n) :
    wr (rlist N K n f).toArray (o * N) (rlist N K m g) = (rlist N K n (patch f o m g)).toArray := by
  obtain ⟨k, rfl⟩ : ∃ k, n = o + m + k := ⟨n - (o + m), by omega⟩
  simp only [wr, List.toList_toArray, length_rlist_sf]
  rw [take_rlist f (by omega), show o * N + m * N = (o + m) * N by rw [Nat.add_mul],
    drop_rlist f le_self_add, Nat.add_sub_cancel_left, rlist_add, rlist_add o]
  congr 2
  · congr 1
    · exact rlist_congr fun r hr => (patch_out f g (Or.inl hr)).symm
    · exact rlist_congr fun r hr => by rw [patch_in f g (by omega) (by omega)]; congr 1; omega
  · exact rlist_congr fun r _ => (patch_out f g (Or.inr (by omega))).symm

/-- A whole buffer written. -/
theorem wr_rlist_all {n : ℕ} (f g : ℕ → RR N K) :
    wr (rlist N K n f).toArray 0 (rlist N K n g) = (rlist N K n g).toArray := by
  rw [wr_all _ _ (by simp)]

theorem patch_all {α : Type*} (f g : ℕ → α) (n : ℕ) {r : ℕ} (hr : r < n) :
    patch f 0 n g r = g r := by
  rw [patch_in f g (Nat.zero_le _) (by omega), Nat.sub_zero]

end RList

/-! ### Stores holding ring elements -/

/-- The buffer `b` of the store holds the `n` ring elements `f`. -/
def HasR (N K : ℕ) (s : Store) (b : String) (n : ℕ) (f : ℕ → RR N K) : Prop :=
  s.lookup b = some (rlist N K n f).toArray

theorem hasR_congr {N K : ℕ} {s : Store} {b : String} {n : ℕ} {f g : ℕ → RR N K}
    (h : HasR N K s b n f) (hfg : ∀ r < n, f r = g r) : HasR N K s b n g := by
  unfold HasR at *; rw [h, rlist_congr hfg]

/-- **The elements a reference reads** from a buffer of ring elements, at a ring boundary. -/
theorem rdRef_hasR {N K : ℕ} {κ : ℕ} {s : Store} {env : String → ℕ} {r : Ref} {n o m : ℕ}
    {f : ℕ → RR N K} (h : HasR N K s r.buf n f) (hi : r.idx.eval κ env = o * N) (hom : o + m ≤ n) :
    rdRef κ s env r (m * N) = rlist N K m (fun q => f (o + q)) := by
  unfold rdRef; rw [h, hi]; simp only [Option.getD_some, List.toList_toArray]
  exact slice_rlist f hom

/-- The value a call wrote, at a ring boundary. -/
theorem hasR_wr {N K : ℕ} {s s' : Store} {b : String} {n o m : ℕ} {f g : ℕ → RR N K}
    (h : HasR N K s b n f) (h' : ∀ a, s.lookup b = some a → s'.lookup b = some (wr a (o * N) (rlist N K m g)))
    (hom : o + m ≤ n) : HasR N K s' b n (patch f o m g) := by
  unfold HasR; rw [h' _ h, wr_rlist f g hom]

/-- A whole buffer written. -/
theorem hasR_full {N K : ℕ} {s s' : Store} {b : String} {n : ℕ} {g : ℕ → RR N K} {a : Array ℕ}
    (ha : s.lookup b = some a) (hz : a.size = n * N)
    (h' : ∀ a, s.lookup b = some a → s'.lookup b = some (wr a 0 (rlist N K n g))) :
    HasR N K s' b n g := by
  unfold HasR; rw [h' a ha, wr_all _ _ (by simp [hz])]

theorem rcoefs_zero' {N K : ℕ} : rcoefs N K 0 = List.replicate N 0 := by
  simp [rcoefs, List.ofFn_const]

/-- **Zeros are zero ring elements.** -/
theorem rlist_zero_eq {N K : ℕ} (n : ℕ) : rlist N K n (0 : ℕ → RR N K) = List.replicate (n * N) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rlist_succ', ih, Pi.zero_apply, rcoefs_zero', Nat.succ_mul, List.replicate_add]

/-- A buffer of zeros holds zero ring elements. -/
theorem hasR_zeros {N K : ℕ} {s : Store} {b : String} {n : ℕ}
    (h : s.lookup b = some (Array.replicate (n * N) 0)) : HasR N K s b n 0 := by
  unfold HasR; rw [h, rlist_zero_eq, Array.replicate_eq_toArray_replicate]

/-! ### Calls with one output, and loops -/

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- **A call with one output**, with the value it writes. -/
theorem call1_vals {op : Op} {ps : List Size} {ins : List Ref} {out : Ref} {env : String → ℕ}
    {s : Store} (hsafe : Safe impl κ (.call op ps ins [out]) env) (hs : Fits impl κ env s)
    {Y : List ℕ}
    (hY : ∀ cs, op.component.meaning (ps.map (·.eval κ env))
          ((op.component.inputs.zip ins).map fun q => rdRef κ s env q.2
            (q.1.count.eval 0 (op.component.env (ps.map (·.eval κ env))))) cs = [Y]) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ out.buf → s'.lookup c = s.lookup c) ∧
      ∀ a, s.lookup out.buf = some a → s'.lookup out.buf = some (wr a (out.idx.eval κ env) Y))
      (Node.run impl κ H (.call op ps ins [out]) env s) := by
  refine good_mono NF ?_ (good_call_vals impl κ H NF hc hsafe hs (by simp))
  rintro s' ⟨hs', hk, cs, hv⟩
  refine ⟨hs', fun c hc => hk c (by simpa using hc), fun a ha => ?_⟩
  rw [hY cs] at hv
  obtain ⟨a', ha', h'⟩ := hv (out, Y) (by simp)
  rw [ha] at ha'; cases ha'; exact h'

include hc in
/-- **A copy**, with the value it writes. -/
theorem copy_vals {d src : Ref} {c : Size} {env : String → ℕ} {s : Store}
    (hsafe : Safe impl κ (.copy d src c) env) (hs : Fits impl κ env s) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ x, x ≠ d.buf → s'.lookup x = s.lookup x) ∧
      ∀ a, s.lookup d.buf = some a →
        s'.lookup d.buf = some (wr a (d.idx.eval κ env) (rdRef κ s env src (c.eval κ env))))
      (Node.run impl κ H (.copy d src c) env s) := by
  obtain ⟨b1, hb1, h1⟩ := (bufOK_iff _ _).mp hsafe
  obtain ⟨b2, hb2, hi1, hi2, hw⟩ := (bufOK_iff _ _).mp h1
  obtain ⟨a1, ha1, -, haw, hrd⟩ := readRef_fits impl κ (m := m) hs hb1 hi1
  obtain ⟨a2, ha2, hsz2, -⟩ := hs d.buf b2 hb2
  rw [Node.run_copy, hrd, LawfulFailure.pure_eq, pure_bind]
  have hl : d.idx.eval κ env + ((a1.toList.drop (src.idx.eval κ env)).take (c.eval κ env)).length ≤
      a2.size := by
    rw [hsz2]; exact le_trans (by simp) hi2
  have hw' : ∀ y ∈ (a1.toList.drop (src.idx.eval κ env)).take (c.eval κ env),
      y < 2 ^ b2.width.eval κ env := fun y hy =>
    lt_of_lt_of_le (haw y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
      (Nat.pow_le_pow_right (by norm_num) hw)
  rw [writeRef_eq impl κ ha2 hb2 hl hw', LawfulFailure.pure_eq]
  refine good_pure NF ⟨fits_put impl κ hs hb2 ha2 hl hw', fun x hx => lookup_put_ne' _ _ _ _ hx,
    fun a ha => ?_⟩
  rw [ha2] at ha; cases ha
  rw [lookup_put_self' s _ _ (by rw [ha2]; rfl)]
  simp [rdRef, ha1]

/-- **A loop with an indexed invariant.** -/
theorem good_loop {i : String} {n : Size} {b : Node} {env : String → ℕ} {s : Store}
    (I : ℕ → Store → Prop)
    (hstep : ∀ k < n.eval κ env, ∀ s, I k s → Good NF (I (k + 1)) (Node.run impl κ H b (bindVar env i k) s))
    (h0 : I 0 s) :
    Good NF (I (n.eval κ env)) (Node.run impl κ H (.loop i n b) env s) := by
  rw [Node.run_loop]
  suffices key : ∀ k ≤ n.eval κ env, Good NF (I k)
      ((List.range k).foldlM (fun s k => b.run impl κ H (bindVar env i k) s) s) from key _ le_rfl
  intro k
  induction k with
  | zero => intro _; simpa using good_pure NF h0
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldlM_append]
    refine good_bind NF (ih (by omega)) fun s' hs' => ?_
    simpa using hstep k (by omega) s' hs'

end Run

end AdvancedCryptography.ExpLUT.Arch
