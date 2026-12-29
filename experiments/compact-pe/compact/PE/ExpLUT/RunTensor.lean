import PE.ExpLUT.RunKeyGenComponent
import PE.ExpLUT.RunDecRing

set_option linter.overlappingInstances false
set_option maxRecDepth 100000
namespace AdvancedCryptography.ExpLUT.Arch
open SigabaNeo SigabaNeo.Circuit

namespace Tensor

theorem next {N K r : ℕ} (a : Array ℕ) (f : ℕ → RR N K) :
    wr (wr a 0 (rlist N K r f)) (r*N) (rcoefs N K (f r)) =
      wr a 0 (rlist N K (r+1) f) := by
  have hp : (rlist N K r f).length = r*N := by simp
  simp only [wr, List.take_zero, List.nil_append, List.toList_toArray, Nat.zero_add,
    rlist_succ', List.length_append, hp]
  rw [List.take_left' hp, ← List.drop_drop, List.drop_left' hp, List.drop_drop]

theorem acc {N K r : ℕ} {P Q : List ℕ} {v : RR N K}
    (hp : P.length = r*N) (pos : 0 < K) :
    relems N K (P ++ rcoefs N K v ++ Q) r = v := by
  rw [relems, List.append_assoc, List.drop_left' hp, relem_rcoefs_append pos]

end Tensor

namespace Tensor

section Run
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))
variable {env : String → ℕ} {s : Store} {N K : ℕ}

def Keep (s t : Store) (z : String) : Prop :=
  ∀ b, b ∉ [z, "Ak"] → t.lookup b = s.lookup b

structure Apart (x : Ref) (z : String) : Prop where
  dest : z ≠ "Ak"
  left : x.buf ∉ [z, "Ak"]
  right : "VA" ∉ [z, "Ak"]

include hc in
theorem clearCell {d : Ref} (hsafe : Safe impl κ
    (.call ⟨RSub, RSub.tm⟩ [1,"N","K"] [d,d] [d]) env) (hs : Fits impl κ env s)
    (hN : env "N" = N) (hK : env "K" = K) :
    Good NF (fun u => Fits impl κ env u ∧ (∀ b, b ≠ d.buf → u.lookup b = s.lookup b) ∧
      ∀ a, s.lookup d.buf = some a →
        u.lookup d.buf = some (wr a (d.idx.eval κ env) (rcoefs N K 0)))
      (Node.run impl κ H (.call ⟨RSub, RSub.tm⟩ [1,"N","K"] [d,d] [d]) env s) := by
  refine call1_vals impl κ H NF hc hsafe hs (fun cs => ?_)
  change RSub.meaning _ _ cs = _
  rw [show ([1,"N","K"] : List Size).map (·.eval κ env) = [1,N,K] by
    simp [Size.eval,hN,hK], reads_RSub]
  change [rlist N K 1 fun r => relems N K (rdRef κ s env d (1*N)) r -
    relems N K (rdRef κ s env d (1*N)) r] = _
  simp [rlist]

include hc in
theorem addCell {d t : Ref} {r : ℕ} (hsafe : Safe impl κ
    (.call ⟨RAdd, RAdd.tm⟩ [1,"N","K"] [d,t] [d]) env) (hs : Fits impl κ env s)
    (hN : env "N" = N) (hK : env "K" = K)
    (hd : d.idx.eval κ env = r*N) (ht : t.idx.eval κ env = 0*N) :
    Good NF (fun u => Fits impl κ env u ∧ (∀ b, b ≠ d.buf → u.lookup b = s.lookup b) ∧
      ∀ a, s.lookup d.buf = some a →
        u.lookup d.buf = some (wr a (d.idx.eval κ env)
          (rcoefs N K (rv N K s d.buf r + rv N K s t.buf 0))))
      (Node.run impl κ H (.call ⟨RAdd, RAdd.tm⟩ [1,"N","K"] [d,t] [d]) env s) := by
  refine call1_vals impl κ H NF hc hsafe hs (fun cs => ?_)
  change RAdd.meaning _ _ cs = _
  rw [show ([1,"N","K"] : List Size).map (·.eval κ env) = [1,N,K] by
    simp [Size.eval,hN,hK], reads_RAdd]
  change [rlist N K 1 fun i => relems N K (rdRef κ s env d (1*N)) i +
    relems N K (rdRef κ s env t (1*N)) i] = _
  simp only [rlist, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [relems_rdRef hd (by simp), relems_rdRef ht (by simp), Nat.add_zero, Nat.add_zero]

/- The inner invariant records the actual coefficients of the running sum.
The suffix can contain arbitrary data, including noncanonical representatives. -/
include hc in
theorem runDotRow {x y : Ref} {cols : Size} {z : String} {r n o oy : ℕ}
    (safe : Safe impl κ (dotRow cols x y z) env) (hs : Fits impl κ env s)
    (hN : env "N" = N) (hK : env "K" = K) (pos : 0 < K)
    (hr : env "row" = r) (hn : cols.eval κ env = n) (dest : z ≠ "Ak")
    (left : x.buf ∉ [z, "Ak"]) (right : y.buf ∉ [z, "Ak"])
    (hx : ∀ c, x.idx.eval κ (bindVar env "col" c) = (o + (r*n+c))*N)
    (hy : ∀ c, y.idx.eval κ (bindVar env "col" c) = (oy+c)*N)
    {P T : List ℕ} (hp : P.length = r*N) (hz : s.lookup z = some (P ++ T).toArray) :
    Good NF (fun t => Fits impl κ env t ∧ Keep s t z ∧
      t.lookup z = some (P ++ rcoefs N K
        (∑ c ∈ Finset.range n, rv N K s x.buf (o + (r*n+c)) * rv N K s y.buf (oy+c))
        ++ T.drop N).toArray)
      (Node.run impl κ H (dotRow cols x y z) env s) := by
  obtain ⟨init, ⟨nb, loopSafe⟩, -⟩ := safe
  rw [dotRow, Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  refine good_bind NF (clearCell impl κ H NF hc init hs hN hK) fun u ⟨hu, ku, wu⟩ => ?_
  let value := fun k => ∑ c ∈ Finset.range k, rv N K s x.buf (o + (r*n+c)) * rv N K s y.buf (oy+c)
  let I := fun k t => Fits impl κ env t ∧ Keep s t z ∧
    t.lookup z = some (P ++ rcoefs N K (value k) ++ T.drop N).toArray
  have h0 : I 0 u := by
    refine ⟨hu, fun b hb => ku b (by simpa using (show b ≠ z from fun e => hb (by simp [e]))), ?_⟩
    have w := wu _ hz
    have hd : Index.eval κ env ⟨0, [("row","N")]⟩ = r*N := by
      simp [Index.eval, Size.eval, hr, hN, Nat.mul_comm]
    simp only [hd, wr, length_rcoefs_sf] at w
    rw [List.take_left' hp, ← List.drop_drop, List.drop_left' hp] at w
    simpa [value] using w
  have finish : I n = I (cols.eval κ env) := congrArg I hn.symm
  change Good NF (I n) _
  rw [finish]
  refine good_loop impl κ H NF I ?_ h0
  rintro c hc' t ⟨ht, kt, wt⟩
  obtain ⟨mulSafe, addSafe, -⟩ := loopSafe c hc'
  rw [Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  let e := bindVar env "col" c
  have en : e "N" = N := by simp [e, bindVar, hN]
  have ek : e "K" = K := by simp [e, bindVar, hK]
  have hd : Index.eval κ e ⟨0,[("row","N")]⟩ = r*N := by
    simp [e, Index.eval, Size.eval, bindVar, hr, hN, Nat.mul_comm]
  refine good_bind NF (vecMat_ring impl κ H NF hc pos mulSafe
    ((fits_bindVar impl κ c nb t).mpr ht) (mm := 1) (n := 1) (oy := oy+c) (oz := 0)
    (by simp [Size.eval, bindVar, hN, hK]) (hx c)
    (hy c) (by simp [Index.eval]))
    fun u' ⟨hu', ku', prod, _⟩ => ?_
  refine good_mono NF ?_ (addCell impl κ H NF hc addSafe hu' en ek hd (by simp [Index.eval]))
  rintro v ⟨hv, kv, wv⟩
  refine ⟨(fits_bindVar impl κ c nb v).mp hv, ?_, ?_⟩
  · intro b hb
    have h : b ≠ z ∧ b ≠ "Ak" := by simpa using hb
    exact (kv b h.1).trans ((ku' b h.2).trans (kt b hb))
  · have wz := (ku' z dest).trans wt
    have a : rv N K u' z r = value c := by
      rw [rv_of_lookup wz, List.toList_toArray]
      exact acc hp pos
    have p := prod 0 (by decide)
    simp only [Finset.sum_range_one, Nat.add_zero, Nat.zero_mul] at p
    rw [rv_congr (kt _ left), rv_congr (kt _ right)] at p
    have w := wv _ wz
    change v.lookup z = some (wr _ (Index.eval κ e ⟨0,[("row","N")]⟩)
      (rcoefs N K (rv N K u' z r + rv N K u' "Ak" 0))) at w
    rw [hd, a, p, wr_mid _ _ _ _ _ hp.symm (by simp)] at w
    simpa only [value, Finset.sum_range_succ] using w

include hc in
theorem runRow {x : Ref} {z : String} {r n o : ℕ}
    (safe : Safe impl κ (tensorRow x z) env) (hs : Fits impl κ env s)
    (hN : env "N" = N) (hK : env "K" = K) (pos : 0 < K)
    (hr : env "row" = r) (hn : env "G4" = n) (sep : Apart x z)
    (hx : ∀ c, x.idx.eval κ (bindVar env "col" c) = (o + (r*n+c))*N)
    {P T : List ℕ} (hp : P.length = r*N) (hz : s.lookup z = some (P ++ T).toArray) :
    Good NF (fun t => Fits impl κ env t ∧ Keep s t z ∧
      t.lookup z = some (P ++ rcoefs N K
        (∑ c ∈ Finset.range n, rv N K s x.buf (o + (r*n+c)) * rv N K s "VA" c)
        ++ T.drop N).toArray)
      (Node.run impl κ H (tensorRow x z) env s) := by
  simpa only [tensorRow, Nat.zero_add] using runDotRow impl κ H NF hc (cols := "G4") (y := ⟨"VA", ⟨0, [("col", "N")]⟩⟩)
    (oy := 0) safe hs hN hK pos hr hn sep.dest sep.left sep.right hx
    (by intro c; simp [Index.eval, Size.eval, bindVar, hN, Nat.mul_comm]) hp hz

def product (N K n o : ℕ) (s : Store) (x : Ref) (r : ℕ) : RR N K :=
  ∑ c ∈ Finset.range n, rv N K s x.buf (o + (r*n+c)) * rv N K s "VA" c

def Done (N K : ℕ) (s t : Store) (z : String) (f : ℕ → RR N K) (k : ℕ) : Prop :=
  Keep s t z ∧ (0 < k → ∃ a, s.lookup z = some a) ∧
  t.lookup z = (s.lookup z).map (fun a => wr a 0 (rlist N K k f))

theorem Done.read {N K : ℕ} {s t : Store} {z : String} {f : ℕ → RR N K} {k : ℕ}
    (h : Done N K s t z f k) (pos : 0 < K) (r : ℕ) (hr : r < k) :
    rv N K t z r = f r := by
  obtain ⟨a,ha⟩ := h.2.1 (by omega)
  have w := h.2.2
  rw [ha, Option.map_some] at w
  rw [rv_of_lookup w]
  simp only [wr, List.take_zero, List.nil_append, List.toList_toArray]
  refine Eq.trans ?_ (relems_rlist pos f hr)
  apply relems_congr
  intro i hi
  apply List.getD_append
  rw [length_rlist_sf]
  have := Nat.mul_le_mul_right N hr
  rw [Nat.succ_mul] at this
  omega

def dotAt (N K n o oy : ℕ) (s : Store) (x y : Ref) (r : ℕ) : RR N K :=
  ∑ c ∈ Finset.range n, rv N K s x.buf (o + (r*n+c)) * rv N K s y.buf (oy+c)

include hc in
theorem runDots {x y : Ref} {cols : Size} {z : String} {rows : Size} {mm n o oy : ℕ}
    (safe : Safe impl κ (.loop "row" rows (dotRow cols x y z)) env) (hs : Fits impl κ env s)
    (hN : env "N" = N) (hK : env "K" = K) (pos : 0 < K)
    (hm : rows.eval κ env = mm) (hn : ∀ r, cols.eval κ (bindVar env "row" r) = n) (dest : z ≠ "Ak")
    (left : x.buf ∉ [z, "Ak"]) (right : y.buf ∉ [z, "Ak"])
    (hx : ∀ r c, x.idx.eval κ (bindVar (bindVar env "row" r) "col" c) =
      (o + (r*n+c))*N)
    (hy : ∀ r c, y.idx.eval κ (bindVar (bindVar env "row" r) "col" c) = (oy+c)*N) :
    Good NF (fun t => Fits impl κ env t ∧ Done N K s t z (dotAt N K n o oy s x y) mm)
      (Node.run impl κ H (.loop "row" rows (dotRow cols x y z)) env s) := by
  subst mm
  obtain ⟨nb, body⟩ := safe
  let f := dotAt N K n o oy s x y
  refine good_loop impl κ H NF (fun k t => Fits impl κ env t ∧ Done N K s t z f k) ?_ ?_
  · rintro r hr t ⟨ht, kt, _, wt⟩
    have ht' := (fits_bindVar impl κ r nb t).mpr ht
    obtain ⟨first, _⟩ := body r hr
    obtain ⟨B,hB,_⟩ := (bufOK_iff _ _).mp (first.2.2.1 _ (List.Mem.head _))
    obtain ⟨a',ha',_⟩ := ht' z B hB
    obtain ⟨a,ha⟩ : ∃ a, s.lookup z = some a := by
      cases h : s.lookup z with
      | none => rw [h, Option.map_none, ha'] at wt; contradiction
      | some a => exact ⟨a, rfl⟩
    rw [ha, Option.map_some] at wt
    simp only [wr, List.take_zero, List.nil_append, Nat.zero_add, length_rlist_sf] at wt
    refine good_mono NF ?_ (runDotRow impl κ H NF hc (body r hr) ht'
      (by simpa [bindVar] using hN) (by simpa [bindVar] using hK) pos
      (r := r) (n := n) (by simp [bindVar]) (hn r) dest left right (hx r) (hy r)
      (by simp) wt)
    rintro v ⟨hv, kv, wv⟩
    refine ⟨(fits_bindVar impl κ r nb v).mp hv,
      fun b hb => (kv b hb).trans (kt b hb), fun _ => ⟨a,ha⟩, ?_⟩
    have val : dotAt N K n o oy t x y r = f r := by
      simp only [f, dotAt, rv_congr (kt _ left), rv_congr (kt _ right)]
    change v.lookup z = some (rlist N K r f ++ rcoefs N K (dotAt N K n o oy t x y r) ++
      (a.toList.drop (r*N)).drop N).toArray at wv
    rw [wv, val, ha, Option.map_some]
    simp only [wr, List.take_zero, List.nil_append, Nat.zero_add, length_rlist_sf,
      rlist_succ', List.length_append, length_rcoefs_sf, List.drop_drop]
  · refine ⟨hs, fun _ _ => rfl, by simp, ?_⟩
    cases h : s.lookup z <;> simp [wr]

include hc in
theorem run {x : Ref} {z : String} {rows : Size} {mm n o : ℕ}
    (safe : Safe impl κ (tensorRows rows x z) env) (hs : Fits impl κ env s)
    (hN : env "N" = N) (hK : env "K" = K) (pos : 0 < K)
    (hm : rows.eval κ env = mm) (hn : env "G4" = n) (sep : Apart x z)
    (hx : ∀ r c, x.idx.eval κ (bindVar (bindVar env "row" r) "col" c) =
      (o + (r*n+c))*N) :
    Good NF (fun t => Fits impl κ env t ∧ Done N K s t z (product N K n o s x) mm)
      (Node.run impl κ H (tensorRows rows x z) env s) := by
  have eq : dotAt N K n o 0 s x ⟨"VA", ⟨0, [("col", "N")]⟩⟩ = product N K n o s x := by
    funext r
    simp only [dotAt, product, Nat.zero_add]
  simpa only [tensorRows, tensorRow, eq] using
    runDots impl κ H NF hc (cols := "G4") (y := ⟨"VA", ⟨0, [("col", "N")]⟩⟩)
      (rows := rows) (oy := 0) safe hs hN hK pos hm
      (by intro r; simp [Size.eval, bindVar, hn]) sep.dest sep.left sep.right hx
      (by intro r c; simp [Index.eval, Size.eval, bindVar, hN, Nat.mul_comm])

include hc in
/-- Exact ciphertext product in the indexing convention of MatMulT with p = 1. -/
theorem ctResult {x z : String} {y : Ref} {n oy : ℕ}
    (safe : Safe impl κ (ctRows x y z) env) (hs : Fits impl κ env s)
    (hN : env "N" = N) (hK : env "K" = K) (pos : 0 < K) (hn : env "C2" = n)
    (dest : z ≠ "Ak") (left : x ∉ [z, "Ak"]) (right : y.buf ∉ [z, "Ak"])
    (hy : ∀ r c, y.idx.eval κ (bindVar (bindVar env "row" r) "col" c) = (oy+c)*N) :
    Good NF (fun t => Fits impl κ env t ∧ Keep s t z ∧
      ∀ r < n * 1, rv N K t z (0 + r) =
        ∑ c ∈ Finset.range n, rv N K s x (0 + (r / 1 * n + c)) *
          rv N K s y.buf (oy + (r % 1 * n + c)))
      (Node.run impl κ H (ctRows x y z) env s) := by
  unfold ctRows at safe ⊢
  refine good_mono NF ?_ (runDots impl κ H NF hc (o := 0) (n := n) (mm := n)
    safe hs hN hK pos hn (by intro r; simp [Size.eval, bindVar, hn]) dest left right
    (by intro r c; simp [Index.eval, Size.eval, bindVar, hn, hN]; ring) hy)
  rintro t ⟨ht,h⟩
  refine ⟨ht, h.1, fun r hr => ?_⟩
  simpa only [dotAt, Nat.zero_add, Nat.div_one, Nat.mod_one, Nat.zero_mul] using
    h.read pos r (by simpa using hr)

end Run
end Tensor

namespace Tensor
section Bridge

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))
variable {env : String → ℕ} {s : Store} {N K : ℕ}

/- The ring view used by the two Dec blocks. -/
include hc in
theorem ringResult {x : Ref} {z : String} {rows : Size} {mm n ox : ℕ}
    (safe : Safe impl κ (tensorRows rows x z) env) (hs : Fits impl κ env s)
    (hN : env "N" = N) (hK : env "K" = K) (pos : 0 < K)
    (hm : rows.eval κ env = mm) (hn : env "G4" = n) (sep : Apart x z)
    (hx : ∀ r c, x.idx.eval κ (bindVar (bindVar env "row" r) "col" c) =
      (ox + (r*n+c))*N) :
    Good NF (fun t => Fits impl κ env t ∧ Keep s t z ∧
      ∀ r < mm * 1, rv N K t z (0 + r) =
        ∑ c ∈ Finset.range n, rv N K s x.buf (ox + (r / 1 * n + c)) *
          rv N K s "VA" (0 + (r % 1 * n + c)))
      (Node.run impl κ H (tensorRows rows x z) env s) := by
  refine good_mono NF ?_ (run impl κ H NF hc safe hs hN hK pos hm hn sep hx)
  rintro t ⟨ht,h⟩
  refine ⟨ht, h.1, fun r hr => ?_⟩
  simp only [Nat.mul_one, Nat.zero_add, Nat.div_one, Nat.mod_one, Nat.zero_mul] at *
  exact h.read pos r hr

/- Use an existing specification of the old block to identify the exact array write. -/
include hc in
theorem writeResult {x : Ref} {z : String} {rows : Size} {mm n ox : ℕ}
    (safe : Safe impl κ (tensorRows rows x z) env) (hs : Fits impl κ env s)
    (hN : env "N" = N) (hK : env "K" = K) (pos : 0 < K)
    (hm : rows.eval κ env = mm) (hn : env "G4" = n) (sep : Apart x z)
    (hx : ∀ r c, x.idx.eval κ (bindVar (bindVar env "row" r) "col" c) =
      (ox + (r*n+c))*N)
    {a b : Ref} (ha : a.buf = x.buf) (hb : b.buf = "VA")
    (ia : a.idx.eval κ env = ox*N) (ib : b.idx.eval κ env = 0*N)
    {g : ℕ → RR N K}
    (hy : ∀ cs, MatMulT.meaning (([rows, "G4", 1, "N", "K"] : List Size).map (·.eval κ env))
      ((MatMulT.inputs.zip [a, b]).map fun q => rdRef κ s env q.2
        (q.1.count.eval 0 (MatMulT.env (([rows, "G4", 1, "N", "K"] : List Size).map (·.eval κ env))))) cs =
      [rlist N K mm g]) :
    Good NF (fun t => Fits impl κ env t ∧ Keep s t z ∧
      ∀ arr, s.lookup z = some arr → t.lookup z = some (wr arr 0 (rlist N K mm g)))
      (Node.run impl κ H (tensorRows rows x z) env s) := by
  refine good_mono NF ?_ (run impl κ H NF hc safe hs hN hK pos hm hn sep hx)
  rintro t ⟨ht,h⟩
  refine ⟨ht,h.1, fun arr e => ?_⟩
  have he := hy []
  rw [show ([rows, "G4", 1, "N", "K"] : List Size).map (·.eval κ env) = [mm,n,1,N,K] by
    simp [Size.eval, hm, hn, hN, hK], reads_MatMulT] at he
  change [rlist N K (mm * 1) fun r => ∑ c ∈ Finset.range n,
    relems N K (rdRef κ s env a (mm*n*N)) (r / 1 * n + c) *
    relems N K (rdRef κ s env b (1*n*N)) (r % 1 * n + c)] = _ at he
  simp only [Nat.mul_one, Nat.div_one, Nat.mod_one, Nat.zero_mul, Nat.zero_add,
    Nat.one_mul, List.cons.injEq, and_true] at he
  rw [h.2.2, e, Option.map_some, ← he]
  congr 2
  apply rlist_congr
  intro r hr
  unfold product
  refine Finset.sum_congr rfl fun c hc' => ?_
  have hcol := Finset.mem_range.mp hc'
  have hrow := Nat.mul_le_mul_right n hr
  rw [Nat.succ_mul] at hrow
  rw [relems_rdRef ia (Nat.mul_le_mul_right N (by omega)),
    relems_rdRef ib (Nat.mul_le_mul_right N hcol), ha, hb, Nat.zero_add]

end Bridge
end Tensor

end AdvancedCryptography.ExpLUT.Arch
