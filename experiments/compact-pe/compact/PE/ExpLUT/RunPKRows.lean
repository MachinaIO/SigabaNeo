import PE.ExpLUT.RunTensor

noncomputable section
set_option linter.overlappingInstances false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AdvancedCryptography.ExpLUT.Arch
open SigabaNeo SigabaNeo.Circuit

namespace PKRows

structure Apart (x y z : String) : Prop where
  dest : z ≠ "Ak"
  left : x ∉ [z, "Ak"]
  right : y ∉ [z, "Ak"]

def value (N K n ox : ℕ) (s : Store) (x y : String) (q : ℕ) : RR N K :=
  ∑ c ∈ Finset.range n, rv N K s x (ox + (q/n*n+c)) * rv N K s y (q%n*n+c)

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))
variable {env : String → ℕ} {s : Store} {N K n ox oz : ℕ}
  {x y z : String} {xb zb : Size}

include hc in
theorem cell {r j : ℕ} (safe : Safe impl κ (pkCell x y z xb zb) env)
    (hs : Fits impl κ env s) (hN : env "N" = N) (hK : env "K" = K) (pos : 0 < K)
    (hn : env "C2" = n) (hr : env "row" = r) (hj : env "k" = j) (sep : Apart x y z)
    (hx : ∀ c, xb.eval κ (bindVar env "col" c) = ox*N)
    (hz : zb.eval κ env = oz*N) (hz' : ∀ c, zb.eval κ (bindVar env "col" c) = oz*N)
    {P T : List ℕ} (hp : P.length = (oz + (r*n+j))*N) (ha : s.lookup z = some (P ++ T).toArray) :
    Good NF (fun t => Fits impl κ env t ∧ Tensor.Keep s t z ∧
      t.lookup z = some (P ++ rcoefs N K
        (∑ c ∈ Finset.range n, rv N K s x (ox + (r*n+c)) * rv N K s y (j*n+c))
        ++ T.drop N).toArray)
      (Node.run impl κ H (pkCell x y z xb zb) env s) := by
  obtain ⟨init, ⟨nb, loopSafe⟩, -⟩ := safe
  rw [pkCell, Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  refine good_bind NF (Tensor.clearCell impl κ H NF hc init hs hN hK) fun u ⟨hu, ku, wu⟩ => ?_
  let f := fun k => ∑ c ∈ Finset.range k, rv N K s x (ox + (r*n+c)) * rv N K s y (j*n+c)
  let I := fun k t => Fits impl κ env t ∧ Tensor.Keep s t z ∧
    t.lookup z = some (P ++ rcoefs N K (f k) ++ T.drop N).toArray
  have h0 : I 0 u := by
    refine ⟨hu, fun b hb => ku b (show b ≠ z from fun e => hb (by simp [e])), ?_⟩
    have w := wu _ ha
    have hd : Index.eval κ env ⟨zb,[("row", .mul "C2" "N"), ("k","N")]⟩ =
        (oz + (r*n+j))*N := by
      simp [Index.eval, Size.eval, hr, hj, hN, hn, hz]; ring
    simp only [hd, wr, length_rcoefs_sf] at w
    rw [List.take_left' hp, ← List.drop_drop, List.drop_left' hp] at w
    simpa [f] using w
  have finish : I n = I (Size.eval κ env "C2") := congrArg I hn.symm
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
  have hd : Index.eval κ e ⟨zb,[("row", .mul "C2" "N"), ("k","N")]⟩ =
      (oz + (r*n+j))*N := by
    simp only [Index.eval, e, hz']
    simp [Size.eval, bindVar, hr, hj, hN, hn]; ring
  refine good_bind NF (vecMat_ring impl κ H NF hc pos mulSafe
    ((fits_bindVar impl κ c nb t).mpr ht) (N := N) (mm := 1) (n := 1) (ox := ox + (r*n+c))
    (oy := j*n+c) (oz := 0) (by simp [Size.eval, bindVar, hN, hK])
    (by simp only [Index.eval, hx]; simp [Size.eval, bindVar, hN, hn, hr]; ring)
    (by simp [Index.eval, Size.eval, bindVar, hN, hn, hj]; ring) (by simp [Index.eval]))
    fun u' ⟨hu', ku', prod, _⟩ => ?_
  refine good_mono NF ?_ (Tensor.addCell impl κ H NF hc addSafe hu' en ek hd (by simp [Index.eval]))
  rintro v ⟨hv, kv, wv⟩
  refine ⟨(fits_bindVar impl κ c nb v).mp hv, ?_, ?_⟩
  · intro b hb
    have h : b ≠ z ∧ b ≠ "Ak" := by simpa using hb
    exact (kv b h.1).trans ((ku' b h.2).trans (kt b hb))
  · have wz := (ku' z sep.dest).trans wt
    have a : rv N K u' z (oz + (r*n+j)) = f c := by
      rw [rv_of_lookup wz, List.toList_toArray]
      exact Tensor.acc hp pos
    have p := prod 0 (by decide)
    simp only [Finset.sum_range_one, Nat.add_zero, Nat.zero_mul] at p
    rw [rv_congr (kt _ sep.left), rv_congr (kt _ sep.right)] at p
    have w := wv _ wz
    change v.lookup z = some (wr _ (Index.eval κ e ⟨zb,[("row", .mul "C2" "N"), ("k","N")]⟩)
      (rcoefs N K (rv N K u' z (oz + (r*n+j)) + rv N K u' "Ak" 0))) at w
    rw [hd, a, p, wr_mid _ _ _ _ _ hp.symm (by simp)] at w
    simpa only [f, Finset.sum_range_succ] using w

/-- The last output is in bounds by safety of its initial subtraction. -/
theorem capacity (safe : Safe impl κ (pkRows x y z xb zb) env) (hs : Fits impl κ env s)
    (hN : env "N" = N) (hn : env "C2" = n) (hn0 : 0 < n)
    (hz : ∀ r j, zb.eval κ (bindVar (bindVar env "row" r) "k" j) = oz*N) :
    ∃ a, s.lookup z = some a ∧ oz*N + 2*n*N ≤ a.size := by
  obtain ⟨nr, br⟩ := safe
  obtain ⟨nj, bj⟩ := br 1 (by change 1 < 2; decide)
  let e := bindVar (bindVar env "row" 1) "k" (n-1)
  have ht : Fits impl κ e s := (fits_bindVar impl κ _ nj s).mpr ((fits_bindVar impl κ _ nr s).mpr hs)
  obtain ⟨init, _⟩ := bj (n-1) (by simp [Size.eval, bindVar, hn]; omega)
  obtain ⟨b,hb,hl,_⟩ := (bufOK_iff _ _).mp (init.2.2.1 _ (List.Mem.head _))
  obtain ⟨a,ha,sz,_⟩ := ht z b hb
  refine ⟨a, ha, ?_⟩
  rw [sz]
  change Index.eval κ e ⟨zb,[("row",.mul "C2" "N"),("k","N")]⟩ +
    1 * e "N" ≤ b.length.eval κ e at hl
  simp only [Index.eval, e, hz] at hl
  simp [Size.eval, bindVar, hn, hN] at hl
  have hp := congrArg (fun t => t*N) (Nat.sub_add_cancel hn0)
  unfold e
  nlinarith

structure Bases (κ : ℕ) (env : String → ℕ) (xb zb : Size) (N ox oz : ℕ) : Prop where
  left : ∀ r j c, xb.eval κ (bindVar (bindVar (bindVar env "row" r) "k" j) "col" c) = ox*N
  init : ∀ r j, zb.eval κ (bindVar (bindVar env "row" r) "k" j) = oz*N
  dest : ∀ r j c, zb.eval κ (bindVar (bindVar (bindVar env "row" r) "k" j) "col" c) = oz*N

include hc in
theorem run (safe : Safe impl κ (pkRows x y z xb zb) env) (hs : Fits impl κ env s)
    (hN : env "N" = N) (hK : env "K" = K) (pos : 0 < K)
    (hn : env "C2" = n) (hn0 : 0 < n) (sep : Apart x y z)
    (bases : Bases κ env xb zb N ox oz) :
    Good NF (fun t => Fits impl κ env t ∧ Tensor.Keep s t z ∧
      ∃ a, s.lookup z = some a ∧ oz*N + 2*n*N ≤ a.size ∧
        t.lookup z = some (wr a (oz*N) (rlist N K (2*n) (value N K n ox s x y))))
      (Node.run impl κ H (pkRows x y z xb zb) env s) := by
  obtain ⟨a,ha,bound⟩ := capacity impl κ safe hs hN hn hn0 bases.init
  let f := value N K n ox s x y
  let I := fun q t => Fits impl κ env t ∧ Tensor.Keep s t z ∧
    t.lookup z = some (wr a (oz*N) (rlist N K q f))
  have start : I (0*n) s := by
    refine ⟨hs, fun _ _ => rfl, ?_⟩
    simp [ha, wr, rlist]
  unfold pkRows
  refine good_mono NF ?_ (good_loop impl κ H NF (fun r => I (r*n)) ?_ start)
  · rintro t ⟨ht,kt,wt⟩
    exact ⟨ht, kt, a, ha, bound, wt⟩
  intro r hr t it
  obtain ⟨nr,br⟩ := safe
  obtain ⟨nj,bj⟩ := br r hr
  have hnr : Size.eval κ (bindVar env "row" r) "C2" = n := by simp [Size.eval, bindVar, hn]
  have finish : I ((r+1)*n) = I (r*n + Size.eval κ (bindVar env "row" r) "C2") := by
    rw [Nat.succ_mul, hnr]
  rw [finish]
  refine good_loop impl κ H NF (fun j => I (r*n + j)) ?_ it
  rintro j hj u ⟨hu, ku, wu⟩
  have sj := bj j hj
  rw [hnr] at hj
  have ht := (fits_bindVar impl κ j nj u).mpr ((fits_bindVar impl κ r nr u).mpr hu)
  let P := a.toList.take (oz*N) ++ rlist N K (r*n+j) f
  have hp : P.length = (oz + (r*n+j))*N := by
    simp [P, Nat.add_mul, Nat.min_eq_left (show oz*N ≤ a.size by omega)]
  simp only [wr, length_rlist_sf] at wu
  refine good_mono NF ?_ (cell impl κ H NF hc sj ht
    (by simp [bindVar, hN]) (by simp [bindVar, hK]) pos (n := n) (by simp [bindVar, hn])
    (r := r) (j := j) (by simp [bindVar]) (by simp [bindVar]) sep
    (bases.left r j) (bases.init r j) (bases.dest r j) hp wu)
  rintro v ⟨hv, kv, wv⟩
  refine ⟨(fits_bindVar impl κ r nr v).mp ((fits_bindVar impl κ j nj v).mp hv),
    fun b hb => (kv b hb).trans (ku b hb), ?_⟩
  have div : (r*n+j)/n = r := by
    rw [Nat.mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt hj, Nat.add_zero]
  have rem : (r*n+j)%n = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have val : (∑ c ∈ Finset.range n, rv N K u x (ox + (r*n+c)) * rv N K u y (j*n+c)) =
      f (r*n+j) := by
    simp only [f, value, div, rem, rv_congr (ku _ sep.left), rv_congr (ku _ sep.right)]
  rw [val] at wv
  change v.lookup z = some (wr a (oz*N) (rlist N K (r*n+(j+1)) f))
  rw [← Nat.add_assoc (r*n) j 1, wr, rlist_succ']
  simpa only [P, List.length_append, length_rlist_sf, length_rcoefs_sf,
    List.drop_drop, Nat.add_assoc, List.append_assoc] using wv

include hc in
theorem ringResult (safe : Safe impl κ (pkRows x y z xb zb) env) (hs : Fits impl κ env s)
    (hN : env "N" = N) (hK : env "K" = K) (pos : 0 < K)
    (hn : env "C2" = n) (hn0 : 0 < n) (sep : Apart x y z)
    (bases : Bases κ env xb zb N ox oz) :
    Good NF (fun t => Fits impl κ env t ∧ Tensor.Keep s t z ∧
      (∀ q < 2*n, rv N K t z (oz+q) =
        ∑ c ∈ Finset.range n, rv N K s x (ox + (q/n*n+c)) * rv N K s y (0 + (q%n*n+c))) ∧
      ∀ p, (p+1 ≤ oz ∨ oz+2*n ≤ p) → rv N K t z p = rv N K s z p)
      (Node.run impl κ H (pkRows x y z xb zb) env s) := by
  refine good_mono NF ?_ (run impl κ H NF hc safe hs hN hK pos hn hn0 sep bases)
  rintro t ⟨ht,kt,a,ha,bd,wt⟩
  refine ⟨ht, kt, fun q hq => ?_, fun p hp => ?_⟩
  · rw [rv_of_lookup wt, relems_wr_rlist pos a oz _ bd, ite_eq_left (by omega)]
    simp only [value, Nat.add_sub_cancel_left, Nat.zero_add]
  · rw [rv_of_lookup wt, relems_wr_rlist pos a oz _ bd, ite_eq_right (by omega), rv_of_lookup ha]

include hc in
theorem writeResult (safe : Safe impl κ (pkRows x y z xb zb) env) (hs : Fits impl κ env s)
    (hN : env "N" = N) (hK : env "K" = K) (pos : 0 < K)
    (hn : env "C2" = n) (hn0 : 0 < n) (sep : Apart x y z)
    (bases : Bases κ env xb zb N ox oz)
    (ia : xb.eval κ env = ox*N)
    {len : ℕ} {g : ℕ → RR N K}
    (hy : ∀ cs, MatMulT.meaning (([2, "C2", "C2", "N", "K"] : List Size).map (·.eval κ env))
      ((MatMulT.inputs.zip [⟨x,⟨xb,[]⟩⟩, ⟨y,⟨0,[]⟩⟩]).map fun q => rdRef κ s env q.2
        (q.1.count.eval 0 (MatMulT.env (([2, "C2", "C2", "N", "K"] : List Size).map (·.eval κ env))))) cs =
      [rlist N K len g]) :
    Good NF (fun t => Fits impl κ env t ∧ Tensor.Keep s t z ∧
      ∀ arr, s.lookup z = some arr → t.lookup z = some (wr arr (oz*N) (rlist N K len g)))
      (Node.run impl κ H (pkRows x y z xb zb) env s) := by
  refine good_mono NF ?_ (run impl κ H NF hc safe hs hN hK pos hn hn0 sep bases)
  rintro t ⟨ht,kt,a,ha,_,wt⟩
  refine ⟨ht,kt, fun arr e => ?_⟩
  rw [ha] at e
  cases e
  have he := hy []
  rw [show ([2, "C2", "C2", "N", "K"] : List Size).map (·.eval κ env) = [2,n,n,N,K] by
    simp [Size.eval, hn, hN, hK], reads_MatMulT] at he
  let u : Ref := ⟨x,⟨xb,[]⟩⟩
  let v : Ref := ⟨y,⟨0,[]⟩⟩
  change [rlist N K (2*n) fun q => ∑ c ∈ Finset.range n,
    relems N K (rdRef κ s env u (2*n*N)) (q/n*n+c) *
    relems N K (rdRef κ s env v (n*n*N)) (q%n*n+c)] = _ at he
  simp only [List.cons.injEq, and_true] at he
  rw [wt, ← he]
  congr 2
  apply rlist_congr
  intro q hq
  unfold value
  refine Finset.sum_congr rfl fun c hc' => ?_
  have hcol := Finset.mem_range.mp hc'
  have hr : q/n < 2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hj := Nat.mod_lt q hn0
  have iu : u.idx.eval κ env = ox*N := by simp [u, Index.eval, ia]
  have iv : v.idx.eval κ env = 0*N := by simp [v, Index.eval]
  rw [relems_rdRef iu (Nat.mul_le_mul_right N (by nlinarith)),
    relems_rdRef iv (Nat.mul_le_mul_right N (by nlinarith)), Nat.zero_add]

end PKRows
end AdvancedCryptography.ExpLUT.Arch
