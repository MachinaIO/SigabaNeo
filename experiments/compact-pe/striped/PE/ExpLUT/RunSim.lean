import PE.ExpLUT.RunSimBase
import PE.ExpLUT.RunEncSamp
import PE.ExpLUT.RunEncTail

/-!
# The run of the simulator

`simSpec : SimSpec`: the algorithm `Sim` of the circuit draws seven blocks of `unifRing` ring
elements into the ciphertext buffer (in the order of `ctUU`), unpacks and frames it.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 10000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit Cslib Cslib.Probability Dim

/-- One coefficient from K bits. The block offset is in coefficient cells. -/
noncomputable def simCell (off : Size) : Node :=
  .call ⟨SampleU, SampleU.tm⟩ [1, 1, "K"] [] [⟨"ct", ⟨off, [("tile", 1)]⟩⟩]

noncomputable def simTiles (n off : Size) : Node :=
  .loop "tile" (.mul n "N") (simCell off)

/-- The seven draws stay in coin order, including the message cell block third. -/
noncomputable def simBody : Node := .seq [
  simTiles "BC" 0,
  simTiles (.mul "J2" "C2") (.mul "ch" "N"),
  simTiles 1 (.mul "ccm" "N"),
  simTiles (.mul .kappa "C2") (.mul "ccb" "N"),
  simTiles "C2" (.mul "cc0" "N"),
  simTiles (.mul .kappa "CD") (.mul "cci" "N"),
  simTiles (.mul "b" "CD") (.mul "cca" "N"),
  .call ⟨Unpack, Unpack.tm⟩ [.mul "Cc" "N", "K"] [{ buf := "ct" }] [{ buf := "wC" }],
  EncRun.frameLoop]

/-- The algorithm `Sim`. -/
noncomputable def simAlg : Algorithm := ⟨"Sim", ["sin"], ["eout"], simBody⟩

variable (S κ : ℕ)

theorem algorithm?_sim : (explutCircuit S).algorithm? "Sim" = some simAlg := rfl
set_option maxHeartbeats 1000000 in
theorem body_sim : (explutCircuit S).body simAlg = simBody := rfl

namespace SimTiles

open EncRun.Tiles

/-- The first k coefficients at the flat index within a block. -/
def cells (K k : ℕ) (x : List Bool) := sampleCoefs 1 K k K (uCoef K) x

@[simp] theorem length_cells (K k : ℕ) (x : List Bool) : (cells K k x).length = k := by
  simp [cells, length_sampleCoefs]

theorem cells_next {K k : ℕ} {x : List Bool} (hx : x.length = k * K) (y : List Bool) :
    cells K (k + 1) (x ++ y) = cells K k x ++ cells K 1 y := by
  simp only [cells, sampleCoefs, Nat.mul_one, List.range_succ, List.map_append,
    List.map_singleton, block_right hx]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [block_left hx y (List.mem_range.mp hj)]

theorem wr_next (a : Array ℕ) (o : ℕ) (ho : o ≤ a.size) (u v : List ℕ) :
    wr (wr a o u) (o + u.length) v = wr a o (u ++ v) := by
  have hlen : (a.toList.take o ++ u).length = o + u.length := by simp [Nat.min_eq_left ho]
  simp only [wr, List.toList_toArray, List.length_append]
  rw [List.take_left' hlen, ← List.drop_drop (j := o + u.length) (i := v.length),
    List.drop_left' hlen, List.drop_drop, Nat.add_assoc]
  simp only [List.append_assoc]

/-- At zero iterations the store is untouched, even if it has repeated buffer names. -/
def state (s : Store) (a : Array ℕ) (o K k : ℕ) (x : List Bool) : Store :=
  if k = 0 then s else s.put "ct" (wr a o (cells K k x))

theorem lookup_state {s : Store} {a : Array ℕ} (ha : s.lookup "ct" = some a)
    (o K k : ℕ) (x : List Bool) :
    (state s a o K k x).lookup "ct" = some (wr a o (cells K k x)) := by
  unfold state
  split
  · subst k
    simp [ha, cells, sampleCoefs, wr]
  · exact lookup_put_self' _ _ _ (by rw [ha]; rfl)

theorem state_next (s : Store) (a : Array ℕ) {o K k : ℕ} (ho : o ≤ a.size)
    {x : List Bool} (hx : x.length = k * K) (y : List Bool) :
    (state s a o K k x).put "ct" (wr (wr a o (cells K k x)) (o + k) (cells K 1 y)) =
      state s a o K (k + 1) (x ++ y) := by
  have eq := wr_next a o ho (cells K k x) (cells K 1 y)
  rw [length_cells] at eq
  simp only [state, Nat.succ_ne_zero, ite_false, cells_next hx, eq]
  split <;> simp only [put_put']

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (H : Handler m)

theorem run_cell (off : Size) {o K i : ℕ} {s : Store} {a : Array ℕ}
    (ha : s.lookup "ct" = some a) (hb : o + i + 1 ≤ a.size)
    (hK : envG S κ "K" = K) (ho : off.eval κ (bindVar (envG S κ) "tile" i) = o) :
    Node.run (explutCircuit S) κ H (simCell off) (bindVar (envG S κ) "tile" i) s =
      H.coins K >>= fun cs => pure (s.put "ct" (wr a (o + i) (cells K 1 cs))) := by
  let env := bindVar (envG S κ) "tile" i
  let r : Ref := ⟨"ct", ⟨off, [("tile", 1)]⟩⟩
  have hi : r.idx.eval κ env = o + i := by
    simp only [r, env, Index.eval, ho, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Size.eval, Nat.one_mul, Nat.add_zero]
    simp [bindVar]
  have hpv : pvOf κ env [1, 1, "K"] = [1, 1, K] := by simp [env, pvOf, Size.eval, bindVar, hK]
  have h := run_call_0_1 (explutCircuit S) κ H (op := ⟨SampleU, SampleU.tm⟩) (ps := [1, 1, "K"])
    (r := r) (s := s) (env := env) (Y := cells K 1) (a := a)
    (b := ⟨"ct", .mul "Cc" "N", "K"⟩) rfl rfl rfl
    (fun cs => by rw [hpv]; rfl) ha (buffer?_ct S)
    (fun cs => by rw [hi, length_cells]; exact hb)
    (fun cs y hy => by
      simpa [Size.eval, env, bindVar, hK] using sampleCoefs_lt 1 K 1 K (uCoef K) cs y hy)
  have hr : SampleU.randAt (pvOf κ env [1, 1, "K"]) = K := by
    rw [hpv]; change 1 * 1 * K = K; simp
  rw [hi, hr] at h
  exact h

/-- Collapse a loop to the original block draw. Zero-length blocks after a previous
ct write satisfy hz by idempotence, including the two κ-indexed blocks at κ = 0. -/
theorem run (h0 : H.coins 0 = pure []) (hs : SplitCoins H) (n off : Size)
    {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} {a : Array ℕ} (ha : s.lookup "ct" = some a)
    (ho : ∀ i, off.eval κ (bindVar (envG S κ) "tile" i) = off.eval κ (envG S κ))
    (hz : n.eval κ (envG S κ) * N = 0 → s.put "ct" a = s)
    (hb : off.eval κ (envG S κ) + n.eval κ (envG S κ) * N ≤ a.size) :
    Node.run (explutCircuit S) κ H (simTiles n off) (envG S κ) s =
      H.coins (n.eval κ (envG S κ) * N * K) >>= fun cs =>
        pure (s.put "ct" (wr a (off.eval κ (envG S κ))
          (sampleCoefs N K (n.eval κ (envG S κ)) K (uCoef K) cs))) := by
  let o := off.eval κ (envG S κ)
  let t := n.eval κ (envG S κ) * N
  change o + t ≤ a.size at hb
  have he : (Size.mul n "N").eval κ (envG S κ) = t := by simp [t, Size.eval, hN]
  rw [simTiles, Node.run_loop, he]
  suffices loop : ∀ k ≤ t, (List.range k).foldlM
      (fun q i => Node.run (explutCircuit S) κ H (simCell off) (bindVar (envG S κ) "tile" i) q) s =
      H.coins (k * K) >>= fun x => pure (state s a o K k x) by
    rw [loop t le_rfl]
    refine congrArg (H.coins (t * K) >>= ·) (funext fun x => ?_)
    have e : sampleCoefs N K (n.eval κ (envG S κ)) K (uCoef K) x = cells K t x := by
      simp only [cells, sampleCoefs, t, Nat.mul_one]
    rw [e, state]
    split
    · rename_i z
      rw [z]
      simp [cells, sampleCoefs, wr, hz z]
    · rfl
  intro k hk
  induction k with
  | zero =>
    simp only [List.range_zero, List.foldlM_nil, Nat.zero_mul, h0, LawfulFailure.pure_eq, pure_bind]
    rfl
  | succ k ih =>
    have step := fun x => run_cell S κ H off (i := k) (o := o) (lookup_state ha o K k x)
      (by rw [size_wr _ _ _ (by rw [length_cells]; omega)]; omega) hK (ho k)
    simp only [List.range_succ, List.foldlM_append, ih (by omega), List.foldlM_cons,
      List.foldlM_nil, LawfulFailure.pure_eq, bind_pure, bind_assoc, pure_bind, step, Nat.succ_mul]
    apply hs
    intro x hx y
    rw [state_next s a (by omega) hx y]

end SimTiles

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (H : Handler m) (hH0 : H.coins 0 = pure [])

include hH0 in
/-- **The run of `Sim`**, on a store with a zero ciphertext buffer. -/
theorem run_simBody (hs : EncRun.Tiles.SplitCoins H) {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    (hRB : envG S κ "Lct" = envG S κ "Cc" * N * K)
    {s : Store} {w e : Array ℕ}
    (hct : s.lookup "ct" = some (List.replicate (envG S κ "Cc" * N) 0).toArray)
    (hw : s.lookup "wC" = some w) (he : s.lookup "eout" = some e)
    (hsw : w.size = envG S κ "Lct") (hzeroE : e = Array.replicate (2 * envG S κ "Lct" + 1) 0) :
    (Node.run (explutCircuit S) κ H simBody (envG S κ) s >>= fun s' =>
        ["eout"].mapM (Store.get s')) =
      H.coins (envG S κ "BC" * N * K) >>= fun c1 =>
      H.coins (envG S κ "J2" * envG S κ "C2" * N * K) >>= fun c2 =>
      H.coins (1 * N * K) >>= fun c3 =>
      H.coins (κ * envG S κ "C2" * N * K) >>= fun c4 =>
      H.coins (envG S κ "C2" * N * K) >>= fun c5 =>
      H.coins (κ * envG S κ "CD" * N * K) >>= fun c6 =>
      H.coins (envG S κ "b" * envG S κ "CD" * N * K) >>= fun c7 =>
        pure [(bitsToNats (frameBits (unchunk K
          (sampleCoefs N K (envG S κ "BC") K (uCoef K) c1 ++
           sampleCoefs N K (envG S κ "J2" * envG S κ "C2") K (uCoef K) c2 ++
           sampleCoefs N K (envG S κ "b" * envG S κ "CD") K (uCoef K) c7 ++
           sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c4 ++
           sampleCoefs N K (κ * envG S κ "CD") K (uCoef K) c6 ++
           sampleCoefs N K (envG S κ "C2") K (uCoef K) c5 ++
           sampleCoefs N K 1 K (uCoef K) c3)))).toArray] := by
  have hse : e.size = 2 * envG S κ "Lct" + 1 := by simp [hzeroE]
  obtain ⟨hch, hcca, hccb, hcci, hcc0, hccm, hCc⟩ := ct_layout S κ
  have hlay := And.intro hch (And.intro hcca (And.intro hccb (And.intro hcci (And.intro hcc0
    (And.intro hccm hCc)))))
  have hsome : (s.lookup "ct").isSome := by rw [hct]; rfl
  have hct' : ∀ A, (s.put "ct" A).lookup "ct" = some A := fun A => lookup_put_self' s "ct" A hsome
  have hzero : List.replicate (envG S κ "Cc" * N) 0 =
      List.replicate (envG S κ "BC" * N) 0 ++ List.replicate (envG S κ "J2" * envG S κ "C2" * N) 0 ++
        List.replicate (envG S κ "b" * envG S κ "CD" * N) 0 ++
        List.replicate (κ * envG S κ "C2" * N) 0 ++ List.replicate (κ * envG S κ "CD" * N) 0 ++
        List.replicate (envG S κ "C2" * N) 0 ++ List.replicate (1 * N) 0 := by
    simp only [← List.replicate_add, hCc, add_mul]
  simp only [simBody, Node.run_seq, Node.runAll_cons, Node.runAll_nil, bind_assoc]
  -- the seven samples
  rw [SimTiles.run S κ H hH0 hs (.var "BC") 0 hN hK hct (fun _ => rfl)
    (by
      have hn : 0 < N := hN ▸ (show 0 < envG S κ "N" by rw [env_N]; positivity)
      have hk : 0 < envG S κ "K" := by rw [envD_K]; exact (dims S κ).K_pos
      have hbc : 0 < envG S κ "BC" := by rw [env_BC]; omega
      exact fun hz => False.elim ((Nat.mul_pos hbc hn).ne' hz))
    (by simp [Size.eval, hCc, add_mul]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, Size.eval]
  congr 1; funext c1
  rw [wr_mid' (i := 0) (P := []) (Z := List.replicate (envG S κ "BC" * N) 0)
    (Q := List.replicate (envG S κ "J2" * envG S κ "C2" * N) 0 ++
        List.replicate (envG S κ "b" * envG S κ "CD" * N) 0 ++
        List.replicate (κ * envG S κ "C2" * N) 0 ++ List.replicate (κ * envG S κ "CD" * N) 0 ++
        List.replicate (envG S κ "C2" * N) 0 ++ List.replicate (1 * N) 0)
    (by rw [hzero]; simp only [List.append_assoc, List.nil_append]) rfl
    (by simp [length_sampleCoefs])]
  rw [SimTiles.run S κ H hH0 hs (.mul "J2" "C2") (.mul "ch" "N") hN hK (hct' _)
    (fun i => by simp [Size.eval, bindVar]) (fun _ => put_put' _ _ _ _)
    (by simp [Size.eval, hN, hlay, length_sampleCoefs]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, Size.eval, put_put']
  congr 1; funext c2
  rw [wr_mid' (i := envG S κ "ch" * envG S κ "N") (P := sampleCoefs N K (envG S κ "BC") K (uCoef K) c1) (Z := List.replicate (envG S κ "J2" * envG S κ "C2" * N) 0) (Q := List.replicate (envG S κ "b" * envG S κ "CD" * N) 0 ++ List.replicate (κ * envG S κ "C2" * N) 0 ++ List.replicate (κ * envG S κ "CD" * N) 0 ++ List.replicate (envG S κ "C2" * N) 0 ++ List.replicate (1 * N) 0)
    (by simp only [List.append_assoc, List.nil_append])
    (by simp [hN, hlay, length_sampleCoefs])
    (by simp [length_sampleCoefs])]
  rw [SimTiles.run S κ H hH0 hs 1 (.mul "ccm" "N") hN hK (hct' _)
    (fun i => by simp [Size.eval, bindVar]) (fun _ => put_put' _ _ _ _)
    (by simp [Size.eval, hN, hlay, length_sampleCoefs, add_mul]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, Size.eval, put_put']
  congr 1; funext c3
  rw [wr_mid' (i := envG S κ "ccm" * envG S κ "N") (P := sampleCoefs N K (envG S κ "BC") K (uCoef K) c1 ++ sampleCoefs N K (envG S κ "J2" * envG S κ "C2") K (uCoef K) c2 ++ List.replicate (envG S κ "b" * envG S κ "CD" * N) 0 ++ List.replicate (κ * envG S κ "C2" * N) 0 ++ List.replicate (κ * envG S κ "CD" * N) 0 ++ List.replicate (envG S κ "C2" * N) 0) (Z := List.replicate (1 * N) 0) (Q := [])
    (by simp only [List.append_assoc, List.append_nil])
    (by simp [hN, hlay, length_sampleCoefs, add_mul]; try ring)
    (by simp [length_sampleCoefs])]
  rw [SimTiles.run S κ H hH0 hs (.mul .kappa "C2") (.mul "ccb" "N") hN hK (hct' _)
    (fun i => by simp [Size.eval, bindVar]) (fun _ => put_put' _ _ _ _)
    (by simp [Size.eval, hN, hlay, length_sampleCoefs, add_mul]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, Size.eval, put_put']
  congr 1; funext c4
  rw [wr_mid' (i := envG S κ "ccb" * envG S κ "N") (P := sampleCoefs N K (envG S κ "BC") K (uCoef K) c1 ++ sampleCoefs N K (envG S κ "J2" * envG S κ "C2") K (uCoef K) c2 ++ List.replicate (envG S κ "b" * envG S κ "CD" * N) 0) (Z := List.replicate (κ * envG S κ "C2" * N) 0) (Q := List.replicate (κ * envG S κ "CD" * N) 0 ++ List.replicate (envG S κ "C2" * N) 0 ++ sampleCoefs N K (1) K (uCoef K) c3)
    (by simp only [List.append_assoc, List.append_nil])
    (by simp [hN, hlay, length_sampleCoefs, add_mul]; try ring)
    (by simp [length_sampleCoefs])]
  rw [SimTiles.run S κ H hH0 hs (.var "C2") (.mul "cc0" "N") hN hK (hct' _)
    (fun i => by simp [Size.eval, bindVar]) (fun _ => put_put' _ _ _ _)
    (by simp [Size.eval, hN, hlay, length_sampleCoefs, add_mul]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, Size.eval, put_put']
  congr 1; funext c5
  rw [wr_mid' (i := envG S κ "cc0" * envG S κ "N") (P := sampleCoefs N K (envG S κ "BC") K (uCoef K) c1 ++ sampleCoefs N K (envG S κ "J2" * envG S κ "C2") K (uCoef K) c2 ++ List.replicate (envG S κ "b" * envG S κ "CD" * N) 0 ++ sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c4 ++ List.replicate (κ * envG S κ "CD" * N) 0) (Z := List.replicate (envG S κ "C2" * N) 0) (Q := sampleCoefs N K (1) K (uCoef K) c3)
    (by simp only [List.append_assoc])
    (by simp [hN, hlay, length_sampleCoefs, add_mul]; try ring)
    (by simp [length_sampleCoefs])]
  rw [SimTiles.run S κ H hH0 hs (.mul .kappa "CD") (.mul "cci" "N") hN hK (hct' _)
    (fun i => by simp [Size.eval, bindVar]) (fun _ => put_put' _ _ _ _)
    (by simp [Size.eval, hN, hlay, length_sampleCoefs, add_mul]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, Size.eval, put_put']
  congr 1; funext c6
  rw [wr_mid' (i := envG S κ "cci" * envG S κ "N") (P := sampleCoefs N K (envG S κ "BC") K (uCoef K) c1 ++ sampleCoefs N K (envG S κ "J2" * envG S κ "C2") K (uCoef K) c2 ++ List.replicate (envG S κ "b" * envG S κ "CD" * N) 0 ++ sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c4) (Z := List.replicate (κ * envG S κ "CD" * N) 0) (Q := sampleCoefs N K (envG S κ "C2") K (uCoef K) c5 ++ sampleCoefs N K (1) K (uCoef K) c3)
    (by simp only [List.append_assoc])
    (by simp [hN, hlay, length_sampleCoefs, add_mul]; try ring)
    (by simp [length_sampleCoefs])]
  rw [SimTiles.run S κ H hH0 hs (.mul "b" "CD") (.mul "cca" "N") hN hK (hct' _)
    (fun i => by simp [Size.eval, bindVar]) (fun _ => put_put' _ _ _ _)
    (by simp [Size.eval, hN, hlay, length_sampleCoefs, add_mul]; omega)]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind, Size.eval, put_put']
  congr 1; funext c7
  rw [wr_mid' (i := envG S κ "cca" * envG S κ "N") (P := sampleCoefs N K (envG S κ "BC") K (uCoef K) c1 ++ sampleCoefs N K (envG S κ "J2" * envG S κ "C2") K (uCoef K) c2) (Z := List.replicate (envG S κ "b" * envG S κ "CD" * N) 0) (Q := sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c4 ++ sampleCoefs N K (κ * envG S κ "CD") K (uCoef K) c6 ++ sampleCoefs N K (envG S κ "C2") K (uCoef K) c5 ++ sampleCoefs N K (1) K (uCoef K) c3)
    (by simp only [List.append_assoc])
    (by simp [hN, hlay, length_sampleCoefs, add_mul])
    (by simp [length_sampleCoefs])]
  -- unpack and frame
  simp only [List.append_assoc]
  set L7 := sampleCoefs N K (envG S κ "BC") K (uCoef K) c1 ++
    (sampleCoefs N K (envG S κ "J2" * envG S κ "C2") K (uCoef K) c2 ++
    (sampleCoefs N K (envG S κ "b" * envG S κ "CD") K (uCoef K) c7 ++
    (sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c4 ++
    (sampleCoefs N K (κ * envG S κ "CD") K (uCoef K) c6 ++
    (sampleCoefs N K (envG S κ "C2") K (uCoef K) c5 ++ sampleCoefs N K 1 K (uCoef K) c3))))) with hL7
  have hlen7 : L7.length = envG S κ "Cc" * N := by
    simp only [hL7, List.length_append, length_sampleCoefs, hCc]; ring
  have hlt7 : ∀ x ∈ L7.toArray.toList, x < 2 ^ K := by
    intro x hx
    simp only [hL7, List.mem_append] at hx
    rcases hx with h | h | h | h | h | h | h <;> exact sampleCoefs_lt _ _ _ _ _ _ x h
  have hwC : (s.put "ct" L7.toArray).lookup "wC" = some w := by
    rw [lookup_put_ne' _ _ _ _ (by decide)]; exact hw
  rw [run_unpackCt S κ H hH0 hN hK (hct' _) hwC (by simpa using hlen7) hlt7 (by rw [hsw, hRB])]
  simp only [LawfulFailure.pure_eq, pure_bind]
  have hX : (bitsToNats (unchunk K L7.toArray.toList)).length = envG S κ "Cc" * N * K := by
    simp [hlen7]
  rw [fit_of_length hX, wr_all w _ (by rw [hX, hsw, hRB])]
  have hW : ((s.put "ct" L7.toArray).put "wC" (bitsToNats (unchunk K L7.toArray.toList)).toArray).lookup
      "wC" = some (bitsToNats (unchunk K L7.toArray.toList)).toArray :=
    lookup_put_self' _ _ _ (isSome_lookup_put s "ct" "wC" _ (by rw [hw]; rfl))
  have hE : ((s.put "ct" L7.toArray).put "wC" (bitsToNats (unchunk K L7.toArray.toList)).toArray).lookup
      "eout" = some e := by
    rw [lookup_put_ne' _ _ _ _ (by decide), lookup_put_ne' _ _ _ _ (by decide)]; exact he
  rw [EncRun.EncFrame.run_eq κ S H hH0 hW (by rw [← hzeroE]; exact hE)
    (by simp [hlen7, hRB]), run_frameCt S κ H hH0 hW hE (by simp [hX, hRB])
    (fun x hx => lt_of_mem_bitsToNats (by simpa using hx)) (by rw [hse])]
  simp only [LawfulFailure.pure_eq, pure_bind]
  rw [fit_of_length (by rw [length_bitsToNats, length_unchunk, hlen7, hRB]),
    natsToBits_bitsToNats, wr_all e _ (by simp [hse, hlen7, hRB])]
  have hsome' : (((s.put "ct" L7.toArray).put "wC" (bitsToNats (unchunk K L7)).toArray).lookup
      "eout").isSome := by
    rw [lookup_put_ne' _ _ _ _ (by decide), lookup_put_ne' _ _ _ _ (by decide), he]; rfl
  simp only [List.mapM_cons, List.mapM_nil, Store.get, lookup_put_self' _ _ _ hsome',
    LawfulFailure.pure_eq, pure_bind]

end Run

/-- **The law of `Sim`**, from its coins. -/
theorem run_sim {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K) (x : List Bool) :
    (⟨explutCircuit S, "Sim", κ⟩ : Program).run x =
      (Samplers.coins (envG S κ "BC" * N * K)).bind fun c1 =>
      (Samplers.coins (envG S κ "J2" * envG S κ "C2" * N * K)).bind fun c2 =>
      (Samplers.coins (1 * N * K)).bind fun c3 =>
      (Samplers.coins (κ * envG S κ "C2" * N * K)).bind fun c4 =>
      (Samplers.coins (envG S κ "C2" * N * K)).bind fun c5 =>
      (Samplers.coins (κ * envG S κ "CD" * N * K)).bind fun c6 =>
      (Samplers.coins (envG S κ "b" * envG S κ "CD" * N * K)).map fun c7 =>
        encodeTuple [unchunk K
          (sampleCoefs N K (envG S κ "BC") K (uCoef K) c1 ++
           sampleCoefs N K (envG S κ "J2" * envG S κ "C2") K (uCoef K) c2 ++
           sampleCoefs N K (envG S κ "b" * envG S κ "CD") K (uCoef K) c7 ++
           sampleCoefs N K (κ * envG S κ "C2") K (uCoef K) c4 ++
           sampleCoefs N K (κ * envG S κ "CD") K (uCoef K) c6 ++
           sampleCoefs N K (envG S κ "C2") K (uCoef K) c5 ++
           sampleCoefs N K 1 K (uCoef K) c3)] := by
  have hRB : envG S κ "Lct" = envG S κ "Cc" * N * K := by
    rw [env_Lct, env_RB, hN, hK, Nat.mul_assoc]
  have hct := initStore_lookup S κ (chunks 1 1 x).toArray "ct" (by decide)
  have hw := initStore_lookup S κ (chunks 1 1 x).toArray "wC" (by decide)
  have he := initStore_lookup S κ (chunks 1 1 x).toArray "eout" (by decide)
  rw [buffer?_ct] at hct
  rw [buffer?_wC] at hw
  rw [buffer?_eout] at he
  simp only [Option.map_some, Size.eval, hN] at hct hw he
  rw [Array.replicate_eq_toArray_replicate] at hct
  have hrun := run_simBody S κ (Program.handler (ops := 0)) handler_coins_zero
    EncRun.Tiles.program_split hN hK hRB hct hw he
    (by simp) (by simp)
  simp only [Program.run, Program.runWith, Program.runOracle, algorithm?_sim, simAlg, shapes_sin,
    shapes_eoutSim, wordIn_single, List.map_cons, List.map_nil]
  rw [Implementation.run_of_algorithm? _ _ _ (algorithm?_sim S)]
  have hfit : (explutCircuit S).inputsFit κ ["sin"] [(chunks 1 1 x).toArray] = true := by
    simp only [Implementation.inputsFit, List.zip_cons_cons, List.zip_nil_left, List.all_cons,
      List.all_nil, buffer?_sin, Bool.and_true]
    simp only [List.size_toArray, length_chunks, Size.eval, beq_self_eq_true,
      Bool.true_and]
    exact all_chunks 1 1 x
  have hbody : (explutCircuit S).body ⟨"Sim", ["sin"], ["eout"], simBody⟩ = simBody := body_sim S
  simp only [simAlg, guardM, List.length_singleton, decide_true, ite_true, hfit, hbody, pure_bind]
  rw [show (explutCircuit S).sizeEnv κ = envG S κ from rfl, hrun]
  simp only [Program.handler, OptionT.run_bind_lift, OptionT.run_pure, bind_assoc, pure_bind,
    ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, eval_coins', PMF.map_bind,
    PMF.pure_map]
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  refine congrArg _ (funext fun c1 => ?_)
  refine congrArg _ (funext fun c2 => ?_)
  refine congrArg _ (funext fun c3 => ?_)
  refine congrArg _ (funext fun c4 => ?_)
  refine congrArg _ (funext fun c5 => ?_)
  refine congrArg _ (funext fun c6 => ?_)
  refine congrArg _ (funext fun c7 => ?_)
  refine congrArg PMF.pure ?_
  show unchunk 1 (bitsToNats _) = _
  rw [unchunk_one_bitsToNats, encodeTuple_cons, encodeTuple_nil, List.append_nil]


/-- **The law of `Sim`.** -/
theorem sim_law (D : Dims) (hN : envG S κ "N" = D.N) (hK : envG S κ "K" = D.K)
    (hb : envG S κ "b" = D.b) (hmb : envG S κ "mb" = D.mb) (x : List Bool) :
    (⟨explutCircuit S, "Sim", κ⟩ : Program).run x =
      (ctUU D κ (Samplers.unifRingLaw D)).map fun c => encodeTuple [ctWord D c] := by
  rw [run_sim S κ hN hK x]
  simp only [sampleCoefs_unif, ← List.flatMap_append]
  refine (chain7 (coins_law D _ _ (by ring)) (coins_law D _ _ (by ring)) (coins_law D _ _ (by ring))
    (coins_law D _ _ (by ring)) (coins_law D _ _ (by ring)) (coins_law D _ _ (by ring))
    (coins_law D _ _ (by ring))
    (fun l₁ l₂ l₃ l₄ l₅ l₆ l₇ =>
      encodeTuple [unchunk D.K ((l₁ ++ l₂ ++ l₇ ++ l₄ ++ l₆ ++ l₅ ++ l₃).flatMap (coefsOf D))])).trans ?_
  symm
  have h1 := law_b D (Samplers.unifRingLaw D) (envG S κ "BC") (by rw [env_BC, hmb, hK])
  have h2 := law_h D (Samplers.unifRingLaw D) (envG S κ "J2" * envG S κ "C2") (by rw [env_J2, env_C2, hb, hK])
  have h3 := lawL_one (Samplers.unifRingLaw D)
  have h4 := law_rows D (Samplers.unifRingLaw D) (Enum.fin κ) (κ * envG S κ "C2") (by simp [Enum.fin, env_C2, hK])
  have h5 := law_row D (Samplers.unifRingLaw D) (envG S κ "C2") (by rw [env_C2, hK])
  have h6 := law_digs D (Samplers.unifRingLaw D) (Enum.fin κ) (κ * envG S κ "CD") (by simp [Enum.fin, env_CD, hK])
  have h7 := law_digs D (Samplers.unifRingLaw D) (Enum.fin (setting D).b) (envG S κ "b" * envG S κ "CD")
    (by simp [Enum.fin, env_CD, hK, hb])
  rw [← chain7 h1 h2 h3 h4 h5 h6 h7]
  simp only [ctUU, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rfl

/-- **`Sim` meets its specification.** -/
theorem simSpec : SimSpec := fun κ x =>
  sim_law Sw κ (Dk κ) (envD_N Sw κ) (envD_K Sw κ) (envD_b Sw κ) (envD_mb Sw κ) x

end AdvancedCryptography.ExpLUT.Arch
