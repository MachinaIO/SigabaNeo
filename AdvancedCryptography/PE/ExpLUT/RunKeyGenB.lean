import SigabaNeoStd.Circuit.RingOps.Sampling
import PE.ExpLUT.RunKeyGenDefs

noncomputable section

/-!
# The Gaussian perturbation in `keyGen`

`keyMidB` draws the perturbation `p` of the perturbation sampler: one call of `SampleGaussian`
fills all the columns of `key` from one tape, one block of `tapeBits X` coins per coefficient.

* `gaussianRing`: the ring element at a position of the key word, read from the tape;
* `run_keyMidB`: the exact run of `keyMidB`: the store is a function of the tape.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim
open SigabaNeo.Lattices.Trapdoor.MP12

namespace KGB

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (H : Handler m)

/-- `Fits` after a write of ring elements over all of `key`. -/
theorem fits_key {N K KC : ℕ} (hK : envG S κ "K" = K) {s : Store} {f : ℕ → RR N K}
    (hfit : Fits (explutCircuit S) κ (envG S κ) s) (hs : HasR N K s "key" KC f) (g : ℕ → RR N K) :
    Fits (explutCircuit S) κ (envG S κ) (s.put "key" (rlist N K KC g).toArray) := by
  have h := fits_put (explutCircuit S) κ hfit (bufsf_key S) hs (i := 0) (ys := rlist N K KC g)
    (by simp) (fun y hy => by
      rw [show (Size.var "K").eval κ (envG S κ) = K by simp only [Size.eval, hK]]
      exact rlist_lt N K _ _ y hy)
  rwa [wr_all _ _ (by simp)] at h

/-- **The run of `keyMidB`**: a function of one tape of `KC N tapeBits(14 u)` coins, writing only
`key`. -/
theorem run_keyMidB {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} {f : ℕ → RR N K} (hfit : Fits (explutCircuit S) κ (envG S κ) s)
    (hs : HasR N K s "key" (envG S κ "KC") f) :
    ∃ σ : List Bool → Store,
      (∀ cs, Fits (explutCircuit S) κ (envG S κ) (σ cs) ∧
        HasR N K (σ cs) "key" (envG S κ "KC") (gaussianRing N K (14 * envG S κ "u") cs) ∧
        ∀ c, c ≠ "key" → (σ cs).lookup c = s.lookup c) ∧
      Node.runAll (explutCircuit S) κ H keyMidB (envG S κ) s =
        H.coins (envG S κ "KC" * N * Dyadic.tapeBits (14 * envG S κ "u")) >>= fun cs =>
          pure (σ cs) := by
  refine ⟨fun cs => s.put "key" (rlist N K (envG S κ "KC")
    (gaussianRing N K (14 * envG S κ "u") cs)).toArray, fun cs => ⟨fits_key S κ hK hfit hs _,
      lookup_put_self' _ _ _ (by rw [hs]; rfl), fun c hc => lookup_put_ne' _ _ _ _ hc⟩, ?_⟩
  have hpv : pvOf κ (envG S κ) ["KC", "N", "K", (.mul 14 "u")] =
      [envG S κ "KC", N, K, 14 * envG S κ "u"] := by
    simp only [pvOf, List.map_cons, List.map_nil, Size.eval, hN, hK]
  have hY : ∀ cs, SampleGaussian.meaning (pvOf κ (envG S κ) ["KC", "N", "K", (.mul 14 "u")]) [] cs =
      [rlist N K (envG S κ "KC") (gaussianRing N K (14 * envG S κ "u") cs)] := by
    intro cs; rw [hpv]
    exact congrArg (· :: []) (sampleCoefs_eq N K _ _ _ cs)
  have hr : SampleGaussian.randAt (pvOf κ (envG S κ) ["KC", "N", "K", (.mul 14 "u")]) =
      envG S κ "KC" * N * Dyadic.tapeBits (14 * envG S κ "u") := by rw [hpv]; rfl
  have hreq : SampleGaussian.require (pvOf κ (envG S κ) ["KC", "N", "K", (.mul 14 "u")]) [] =
      true := by rw [hpv]; rfl
  have hKw : (Size.var "K").eval κ (envG S κ) = K := by simp only [Size.eval, hK]
  simp only [keyMidB, Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  rw [run_call_0_1 (explutCircuit S) κ H (op := ⟨SampleGaussian, SampleGaussian.tm⟩)
    (ps := ["KC", "N", "K", (.mul 14 "u")])
    (r := { buf := "key", idx := { base := 0, terms := [] } }) (b := ⟨"key", .mul "KC" "N", "K"⟩)
    rfl rfl hreq hY hs (bufsf_key S)
    (fun cs => by
      simp only [length_rlist, List.size_toArray, Index.eval, List.map_nil, List.sum_nil,
        Size.eval]
      omega)
    (fun cs y hy => by rw [hKw]; exact rlist_lt N K _ _ y hy)]
  rw [hr]
  congr 1; funext cs
  have hidx : ({ base := 0, terms := [] } : Index).eval κ (envG S κ) = 0 * N := by
    simp only [Index.eval, List.map_nil, List.sum_nil, size_eval_lit, Nat.zero_mul, Nat.add_zero]
  have hw : wr (rlist N K (envG S κ "KC") f).toArray (0 * N)
      (rlist N K (envG S κ "KC") (gaussianRing N K (14 * envG S κ "u") cs)) =
      (rlist N K (envG S κ "KC") (gaussianRing N K (14 * envG S κ "u") cs)).toArray := by
    rw [wr_rlist f _ (Nat.le_of_eq (Nat.zero_add _))]
    exact congrArg List.toArray (rlist_congr fun r hr => upd_all f _ _ hr)
  rw [hidx, hw]
  simp only [LawfulFailure.pure_eq]

end Run

end KGB

end AdvancedCryptography.ExpLUT.Arch
