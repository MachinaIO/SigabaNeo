import PE.ExpLUT.ReductionKeyTrapCoins

/-!
# Executing the proposal sampler

The sample loop and the final sample write disjoint parts of the key buffer. The same
functions that describe the writes in KeyGen apply here with the key-channel offsets.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle


open Samplers

variable {C : Consts} {σ : Registers C.D} {F : String → List ℕ} {env : String → ℕ}

/-- Write a complete key buffer. -/
def putKey (C : Consts) (F : String → List ℕ) (f : ℕ → Rg C.D) :=
  Function.update F KB.key.name (rlist C.D.N C.D.K (KC C.D) f)

theorem putKey_putKey (C : Consts) (F : String → List ℕ) (f g : ℕ → Rg C.D) :
    putKey C (putKey C F f) g = putKey C F g := by
  unfold putKey
  rw [Function.update_idem]

theorem zero_rlist {D : Dims} {f : ℕ → Rg D} (h : ZeroAt D f (KC D)) :
    rlist D.N D.K (KC D) f = rlist D.N D.K (KC D) 0 :=
  EncRun.rlist_congr (fun r hr ↦ h r hr)

theorem putKey_zero (hr : KRep C F σ) (hz : ZeroAt C.D (σ .key) (KC C.D)) : putKey C F 0 = F := by
  have h : F KB.key.name = rlist C.D.N C.D.K (KC C.D) 0 :=
    (hr .key).trans (zero_rlist hz)
  unfold putKey
  rw [← h, Function.update_eq_self]

theorem putKey_congr {f g : ℕ → Rg C.D} (h : ∀ r < KC C.D, f r = g r) :
    putKey C F f = putKey C F g := by
  unfold putKey
  rw [EncRun.rlist_congr h]

theorem randBox (n N K B : ℕ) :
    ({ component := SampleBox, impl := SampleBox.tm } : Op).component.randAt [n, N, K, B] = n * N * B := rfl

theorem meaning_box (n N K B : ℕ) (cs : List Bool) :
    SampleBox.meaning [n, N, K, B] [] cs = [rlist N K n (KGB.bxr N K B cs)] :=
  congrArg (fun l ↦ [l]) (KGB.sampleCoefs_box N K n B cs)

abbrev bits (C : Consts) := boxBits C.S C.κ

variable (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store)

theorem runBox {n o : ℕ} {io : Index} {size : Size} (hr : KRep C F σ)
    (hs : size.eval kA env = n) (ho : io.eval kA env = o * C.D.N)
    (hb : o + n ≤ KC C.D) :
    Node.run (rcircuit C A kA a) kA HB (box C size ⟨KB.key.name, io⟩) env
      (Eg C F ++ s.prefixed ap) =
    HB.coins (n * C.D.N * bits C) >>= fun cs ↦
      pure (Eg C (putKey C F (upd (σ .key) o n (KGB.bxr C.D.N C.D.K (bits C) cs))) ++
        s.prefixed ap) := by
  have hp : ([size, oc C "N", oc C "K", oc C "bxB"] : List Size).map (·.eval kA env) =
      [n, C.D.N, C.D.K, bits C] := by
    simp only [List.map_cons, List.map_nil, hs, oc, Size.eval, oe_N, oe_K, oe_bx, bits]
  unfold box
  rw [k_samp (A := A) (kA := kA) (a := a) (s := s) (bo := .key) (oo := o) (n := n)
    (g := KGB.bxr C.D.N C.D.K (bits C)) hr rfl rfl rfl
    (fun cs ↦ by rw [hp]; exact meaning_box _ _ _ _ cs) ho hb, hp, randBox]
  rfl

def fill (D : Dims) (B k : ℕ) (g : ℕ → List Bool) : ℕ → Rg D :=
  KGB.fill B (BC D) D.mb k g 0

theorem fill_succ (D : Dims) (B k : ℕ) (g : ℕ → List Bool) (cs : List Bool) :
    upd (fill D B k g) (k * BC D) D.mb (KGB.bxr D.N D.K B cs) =
      fill D B (k + 1) (fun i ↦ if i = k then cs else g i) :=
  KGB.fill_succ (BC := BC D) (k := k) (Nat.le_add_right D.mb D.K) g cs 0

theorem tail_sample_eq (D : Dims) (B : ℕ) (g : ℕ → List Bool) (cs : List Bool) :
    ∀ r < KC D, upd (fill D B (2 ^ D.b) g) (Key.kE D) (tailLen D) (KGB.bxr D.N D.K B cs) r =
      keyF D (assemble (KGB.pB D B g cs) 0) r := by
  rw [show tailLen D = KGB.nE2 D by
    unfold tailLen KGB.nE2 nJ2 nC2 J2 C2
    rw [Nat.mul_assoc]]
  exact KGB.keyB_eq D B g cs

theorem drawLoop (env : String → ℕ) (hr : KRep C F σ) (hz : ZeroAt C.D (σ .key) (KC C.D)) :
    ∀ k ≤ 2 ^ C.D.b,
    (List.range k).foldlM (fun s i ↦ Node.run (rcircuit C A kA a) kA HB
        (box C (oc C "mb") (blockI C .key "BC")) (bindVar env "i" i) s)
        (Eg C F ++ s.prefixed ap) =
      KGB.drawsM (HB.coins (blockBits C.D (bits C))) k >>= fun g ↦
        pure (Eg C (putKey C F (fill C.D (bits C) k g)) ++ s.prefixed ap) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [List.range_zero, List.foldlM_nil, KGB.drawsM, pure_bind, fill, KGB.fill_zero,
      putKey_zero hr hz]
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldlM_append, ih (by omega), KGB.drawsM]
    simp only [bind_assoc, pure_bind, List.foldlM_cons, List.foldlM_nil, bind_pure]
    refine congrArg _ (funext fun g ↦ ?_)
    have hr' : KRep C (putKey C F (fill C.D (bits C) k g))
        (Function.update σ .key (fill C.D (bits C) k g)) := krep_upd hr .key _
    have hb : k * BC C.D + C.D.mb ≤ KC C.D :=
      (Nat.le_add_right _ _).trans (beta_le C.D hk)
    rw [runBox A kA a s hr' (n := C.D.mb) (o := k * BC C.D)
      (by simp only [Size.eval, oe_mb]) (by trap_idx) hb]
    refine congrArg _ (funext fun cs ↦ ?_)
    rw [Function.update_self, putKey_putKey, fill_succ]

theorem drawSamples (env : String → ℕ) (hr : KRep C F σ)
    (hz : ZeroAt C.D (σ .key) (KC C.D)) :
    Node.runAll (rcircuit C A kA a) kA HB (draws C) env (Eg C F ++ s.prefixed ap) =
      KGB.drawsM (HB.coins (blockBits C.D (bits C))) (2 ^ C.D.b) >>= fun g ↦
        HB.coins (tailLen C.D * C.D.N * bits C) >>= fun t ↦
          pure (Eg C (putKey C F (keyF C.D (assemble (KGB.pB C.D (bits C) g t) 0))) ++
            s.prefixed ap) := by
  rw [draws, Node.runAll_cons, Node.run_loop, show (oc C "W").eval kA env = 2 ^ C.D.b from oe_W C,
    drawLoop A kA a s env hr hz _ le_rfl]
  simp only [bind_assoc, pure_bind, Node.runAll_cons, Node.runAll_nil, bind_pure]
  refine congrArg _ (funext fun g ↦ ?_)
  let f := fill C.D (bits C) (2 ^ C.D.b) g
  have hr' : KRep C (putKey C F f) (Function.update σ .key f) := krep_upd hr .key f
  rw [runBox A kA a s hr' (n := tailLen C.D) (o := Key.kE C.D)
    (by trap_sizes) (by trap_idx) (tail_add C.D).le]
  refine congrArg _ (funext fun t ↦ ?_)
  rw [Function.update_self, putKey_putKey, putKey_congr (tail_sample_eq C.D (bits C) g t)]

def sampled (C : Consts) (F : String → List ℕ) (p : PI C.D → Rg C.D) :=
  putKey C F (keyF C.D (assemble p 0))

theorem run_draws_proposal (D : Dims) (B : ℕ) {α : Type} (R : (PI D → Rg D) → α) :
    (KGB.drawsM (HB.coins (blockBits D B)) (2 ^ D.b) >>= fun g ↦
      HB.coins (tailLen D * D.N * B) >>= fun t ↦ pure (R (KGB.pB D B g t))).run =
      (coins ((piL D).length * D.N * B)).map fun cs ↦
        some (R (famOf (piL D) (D.N * B) (boxRing D B) cs)) := by
  rw [run_draws_tail, length_coins]
  refine congrArg (fun f ↦ PMF.map f _) (funext fun cs ↦ ?_)
  rw [pB_eq]

theorem drawsRun (env : String → ℕ) (hr : KRep C F σ)
    (hz : ZeroAt C.D (σ .key) (KC C.D)) :
    (Node.runAll (rcircuit C A kA a) kA HB (draws C) env (Eg C F ++ s.prefixed ap)).run =
      (coins (keyCoins C.S C.κ)).map fun cs ↦
        some (Eg C (sampled C F (proposal C.S C.κ (boxBits C.S C.κ) cs)) ++ s.prefixed ap) := by
  rw [drawSamples A kA a s env hr hz]
  exact run_draws_proposal C.D (bits C) (fun p ↦ Eg C (sampled C F p) ++ s.prefixed ap)


end AdvancedCryptography.ExpLUT.Red.Key.Trap
