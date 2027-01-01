import PE.ExpLUT.ReductionKeyTrapRun

/-!
# Writing the secret key word

The last two calls unpack the public key and the key into adjacent parts of the answer buffer.
Its unused suffix retains the zero padding from the start of the channel.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

variable {C : Consts}

private abbrev unpackWord (C : Consts) (x : String) (src : KB) (o : Size) : Node :=
  .call ⟨Unpack, Unpack.payloadTM⟩ [.mul (oc C x) (oc C "N"), oc C "K"]
    [start src] [⟨"r.ans", ⟨o, []⟩⟩]

private theorem runUnpackWord (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store)
    (env : String → ℕ) (x : String) (src : KB) (o : Size)
    {F : String → List ℕ} {n : ℕ} {f : ℕ → Rg C.D}
    (hs : Safe (oimp C) kA (unpackWord C x src o) env) (hF : KFits C F)
    (hn : C.oenv x = n) (hr : F src.name = rlist C.D.N C.D.K n f) :
    let ys := bitsToNats (unchunk C.D.K (rlist C.D.N C.D.K n f))
    let G := updR kA env F ⟨"r.ans", ⟨o, []⟩⟩ ys
    Node.run (rcircuit C A kA a) kA HB (unpackWord C x src o) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C G ++ s.prefixed ap) ∧ KFits C G := by
  refine Oracle.call_det C A kA a s hs hF
    [bitsToNats (unchunk C.D.K (rlist C.D.N C.D.K n f))] rfl ?_
  change Unpack.meaning [C.oenv x * C.oenv "N", C.oenv "K"]
    [((F src.name).drop 0).take (C.oenv x * C.oenv "N")] [] = _
  rw [hn, oe_N, oe_K, List.drop_zero, hr, List.take_of_length_le (length_rlist _ _ _ _).le]
  exact meaning_Unpack [] _ _ (length_rlist _ _ _ _)

private theorem answer_eq {kA : ℕ} {env : String → ℕ} {F : String → List ℕ}
    {o : Size} {xs ys : List ℕ} {n : ℕ}
    (hans : F "r.ans" = List.replicate n 0) (ho : o.eval kA env = xs.length)
    (hle : (xs ++ ys).length ≤ n) :
    updR kA env (updR kA env F (atZero "r.ans") xs)
      ⟨"r.ans", ⟨o, []⟩⟩ ys "r.ans" = fit n (xs ++ ys) := by
  simp only [updR, Index.eval, List.map_nil, List.sum_nil, Nat.add_zero, ho,
    Size.eval, List.take_zero, List.nil_append, Nat.zero_add, Function.update_self]
  rw [List.take_left, ← List.drop_drop, List.drop_left, List.drop_drop, hans, List.drop_replicate,
    fit, List.take_append, List.take_of_length_le hle, List.take_replicate,
    min_eq_left (Nat.sub_le _ _), List.length_append]

/-- The two unpacking calls write the padded secret key word and leave other buffers alone. -/
theorem wordRun (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store)
    (env : String → ℕ) {F : String → List ℕ} {σ : Registers C.D} {m : MPKt C.D C.κ}
    {k : Keyt C.D} (_hκ : 1 ≤ C.κ) (hF : KFits C F) (hrep : KRep C F σ)
    (hm : ListAt C.D (σ .mpk) (mpkList m)) (hk : σ .key = keyF C.D k)
    (hans : F "r.ans" = List.replicate C.Lans 0) :
    KEx C A kA a s (finish C) env F fun G ↦ KFits C G ∧
      (∀ y, y ∉ trapNames → G y = F y) ∧ G "r.ans" = fit C.Lans (bitsToNats (skWord C.D m k)) := by
  have hs := safe_finish C kA env
  simp only [finish, SafeAll] at hs
  obtain ⟨hs₁, hs₂, -⟩ := hs
  have hp : F KB.mpk.name = rlist C.D.N C.D.K (nMPK C.D C.κ) (mpkF C.D m) := by
    rw [hrep .mpk, KB.len, ← oe_P C, oenv_P_eq C]
    exact rlist_congr fun r hr ↦ hm r (by rw [length_mpkList]; exact hr)
  obtain ⟨e₁, f₁⟩ := runUnpackWord A kA a s env "P" .mpk (.const 0)
    hs₁ hF (oenv_P_eq C) hp
  let xs := bitsToNats (unchunk C.D.K (rlist C.D.N C.D.K (nMPK C.D C.κ) (mpkF C.D m)))
  let ys := bitsToNats (unchunk C.D.K (rlist C.D.N C.D.K (nKey C.D) (keyF C.D k)))
  let F₁ := updR kA env F (atZero "r.ans") xs
  have hkey : F₁ KB.key.name = rlist C.D.N C.D.K (nKey C.D) (keyF C.D k) := by
    have he : F₁ KB.key.name = F KB.key.name := Function.update_of_ne (by decide) _ _
    rw [he, hrep .key, hk]
    rfl
  obtain ⟨e₂, f₂⟩ := runUnpackWord A kA a s env "KC" .key (oc C "Lmpk")
    hs₂ f₁ (show C.oenv "KC" = nKey C.D from oe_KC C) hkey
  refine ⟨_, ?_, f₂, ?_, ?_⟩
  · rw [show finish C = [unpackWord C "P" .mpk (.const 0),
        unpackWord C "KC" .key (oc C "Lmpk")] from rfl,
      Node.runAll_cons, e₁, pure_bind, Node.runAll_cons, e₂, pure_bind, Node.runAll_nil]
  · intro y hy
    have hn : y ≠ "r.ans" := by rintro rfl; exact hy (by decide)
    simp only [updR, Function.update_of_ne hn]
  · have hx : xs.length = C.oenv "Lmpk" := by
      rw [oenv_Lmpk, oenv_RB, oenv_P_eq, oe_N, oe_K]
      simp only [xs, length_bitsToNats, length_unchunk, length_rlist, Nat.mul_assoc]
    have hy : ys.length = C.oenv "KC" * C.oenv "RB" := by
      rw [oenv_RB, oe_KC, oe_N, oe_K]
      simp only [ys, length_bitsToNats, length_unchunk, length_rlist, Nat.mul_assoc]
      rfl
    have hle : (xs ++ ys).length ≤ C.Lans := by
      rw [List.length_append, hx, hy, Consts.Lans, oenv_Lans, oenv_Lsk]
      exact Nat.le_add_right _ _
    rw [← KGC2.words_eq, ← bitsToNats_append]
    exact answer_eq (kA := kA) (env := env) (o := oc C "Lmpk") hans hx.symm hle

end AdvancedCryptography.ExpLUT.Red.Key.Trap

end
