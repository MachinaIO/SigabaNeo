import FE

/-!
Proof interfaces for public-key and secret-key functional encryption. The `publicKey` slot
only changes the adversary's initial input in the indistinguishability game.
The trial and ciphertext laws use the same public word as the game. Only a priori limits
contribute to its size and the polynomial part of the compactness budget.
-/

namespace SigabaNeo.Primitives.FE

open SigabaNeo.DSL

variable (publicKey : Bool) (pre post : QueryBound)
  (M Y : ℕ → Type) [∀ k, HasBits (M k)] [∀ k, HasBits (Y k)]
  (F : (k : ℕ) → FunctionClass (M k) (Y k))
  (t₁ t₂ : Growth) (γ : Set.Ico (0 : ℝ) 1) (d : ℕ)

/-- The compactness calls and the generated games use the same parameters. -/
theorem encodeParams_eq (os : List Oracle) (k : ℕ) :
    (FE publicKey pre post M Y F t₁ t₂ γ d os).encodeParams k = paramsWord pre post k := rfl

/-- The oracle-free correctness experiment after the adversary chooses its inputs. -/
noncomputable def trial (impl : ℕ → Impl FE.sig) (k : ℕ) (x : M k) (f : (F k).Desc) :
    Prog Bool :=
  let pw := paramsWord pre post k
  Drawable.prog (AlgCall.ofImpl (β := Bits × Bits) (impl k) .setup pw []) fun (ek, msk) ↦
    Drawable.prog (AlgCall.ofImpl (β := Bits) (impl k) .keyGen pw [msk, bits f]) fun fsk ↦
      Drawable.prog (AlgCall.ofImpl (β := Bits) (impl k) .enc pw [ek, bits x]) fun ct ↦
        Drawable.prog (AlgCall.ofImpl (β := Y k) (impl k) .dec pw [fsk, bits f, ct]) fun y ↦
          Prog.ret (y ≠ f x)

/-- A pointwise error bound, including decoding faults, suffices in the plain model. -/
theorem correctness_of_pointwise (impl : ℕ → Impl FE.sig) (I : ℕ → OracleImpl 0)
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k)
    (h : ∀ k (x : M k) (f : (F k).Desc),
      DSL.prob (Prog.drain (trial pre post M Y F impl k x f) []
        { ext := Ext.of Oracle.none (I k) })
        (fun e ↦ Result.event ⟨[], e.1, e.2⟩) ≤ δ k)
    (hle : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, δ k ≤ 1 / t₁.bound (-ε) k) :
    (FE publicKey pre post M Y F t₁ t₂ γ d []).prop .correctness .none impl I := by
  refine PrLeInv.of_prLe (δ := δ) (fun k ↦ ?_) hle
  change PrLe 1 (Prog.recv fun p : M k × (F k).Desc ↦ trial pre post M Y F impl k p.1 p.2)
    (paramsWord pre post k) (Ext.of Oracle.none (I k)) (δ k)
  refine PrLe.of_forall_inputs (fun ⟨x, f⟩ ↦ ?_) rfl (hδ k) fun ⟨x, f⟩ _ ↦ h k x f
  exact Prog.closed_drawable_call _ fun ⟨_, _⟩ ↦ Prog.closed_drawable_call _ fun _ ↦
    Prog.closed_drawable_call _ fun _ ↦ Prog.closed_drawable_call _ fun _ ↦ Prog.closed_ret _

/-- The allowed cost and length at a particular index and message. -/
noncomputable def budget (c k : ℕ) (x : M k) : ℝ :=
  (c : ℝ) *
    ((k : ℝ) + pre.aprioriCount k + post.aprioriCount k + (bits x).length + 1) ^ d *
      ((bitWidth (F k).Desc : ℝ) + 1) ^ γ.val

/-- One constant must work for the entire cost schedule and all possible ciphertexts. -/
def Compact (cost : ℕ → ℕ) (possible : ∀ k, M k → Bits → Prop) : Prop :=
  ∃ c : ℕ, ∀ k (x : M k),
    (cost k : ℝ) ≤ budget pre post M Y F γ d c k x ∧
      ∀ ct, possible k x ct → (ct.length : ℝ) ≤ budget pre post M Y F γ d c k x

/-- A possible ciphertext is generated with an honest encryption key and the oracle history
left by that very setup run. -/
def Produces (O : Oracle) (impl : ℕ → Impl FE.sig O.ops) (I : ℕ → OracleImpl O.ops)
    (k : ℕ) (x : M k) (ct : Bits) : Prop :=
  let pw := paramsWord pre post k
  let E := Ext.of O (I k)
  let setup : Call (Bits × Bits) := Call.ofImpl (impl k) .setup pw []
  ∃ ek msk log log',
    ([ek, msk], log) ∈ (setup.run E []).support ∧
    ([ct], log') ∈ ((Call.ofImpl (β := Bits) (impl k) .enc pw [ek, bits x]).run E log).support

/-- Remove the unused outer DSL index and expose the two resources separately. -/
theorem sublinearCompactness_iff (os : List Oracle) (O : Oracle)
    (impl : ℕ → Impl FE.sig O.ops) (I : ℕ → OracleImpl O.ops) :
    (FE publicKey pre post M Y F t₁ t₂ γ d os).prop .sublinearCompactness O impl I ↔
      Compact pre post M Y F γ d (fun k ↦ ((impl k).program .enc).costWith (O.queryCost k))
        (Produces pre post M O impl I) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h 0
    refine ⟨c, fun k x ↦ ⟨(hc k x).1, ?_⟩⟩
    rintro ct ⟨ek, msk, log, log', hs, he⟩
    exact (hc k x).2 ek msk log hs ct log' he
  · rintro ⟨c, hc⟩ _
    exact ⟨c, fun k x ↦ ⟨(hc k x).1, fun ek msk log hs ct log' he ↦
      (hc k x).2 ct ⟨ek, msk, log, log', hs, he⟩⟩⟩

/-- In the plain model the two calls reduce to their output laws. -/
theorem produces_none_iff (impl : ℕ → Impl FE.sig) (I : ℕ → OracleImpl 0)
    (k : ℕ) (x : M k) (ct : Bits) :
    Produces pre post M .none impl I k x ct ↔
      ∃ ek msk, [ek, msk] ∈ ((impl k).run .setup (paramsWord pre post k) []).support ∧
        [ct] ∈ ((impl k).run .enc (paramsWord pre post k) [ek, bits x]).support := by
  simp [Produces, Oracle.none, Call.ofImpl, Call.run, AlgCall.ofImpl]

/-- No query charges or oracle histories remain in this specialization. -/
theorem sublinearCompactness_none_iff (impl : ℕ → Impl FE.sig) (I : ℕ → OracleImpl 0) :
    (FE publicKey pre post M Y F t₁ t₂ γ d []).prop .sublinearCompactness .none impl I ↔
      Compact pre post M Y F γ d (fun k ↦ ((impl k).program .enc).cost) fun k x ct ↦
        ∃ ek msk, [ek, msk] ∈ ((impl k).run .setup (paramsWord pre post k) []).support ∧
          [ct] ∈ ((impl k).run .enc (paramsWord pre post k) [ek, bits x]).support := by
  refine (sublinearCompactness_iff publicKey pre post M Y F t₁ t₂ γ d [] .none impl I).trans ?_
  have hz (k : ℕ) : Oracle.none.queryCost k = fun _ ↦ 0 := funext fun q ↦ q.1.elim0
  simp only [Compact, hz, Program.costWith_zero, produces_none_iff]
  rfl

end SigabaNeo.Primitives.FE
