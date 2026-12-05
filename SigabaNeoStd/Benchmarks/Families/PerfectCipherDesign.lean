import SigabaNeoStd.Foundations.OTP
import SigabaNeoStd.Benchmarks.Families.Common
import SigabaNeoStd.Machines.FiniteAlg

/-!
# The "perfectly secret cipher for `L`-bit messages" design family

A design family built from Boneh–Shoup, Chapter 2 (`SigabaNeo.Foundations`): a task is a message
length `L ≥ 1`. The task asks for a **Shannon cipher** (`Foundations.ShannonCipher`) whose message
space is the set of `L`-bit words and whose keys are uniform `L`-bit words: explicit machines for
`E` and `D`, a proof of correctness (`D(k, E(k, m)) = m` for every key and message) and of
perfect security (for a uniform key, the law of `E(k, m)` does not depend on `m`), with no
premises (the registry is empty) and claimed cost at most the cap.

* **Parameters.** `params x = OTP.params 0 L`: `λ = 0` (a Shannon cipher has no security
  parameter; `λ` is only part of the parameter word `(1^λ, 1^ℓ, msgLens)` given to the algorithms),
  keys of `ℓ = L` bits, message lengths `{L}`.
* **Cap.** `OTP.N 0 L`, the exact cost of the one-time pad of `SigabaNeo.Foundations.OTP`
  (two runs of its machine at the clock `1956 n² + 710 n + 80` with `n = 16 L + 13`, plus twice
  its description length `80117100`).
* **Descriptor.** The task with length `L` is the word `1^L` (unary).

What is proved here:

* `perfectCipher_solvable`: every task is solved by the one-time pad (`OTP.shannonCipher_spec`;
  Boneh–Shoup, Theorem 2.2), at the claimed cost `OTP.N 0 L`, exactly the cap.
* `perfectCipher_sameProblem`: two tasks are the same problem only if they have the same message
  length. The probe for `L` is a machine (`probeImpl L`, from `Machine.exists_finiteAlg_det'`) that
  XORs on `L`-bit inputs with the parameter word of `L`, and answers the empty word on every other
  input. It is a Shannon cipher at `L` (`OTP.correct_perfectlySecure_of_xor`), and is not correct
  at any other length `L' ≥ 1`: there it decrypts every ciphertext to the empty word. The
  difference is in the message space the propositions read, not in metadata.

The family is honest about its limits: the one-time pad of the standard library solves every
task, so a solver that finds `OTP.shannonCipher_spec` solves the family uniformly in `L`.
-/

namespace SigabaNeo.Benchmark.PerfectCipher

open SigabaNeo.Foundations

/-- A task: a positive message length. -/
structure Task where
  /-- `L`: the message (and key) length. -/
  msgLen : ℕ
  /-- It is positive. -/
  pos : 0 < msgLen

namespace Task

/-- The serialization: `1^L`. -/
def encode (x : Task) : List Bool := List.replicate x.msgLen true

/-- A nonempty word of ones is a task. -/
def decode (w : List Bool) : Option Task :=
  if h : 0 < w.length ∧ w = List.replicate w.length true then some ⟨w.length, h.1⟩ else none

theorem decode_encode (x : Task) : decode (encode x) = some x := by
  simp [decode, encode, x.pos]

theorem ext' {x y : Task} (h : x.msgLen = y.msgLen) : x = y := by
  cases x; cases y; cases h; rfl

end Task

/-- The parameters of a task: the one-time pad's parameters at `λ = 0` and length `L`. -/
def params (x : Task) : Cipher.Params := OTP.params 0 x.msgLen

/-- The cost cap of a task: the cost of the one-time pad, `OTP.N 0 L`. -/
def cap (x : Task) : ℕ := OTP.N 0 x.msgLen

/-- The (empty) strengths of the empty registry. -/
def emptyStrength : emptyRegistry.Strength := fun n => n.elim

/-- The adapter of the family: the propositions and cost of `ShannonCipher`. -/
def perfectCipher : DesignAdapter where
  Task := Task
  encode := Task.encode
  decode := Task.decode
  decode_encode := Task.decode_encode
  Alg := Cipher.Alg
  sig := Cipher.sig
  Params := Cipher.Params
  params := params
  encodeParams := Cipher.paramsWord
  PropIndex := Fin 2
  prop (i : Fin 2) p impl := if i = 0 then Cipher.Correct p impl else Cipher.PerfectlySecure p impl
  cost _ impl := Cipher.cost impl
  registry := emptyRegistry
  strength := emptyStrength
  cap := cap

/-- The family "perfectly secret cipher for `L`-bit messages" (design). -/
def perfectCipherFamily : Family := perfectCipher.family

/-- The primitive of a task is `ShannonCipher` at its parameters. -/
theorem primitive_eq (x : Task) :
    perfectCipher.primitive x = ShannonCipher (OTP.params 0 x.msgLen) := rfl

/-! ### Solvability -/

/-- **Every task is solved by the one-time pad**, at the claimed cost `OTP.N 0 L` (the cap). -/
theorem perfectCipher_solvable (x : Task) : perfectCipherFamily.Solvable x :=
  ⟨OTP.shannonSubmission _ 0 x.msgLen, OTP.shannonCipher_spec _ 0 x.msgLen,
    fun _ d hd => by simp [OTP.shannonSubmission] at hd, le_rfl⟩

/-! ### The probe -/

/-- The first output of an algorithm whose machine outputs the tuple `[w]`. -/
theorem out1_of_run {I : Impl Cipher.sig} {a : Cipher.Alg} {pw w : List Bool}
    {xs : List (List Bool)} (h : (I.machine a).run (encodeTuple (pw :: xs)) =
      PMF.pure (encodeTuple [w])) : out1 I a pw xs = PMF.pure w := by
  have hlen : (Cipher.sig a).outputs.length = 1 := by
    unfold Cipher.sig; split_ifs <;> rfl
  rw [out1, Impl.run, h, PMF.pure_map, PMF.pure_map, hlen,
    show (1 : ℕ) = [w].length from rfl, decodeTuple_encodeTuple]
  rfl

/-- The first output of an algorithm whose machine outputs the empty tuple: the empty word. -/
theorem out1_of_run_nil {I : Impl Cipher.sig} {a : Cipher.Alg} {pw : List Bool}
    {xs : List (List Bool)} (h : (I.machine a).run (encodeTuple (pw :: xs)) =
      PMF.pure (encodeTuple [])) : out1 I a pw xs = PMF.pure [] := by
  have hlen : (Cipher.sig a).outputs.length = 1 := by
    unfold Cipher.sig; split_ifs <;> rfl
  rw [out1, Impl.run, h, PMF.pure_map, PMF.pure_map, hlen]
  show PMF.pure ((decodeTuple 1 []).getD 0 []) = _
  rw [Fixture.decodeTuple_one_nil]
  rfl

/-- The `L`-bit words. -/
abbrev Word (L : ℕ) := {w : List Bool // w.length = L}

instance (L : ℕ) : Finite (Word L) := (List.finite_length_eq Bool L).to_subtype

/-- The valid inputs of the probe at `L`: the parameter word of `L` and two `L`-bit words. -/
def probeInput (L : ℕ) (ab : Word L × Word L) : List (List Bool) :=
  [Cipher.paramsWord (OTP.params 0 L), ab.1.1, ab.2.1]

theorem probeInput_injective (L : ℕ) : Function.Injective (probeInput L) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ h
  simp only [probeInput, List.cons.injEq, and_true] at h
  obtain ⟨-, rfl, rfl⟩ := h
  rfl

/-- The probe machine at `L`: on `encodeTuple [pw_L, a, b]` with `|a| = |b| = L` it outputs
`encodeTuple [a ⊕ b]`, on every other tuple `encodeTuple []`. -/
theorem exists_probeMachine (L : ℕ) : ∃ M : Machine, M.Deterministic ∧
    (∀ ab, M.run (encodeTuple (probeInput L ab)) =
      PMF.pure (encodeTuple [OTP.xorWord ab.1.1 ab.2.1])) ∧
    ∀ xs, (¬ ∃ ab, probeInput L ab = xs) → M.run (encodeTuple xs) = PMF.pure (encodeTuple []) :=
  Machine.exists_finiteAlg_det' (probeInput L) (probeInput_injective L) _

/-- The probe implementation at `L`: `E` and `D` are both the probe machine. -/
noncomputable def probeImpl (L : ℕ) : Impl Cipher.sig where
  machine _ := (exists_probeMachine L).choose
  deterministic _ _ := (exists_probeMachine L).choose_spec.1

theorem probeImpl_out (L : ℕ) (a : Cipher.Alg) (k w : List Bool) (hk : k.length = L)
    (hw : w.length = L) :
    out1 (probeImpl L) a (Cipher.paramsWord (OTP.params 0 L)) [k, w] =
      PMF.pure (OTP.xorWord k w) :=
  out1_of_run ((exists_probeMachine L).choose_spec.2.1 (⟨k, hk⟩, ⟨w, hw⟩))

/-- The probe is a Shannon cipher at `L`. -/
theorem probeImpl_accept (x : Task) : perfectCipher.SemanticAccept x (probeImpl x.msgLen) := by
  have h := OTP.correct_perfectlySecure_of_xor 0 x.msgLen (probeImpl x.msgLen)
    (fun k m hk hm => probeImpl_out _ _ k m hk hm) (fun k c hk hc => probeImpl_out _ _ k c hk hc)
  intro (i : Fin 2)
  show (if i = 0 then _ else _)
  split_ifs
  · exact h.1
  · exact h.2

/-- The probe for `L` is not correct at any other length `L' ≥ 1`: it decrypts to the empty
word. -/
theorem probeImpl_not_correct {L L' : ℕ} (hL' : 0 < L') (hne : L ≠ L') :
    ¬ Cipher.Correct (OTP.params 0 L') (probeImpl L) := by
  intro hc
  have hout : ∀ (a : Cipher.Alg) (k w : List Bool), k.length = L' →
      out1 (probeImpl L) a (Cipher.paramsWord (OTP.params 0 L')) [k, w] = PMF.pure [] := by
    intro a k w hk
    refine out1_of_run_nil ((exists_probeMachine L).choose_spec.2.2 _ ?_)
    rintro ⟨⟨⟨a', ha'⟩, _⟩, h⟩
    simp only [probeInput, List.cons.injEq] at h
    exact hne (ha'.symm.trans (h.2.1 ▸ hk))
  have h := hc (List.replicate L' false) (List.replicate L' true) (by simp [OTP.params])
    (by simp [Cipher.IsMsg, HasLen, OTP.params])
  unfold Cipher.decryptLaw Cipher.enc Cipher.dec at h
  rw [hout _ _ _ (by simp), PMF.pure_bind, hout _ _ _ (by simp),
    PMF.pure_apply_of_ne _ _ (by cases L' <;> simp_all)] at h
  exact zero_ne_one h

/-! ### Diversity -/

/-- **Two tasks are the same problem only if they are equal**: the probe of the first is accepted
by the first and rejected by every other. -/
theorem perfectCipher_sameProblem {x y : Task} (h : perfectCipherFamily.SameProblem x y) :
    x = y := by
  by_contra hne
  have hy : perfectCipher.SemanticAccept y (probeImpl x.msgLen) :=
    (h (probeImpl x.msgLen)).mp (probeImpl_accept x)
  have hc := hy (0 : Fin 2)
  exact probeImpl_not_correct y.pos (fun e => hne (Task.ext' e)) hc

end SigabaNeo.Benchmark.PerfectCipher
