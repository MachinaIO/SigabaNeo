import SigabaNeoStd.Foundations.PolyUHF
import SigabaNeoStd.Benchmarks.Families.PerfectCipherDesign

/-!
# The "polynomial `ε`-UHF modulo a Mersenne prime" design family

A design family built from Boneh–Shoup, Section 7.2.1 (`SigabaNeo.Foundations`): a task is a pair
`(K, ℓ)` with `K` one of eight Mersenne exponents (`mersenneExp`: `5, 7, 13, 17, 19, 31, 61, 89`)
and `1 ≤ ℓ` with `ℓ + 1 < 2^K`. It asks for an **`ε`-bounded universal hash function**
(`Foundations.EpsUHF`) with keys uniform in `{0,1}^K`, messages of `v (K − 1)` bits for `v ≤ ℓ`,
digests in `{0,1}^K` and `ε = (ℓ + 1)/2^K` (`PolyUHF.uhfParams K ℓ`): an explicit machine for
`H`, a proof that it maps keys and messages to `K`-bit digests, and that two distinct messages
collide with probability at most `ε` over the key; no premises (the registry is empty), claimed
cost at most the cap.

* **Cap.** Constant in the family index. Each descriptor fixes its parameters and machine.
* **Descriptor.** The index of `K` in `mersenneExp` as 3 bits (least significant first), then
  `1^ℓ`.

What is proved here:

* `polyUHF_solvable`: every task is solved by `H_poly` (`PolyUHF.epsUHF_spec`; Boneh–Shoup,
  Lemma 7.2), at the claimed cost equal to the cap; `2^K − 1` is prime by Lucas–Lehmer
  (`mersenneExp_prime`).
* `polyUHF_sameProblem`: two tasks are the same problem only if they are equal. The probe of
  `(K, ℓ)` (`probeImpl`, from `Machine.exists_finiteAlg_det'`) computes `H_poly` on keys of `K`
  bits and messages of at most `ℓ (K − 1)` bits with the parameter word of `(K, ℓ)`, and answers
  the empty word on every other input. It is accepted at `(K, ℓ)`
  (`PolyHash.digestWF_of_hash`, `PolyHash.epsUHF_of_hash`), and its digests are not `K'`-bit words
  at a task with another key length `K'`, nor at a task with the same `K` and more blocks (a
  longer message). So different tasks differ in their key or message spaces, which the
  propositions read.

As for the cipher family, the library's `H_poly` solves every task uniformly in `(K, ℓ)`.
-/

namespace SigabaNeo.Benchmark.PolyUHF

open SigabaNeo.Foundations SigabaNeo.Lattices.Algo

/-- Eight Mersenne exponents: `2^K − 1` is prime for each. -/
def mersenneExp : Fin 8 → ℕ := ![5, 7, 13, 17, 19, 31, 61, 89]

theorem mersenneExp_injective : Function.Injective mersenneExp := by decide

theorem five_le_mersenneExp (i : Fin 8) : 5 ≤ mersenneExp i := by
  fin_cases i <;> decide

/-- Lucas–Lehmer for the eight exponents. -/
theorem mersenneExp_prime (i : Fin 8) : (2 ^ mersenneExp i - 1).Prime := by
  fin_cases i
  · exact lucas_lehmer_sufficiency 5 (by norm_num) (by norm_num)
  · exact lucas_lehmer_sufficiency 7 (by norm_num) (by norm_num)
  · exact lucas_lehmer_sufficiency 13 (by norm_num) (by norm_num)
  · exact lucas_lehmer_sufficiency 17 (by norm_num) (by norm_num)
  · exact lucas_lehmer_sufficiency 19 (by norm_num) (by norm_num)
  · exact lucas_lehmer_sufficiency 31 (by norm_num) (by norm_num)
  · exact lucas_lehmer_sufficiency 61 (by norm_num) (by norm_num)
  · exact lucas_lehmer_sufficiency 89 (by norm_num) (by norm_num)

/-- A task: a Mersenne exponent `K` (by its index) and a number of blocks `ℓ ≥ 1` with
`ℓ + 1 < 2^K` (so that `ε < 1`). -/
structure Task where
  /-- The index of `K` in `mersenneExp`. -/
  idx : Fin 8
  /-- `ℓ`: messages have at most `ℓ` blocks. -/
  blocks : ℕ
  /-- `1 ≤ ℓ`. -/
  pos : 0 < blocks
  /-- `ε = (ℓ + 1)/2^K < 1`. -/
  lt : blocks + 1 < 2 ^ mersenneExp idx

namespace Task

/-- `K`. -/
def K (x : Task) : ℕ := mersenneExp x.idx

/-- The three bits of an index, least significant first. -/
def bits3 (i : Fin 8) : List Bool := [i.val % 2 == 1, i.val / 2 % 2 == 1, i.val / 4 % 2 == 1]

/-- The index three bits write. -/
def val3 (a b c : Bool) : ℕ := a.toNat + 2 * b.toNat + 4 * c.toNat

theorem val3_lt (a b c : Bool) : val3 a b c < 8 := by
  cases a <;> cases b <;> cases c <;> decide

theorem val3_bits3 (i : Fin 8) : val3 (i.val % 2 == 1) (i.val / 2 % 2 == 1) (i.val / 4 % 2 == 1) =
    i.val := by
  revert i; decide

/-- The serialization: the three bits of the index, then `1^ℓ`. -/
def encode (x : Task) : List Bool := bits3 x.idx ++ List.replicate x.blocks true

/-- Its inverse. -/
def decode : List Bool → Option Task
  | a :: b :: c :: rest =>
    if h : rest = List.replicate rest.length true ∧ 0 < rest.length ∧
        rest.length + 1 < 2 ^ mersenneExp ⟨val3 a b c, val3_lt a b c⟩ then
      some ⟨⟨val3 a b c, val3_lt a b c⟩, rest.length, h.2.1, h.2.2⟩
    else none
  | _ => none

theorem decode_encode (x : Task) : decode (encode x) = some x := by
  obtain ⟨i, l, hl, hlt⟩ := x
  have e : (⟨val3 (i.val % 2 == 1) (i.val / 2 % 2 == 1) (i.val / 4 % 2 == 1),
      val3_lt _ _ _⟩ : Fin 8) = i := Fin.ext (val3_bits3 i)
  simp [encode, bits3, decode, e, hl, hlt]

theorem ext' {x y : Task} (hi : x.idx = y.idx) (hl : x.blocks = y.blocks) : x = y := by
  cases x; cases y; cases hi; cases hl; rfl

end Task

/-- The parameters of a task: those of `H_poly` at `(K, ℓ)`. -/
def params (x : Task) : UHF.BoundParams := PolyUHF.uhfParams x.K x.blocks

/-- The cost cap of a task: the cost of `H_poly`. -/
def cap (_ : Task) : CostRate := ⊥

/-- The adapter of the family: the propositions and cost of `EpsUHF`. -/
def polyUHF : DesignAdapter where
  Task := Task
  encode := Task.encode
  decode := Task.decode
  decode_encode := Task.decode_encode
  Alg := UHF.Alg
  sig := UHF.sig
  Params := UHF.BoundParams
  params x _ := params x
  encodeParams := UHF.boundParamsWord
  PropIndex := Fin 2
  target _ := Growth.linearExponent
  prop (i : Fin 2) _ ps is := ∀ n,
    let p := ps n
    let impl := is n
    if i = 0 then
      UHF.DigestWellFormed impl (UHF.boundParamsWord p) p.keyLen p.digestLen p.msgLens
    else UHF.EpsUHF p impl
  cost _ impl := UHF.cost impl
  registry := emptyRegistry
  strength := PerfectCipher.emptyStrength
  cap := cap

/-- The family "polynomial `ε`-UHF modulo a Mersenne prime" (design). -/
def polyUHFFamily : Family := polyUHF.family

/-- The primitive of a task is `EpsUHF` at its parameters. -/
theorem primitive_eq (x : Task) : polyUHF.primitive x = EpsUHF (fun _ => PolyUHF.uhfParams x.K x.blocks) :=
  rfl

/-! ### Solvability -/

/-- **Every task is solved by `H_poly`**, at the claimed cost equal to the cap. -/
theorem polyUHF_solvable (x : Task) : polyUHFFamily.Solvable x :=
  ⟨PolyUHF.uhfSubmission _ x.K x.blocks,
    PolyUHF.epsUHF_spec _ x.K x.blocks (mersenneExp_prime x.idx),
    fun _ d hd => by simp [PolyUHF.uhfSubmission] at hd, bot_le⟩

/-! ### The probe -/

/-- `H(k, m)` of an implementation whose machine outputs the tuple `[w]`. -/
theorem hash_of_run {I : Impl UHF.sig} {pw k m w : List Bool}
    (h : (I.machine UHF.Alg.hash).run (encodeTuple [pw, k, m]) = PMF.pure (encodeTuple [w])) :
    UHF.hash I pw k m = PMF.pure w := by
  rw [UHF.hash, out1, Impl.run, h, PMF.pure_map, PMF.pure_map,
    show (UHF.sig UHF.Alg.hash).outputs.length = [w].length from rfl, decodeTuple_encodeTuple]
  rfl

/-- `H(k, m)` of an implementation whose machine outputs the empty tuple: the empty word. -/
theorem hash_of_run_nil {I : Impl UHF.sig} {pw k m : List Bool}
    (h : (I.machine UHF.Alg.hash).run (encodeTuple [pw, k, m]) = PMF.pure (encodeTuple [])) :
    UHF.hash I pw k m = PMF.pure [] := by
  rw [UHF.hash, out1, Impl.run, h, PMF.pure_map, PMF.pure_map]
  show PMF.pure ((decodeTuple 1 []).getD 0 []) = _
  rw [Fixture.decodeTuple_one_nil]
  rfl

/-- The valid inputs of the probe at `x`: a `K`-bit key and a message of at most `ℓ (K − 1)`
bits. -/
abbrev ProbeIn (x : Task) :=
  {km : List Bool × List Bool // km.1.length = x.K ∧ km.2.length ≤ x.blocks * (x.K - 1)}

instance (x : Task) : Finite (ProbeIn x) :=
  Set.Finite.to_subtype (Set.Finite.subset ((List.finite_length_eq Bool x.K).prod
    (List.finite_length_le Bool (x.blocks * (x.K - 1)))) fun _ h => h)

/-- The tuple of a valid input. -/
def probeInput (x : Task) (km : ProbeIn x) : List (List Bool) :=
  [UHF.boundParamsWord (params x), km.1.1, km.1.2]

theorem probeInput_injective (x : Task) : Function.Injective (probeInput x) := by
  rintro ⟨⟨k, m⟩, _⟩ ⟨⟨k', m'⟩, _⟩ h
  simp only [probeInput, List.cons.injEq, and_true] at h
  obtain ⟨-, rfl, rfl⟩ := h
  rfl

/-- The probe machine at `x`. -/
theorem exists_probeMachine (x : Task) : ∃ M : Machine, M.Deterministic ∧
    (∀ km, M.run (encodeTuple (probeInput x km)) =
      PMF.pure (encodeTuple [PolyHash.hashW x.K km.1.1 km.1.2])) ∧
    ∀ xs, (¬ ∃ km, probeInput x km = xs) → M.run (encodeTuple xs) = PMF.pure (encodeTuple []) :=
  Machine.exists_finiteAlg_det' (probeInput x) (probeInput_injective x) _

/-- The probe implementation at `x`. -/
noncomputable def probeImpl (x : Task) : Impl UHF.sig where
  machine _ := (exists_probeMachine x).choose
  deterministic _ _ := (exists_probeMachine x).choose_spec.1

theorem two_le_K (x : Task) : 2 ≤ x.K := le_trans (by norm_num) (five_le_mersenneExp x.idx)

/-- The probe computes `H_poly` on the keys and messages of `x`. -/
theorem probeImpl_hash (x : Task) (k m : List Bool) (hk : k.length = x.K)
    (hm : UHF.IsMsg (PolyHash.msgLens x.K x.blocks) m) :
    UHF.hash (probeImpl x) (UHF.boundParamsWord (PolyUHF.uhfParams x.K x.blocks)) k m =
      PMF.pure (PolyHash.hashW x.K k m) := by
  obtain ⟨v, hv, hlen⟩ := (PolyHash.isMsg_iff (two_le_K x) m).mp hm
  exact hash_of_run ((exists_probeMachine x).choose_spec.2.1
    ⟨(k, m), hk, by rw [hlen]; exact Nat.mul_le_mul_right _ hv⟩)

/-- The probe is accepted at `x`. -/
theorem probeImpl_accept (x : Task) : polyUHF.SemanticAccept x (fun _ => probeImpl x) := by
  have : Fact (2 ^ x.K - 1).Prime := ⟨mersenneExp_prime x.idx⟩
  intro (i : Fin 2) n
  show (if i = 0 then _ else _)
  split_ifs
  · exact PolyHash.digestWF_of_hash _ _ _ _ _ (fun k m => length_encM _ _) (probeImpl_hash x)
  · exact PolyHash.epsUHF_of_hash (two_le_K x) x.blocks (params x) rfl rfl rfl _
      (probeImpl_hash x)

/-- The probe of `x` is rejected at `y` when `y` has another key length or more blocks: some key
and message of `y` get the empty digest. -/
theorem probeImpl_reject {x y : Task} (h : x.K ≠ y.K ∨ (x.K = y.K ∧ x.blocks < y.blocks)) :
    ¬ polyUHF.SemanticAccept y (fun _ => probeImpl x) := by
  intro hs
  have hwf : UHF.DigestWellFormed (probeImpl x) (UHF.boundParamsWord (params y)) y.K y.K
      (PolyHash.msgLens y.K y.blocks) := hs (0 : Fin 2) 0
  -- the key `0^K'` and the message of `ℓ'` blocks of ones
  let k := List.replicate y.K false
  let m := List.replicate (y.blocks * (y.K - 1)) true
  have hm : UHF.IsMsg (PolyHash.msgLens y.K y.blocks) m :=
    (PolyHash.isMsg_iff (two_le_K y) m).mpr ⟨y.blocks, le_rfl, by simp [m]⟩
  have hnil : UHF.hash (probeImpl x) (UHF.boundParamsWord (params y)) k m = PMF.pure [] := by
    refine hash_of_run_nil ((exists_probeMachine x).choose_spec.2.2 _ ?_)
    rintro ⟨⟨⟨k', m'⟩, hk', hm'⟩, he⟩
    simp only [probeInput, List.cons.injEq] at he
    obtain ⟨-, rfl, rfl, -⟩ := he
    simp only [k, m, List.length_replicate] at hk' hm'
    rcases h with h | ⟨-, h⟩
    · exact h hk'.symm
    · have h4 : 1 ≤ x.K - 1 := by have := two_le_K x; omega
      rw [hk'] at hm'
      have := Nat.le_of_mul_le_mul_right hm' h4
      omega
  have := hwf k m (by simp [k]) hm
  rw [hnil] at this
  simp only [prob, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, List.length_nil] at this
  have h5 := five_le_mersenneExp y.idx
  split_ifs at this with hc
  · unfold Task.K at hc; omega
  · simp at this

/-! ### Diversity -/

/-- **Two tasks are the same problem only if they are equal.** -/
theorem polyUHF_sameProblem {x y : Task} (h : polyUHFFamily.SameProblem x y) : x = y := by
  have hK : x.K = y.K := by
    by_contra hne
    exact probeImpl_reject (Or.inl hne) ((h (fun _ => probeImpl x)).mp (probeImpl_accept x))
  have hl : x.blocks = y.blocks := by
    rcases lt_trichotomy x.blocks y.blocks with hl | hl | hl
    · exact absurd ((h (fun _ => probeImpl x)).mp (probeImpl_accept x)) (probeImpl_reject (Or.inr ⟨hK, hl⟩))
    · exact hl
    · exact absurd ((h (fun _ => probeImpl y)).mpr (probeImpl_accept y))
        (probeImpl_reject (Or.inr ⟨hK.symm, hl⟩))
  exact Task.ext' (mersenneExp_injective hK) hl

end SigabaNeo.Benchmark.PolyUHF
