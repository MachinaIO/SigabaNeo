import SigabaNeoStd.GPU.Prefix
import SigabaNeoStd.Lattices.Algo.Rejection
import SigabaNeoStd.Lattices.GPU.Circuit.Uniform
import SigabaNeoStd.Lattices.GPU.Circuit.Residue
import SigabaNeoStd.Lattices.GPU.Circuit.ByteViews

/-! # Laws of the uniform samplers

Use one uniform 64-bit word per trial. The packed two-limb sampler keeps
only the low 33 bits. The RNS sampler takes all 64 bits and divides the
tape into disjoint rows. The original status bit and every output word
are part of the observation in both cases.
-/
namespace SigabaNeo.Lattices.GPU
open PtxSym Fixed Hardware Algo
open Cslib.Probability.PMF

set_option maxHeartbeats 1200000

namespace Draws

variable {n : ℕ}

private def words (r : Tape (8*(8*n))) (i : Fin n) : Fin (2^64) :=
  ⟨(wordAt (tapeBytes r) i).toNat, UInt64.toNat_lt _⟩

private theorem injective (n : ℕ) : Function.Injective (words (n := n)) := by
  have restore (r : Tape (8*(8*n))) : ofWords n (wordAt (tapeBytes r)) = tapeBytes r := by
    have h := buffer_tape (n := n) (BitVec.ofFin r)
    rw [BitVec.toFin_ofFin] at h
    rw [← h, funext (wordAt_buffer _)]
    rfl
  intro r s e
  apply digitsLE_injective (8*n)
  apply bytesOfFn_injective
  change tapeBytes r = tapeBytes s
  rw [← restore r, ← restore s]
  exact ofWords_congr fun i hi => UInt64.toNat_inj.mp (congrArg Fin.val (congrFun e ⟨i, hi⟩))

private noncomputable def group (n : ℕ) : Tape (8*(8*n)) ≃ (Fin n → Fin (2^64)) :=
  Equiv.ofBijective words <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective n, by
      rw [Fintype.card_pi_const, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
      congr 1
      omega⟩

theorem law {α : Type} (f : ByteArray → α) (g : (Fin n → Fin (2^64)) → α)
    (h : ∀ b r, (∀ i : Fin n, (wordAt b i).toNat = (r i).val) → f b = g r) :
    (uniformCoinBytes (8*n)).map f =
      (uniformOfFintype (Fin n → Fin (2^64))).map g := by
  rw [tapeBytes_map, Fixed.law, ← uniformOfFintype_map_equiv (group n), PMF.map_comp]
  exact congrArg (fun u => (uniformOfFintype (Tape (8*(8*n)))).map u)
    (funext fun r => h _ (group n r) (fun _ => rfl))

def low (x : Fin (2^64)) := Fin.ofNat (2^33) x.val

private theorem low_law :
    (uniformOfFintype (Fin (2^64))).map low = uniformOfFintype (Fin (2^33)) := by
  refine Eq.trans ?_ (prefix_law (by decide : 33 ≤ 64))
  apply congrArg (fun f => (uniformOfFintype (Fin (2^64))).map f)
  funext x
  apply Fin.ext
  change x.val % 2^33 = ((BitVec.ofFin x).extractLsb' 0 33).toNat
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofFin]

theorem low_words (t : ℕ) :
    (uniformOfFintype (Fin t → Fin (2^64))).map (fun r i => low (r i)) =
      uniformOfFintype (Fin t → Fin (2^33)) := by
  have h := pi_map (fun _ : Fin t => uniformOfFintype (Fin (2^64))) (fun _ => low)
  simp only [low_law, pi_uniformOfFintype] at h
  exact h.symm

end Draws

namespace Residue

def outcome : Option (Fin modulus) → Bool × UInt64
  | none => (false, 0)
  | some x => (true, UInt64.ofNat (x.val % 65537 + 2^32*(x.val % 79873)))

theorem scan_first (b : ByteArray) (i t : ℕ) (r : Fin t → Fin (2^33))
    (h : ∀ j : Fin t, draw33 b (i+j.val) = (r j).val) :
    scan b i t = outcome (Rejection.first (2^33) modulus t r) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have head : draw33 b i = (r 0).val := h 0
    rw [scan, Rejection.first, head, show 2^33 / modulus * modulus = modulus by decide]
    split
    · rename_i hm
      have hz := Nat.mod_eq_of_lt hm
      rw [outcome, Fin.val_ofNat, hz]
      refine congrArg (Prod.mk true) (UInt64.toNat_inj.mp ?_)
      rw [result, pair_residues hm, toNat_ofNat_lt (by omega)]
    · exact ih (i+1) _ fun j => by
        rw [show i+1+j.val = i+j.succ.val by rw [Fin.val_succ]; omega]
        exact h j.succ

end Residue

namespace WordOps

/-- One byte is the complete interval, with no unused bits. -/
theorem uniformIntervalSample_law (x : Env []) :
    uniformIntervalSample.circuit.law x = (uniformOfFintype (Fin 256)).map
      (fun z => Bundle.cons (Val.mk (t := .uint octet) (BitVec.ofFin z)) .nil) := by
  rw [← uniformIntervalSample_distribution, tapeBytes_map, Fixed.law]
  apply congrArg (fun f => (uniformOfFintype (Fin 256)).map f)
  funext r
  exact congrArg (fun v => Bundle.cons (Val.mk (t := .uint octet) v) .nil)
    ((byte_slice (n := 1) (BitVec.ofFin r) 0 (by decide)).trans
      (BitVec.extractLsb'_eq_cast (by decide)))

/-- The two limbs encode the same successful candidate. Exhaustion sets
the status bit and writes two zero limbs. -/
theorem uniformResidueSample_law (x : Env []) :
    uniformResidueSample.circuit.law x =
      (Rejection.law (2^33) Residue.modulus 128).map (Residue.value ∘ Residue.outcome) := by
  rw [← uniformResidueSample_distribution, Rejection.law, ← Draws.low_words, PMF.map_comp,
    PMF.map_comp]
  apply Draws.law (n := 128)
  intro b r hr
  exact congrArg Residue.value (Residue.scan_first b 0 128 (fun i => Draws.low (r i)) fun j => by
    rw [Nat.zero_add, Residue.draw33, hr j]
    rfl)

end WordOps

namespace Rns

def trialResult {q : ℕ} : Option (Fin q) → Bool × UInt64
  | none => (false, 0)
  | some z => (true, UInt64.ofNat z.val)

private theorem limit_lt {q : ℕ} (hq : 3 ≤ q) (odd : q % 2 = 1) :
    uniformLimit 64 q < 2^64 := by
  have coprime : Nat.Coprime q (2^64) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)).pow_right _
  have hd : ¬ q ∣ 2^64 := fun h => (show q ≠ 1 by omega) (coprime.eq_one_of_dvd h)
  exact lt_of_le_of_ne (Nat.div_mul_le_self _ _) fun h => hd ⟨2^64 / q, h.symm.trans (Nat.mul_comm _ _)⟩

private theorem coeff_first {q : ℕ} [NeZero q] (hq : 3 ≤ q) (hQ : 2*q ≤ 2^64)
    (odd : q % 2 = 1) (b : ByteArray) (i t : ℕ) (r : Fin t → Fin (2^64))
    (h : ∀ j : Fin t, (wordAt b (i+j.val)).toNat = (r j).val) :
    uniformCoeffRaw q (UInt64.ofNat (uniformLimit 64 q)) b i t =
      trialResult (Rejection.first (2^64) q t r) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have head : (wordAt b i).toNat = (r 0).val := h 0
    rw [trials_cons, Rejection.first]
    dsimp only
    rw [head, toNat_ofNat_lt (limit_lt hq odd), uniformLimit]
    split
    · rw [remWord64_eq_mod hq hQ, head, trialResult, Fin.val_ofNat]
    · exact ih (i+1) _ fun j => by
        rw [show i+1+j.val = i+j.succ.val by rw [Fin.val_succ]; omega]
        exact h j.succ

/-- Preserve successful coefficients even when another row failed. -/
def encodeTrials (p : RnsUniformParam) (z : Fin p.N → Option (Fin p.q)) :
    Env [.uint (sampleWidth p.N)] :=
  let f := fun i => if h : i < p.N then trialResult (z ⟨i,h⟩) else (false, 0)
  sampleValue p.N ((List.range p.N).any fun i => !(f i).1) (fun i => (f i).2)

private theorem sample_eq {p : RnsUniformParam} (b : ByteArray) (z : Fin p.N → Option (Fin p.q))
    (hz : ∀ i : Fin p.N, uniformCoeffRaw p.q (UInt64.ofNat (uniformLimit p.w p.q)) b
      (i.val*p.trials) p.trials = trialResult (z i)) :
    sampleOutput p b = encodeTrials p z := by
  let f := fun i => uniformCoeffRaw p.q (UInt64.ofNat (uniformLimit p.w p.q)) b
    (i*p.trials) p.trials
  let g := fun i => if h : i < p.N then trialResult (z ⟨i,h⟩) else (false, 0)
  have eq (i : ℕ) (hi : i < p.N) : f i = g i := by
    unfold g
    rw [dite_eq_left hi]
    exact hz ⟨i,hi⟩
  have flags (k : ℕ) (hk : k ≤ p.N) :
      uniformAbortedPrefix p b k = (List.range k).any fun i => !(g i).1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [uniformAbortedPrefix_succ, ih (by omega), List.range_succ, List.any_append,
        List.any_cons, List.any_nil, Bool.or_false, ← eq k hk]
  have vals : packWords p.N (fun i => (f i).2) = packWords p.N (fun i => (g i).2) := by
    apply word_ext
    intro i hi
    rw [read_packWords _ _ hi, read_packWords _ _ hi, eq i hi]
  unfold sampleOutput encodeTrials sampleValue
  dsimp only
  rw [flags _ le_rfl]
  exact congrArg (fun a => Bundle.cons (Val.mk (t := .uint (sampleWidth p.N))
    (BitVec.ofBool ((List.range p.N).any fun i => !(g i).1) ++ a)) .nil) vals

private def rows (n t : ℕ) : (Fin (n*t) → Fin (2^64)) ≃ (Fin n → Fin t → Fin (2^64)) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)

/-- The independent laws for the per-coefficient trials are pushed through
one observation that collects their words and a single shared failure bit. -/
theorem uniformSample_law (p : RnsUniformParam) [NeZero p.q] (h : rnsUniformSampleFits p)
    (x : Env []) :
    (uniformSample p h).circuit.law x =
      (pi (fun _ : Fin p.N => Rejection.law (2^64) p.q p.trials)).map (encodeTrials p) := by
  rw [← uniformSample_distribution]
  unfold Rejection.law
  rw [pi_map, pi_uniformOfFintype, ← uniformOfFintype_map_equiv (rows p.N p.trials),
    PMF.map_comp, PMF.map_comp]
  apply Draws.law (n := p.N*p.trials)
  intro b r hr
  refine sample_eq (p := p) b
    (fun i => Rejection.first (2^64) p.q p.trials (rows p.N p.trials r i)) ?_
  intro i
  obtain ⟨_,_,hq,odd,hQ,hw,_⟩ := h
  rw [hw] at hQ ⊢
  apply coeff_first hq hQ odd
  intro j
  have he : i.val*p.trials + j.val = (finProdFinEquiv (i,j)).val := by
    rw [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
  rw [he, hr]
  rfl

end Rns
end SigabaNeo.Lattices.GPU
