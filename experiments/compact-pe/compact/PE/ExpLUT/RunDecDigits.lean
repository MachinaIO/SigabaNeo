import PE.ExpLUT.RunKeyGenComponent
import PE.ExpLUT.RunDecRing

/-!
# Transposed gadget decomposition for decryption

Each inner iteration reads one ring and appends all its digits to the completed
prefix of the destination. The suffix keeps its original words throughout.
-/

set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib

namespace DecDigits

def entry (N K : ℕ) (s : Store) (x : String) (q : ℕ) : RR N K :=
  binaryDigit (rv N K s x (q % (2*K) / K * (2*K) + q / (2*K))) (q % K)

/-- The complete list of output words is the single output of the original
zero-offset call, even for raw (noncanonical) input words. -/
theorem meaning {N K : ℕ} (pos : 0 < K) (s : Store) (x : String) (κ : ℕ)
    (env : String → ℕ) (cs : List Bool) :
    GInvT.meaning [2*K, N, K]
      [rdRef κ s env ⟨x, ⟨0, []⟩⟩ (2*(2*K)*N)] cs =
      [rlist N K ((2*K)*(2*K)) (entry N K s x)] := by
  let ref : Ref := ⟨x, ⟨0, []⟩⟩
  change [rlist N K ((2*K)*(2*K)) fun q =>
    binaryDigit (relems N K (rdRef κ s env ref (2*(2*K)*N))
      (q % (2*K) / K * (2*K) + q / (2*K))) (q % K)] = _
  refine congrArg (fun l => [l]) (rlist_congr fun q hq => ?_)
  have hr : q % (2*K) / K < 2 := by
    rw [Nat.div_lt_iff_lt_mul pos]
    exact Nat.mod_lt _ (by omega)
  have hc : q / (2*K) < 2*K := Nat.div_lt_of_lt_mul hq
  have hx : ref.idx.eval κ env = 0 * N := by simp [ref, Index.eval]
  rw [relems_rdRef hx (Nat.mul_le_mul_right N (by nlinarith)), Nat.zero_add]
  rfl

theorem block {N K r d : ℕ} (s : Store) (x : String) (c : ℕ) (hr : r < 2) (hd : d < K) :
    entry N K s x (c*(2*K) + r*K + d) =
      binaryDigit (rv N K s x (r*(2*K) + c)) d := by
  have h : r*K + d < 2*K := by nlinarith
  have hd' : (c*(2*K) + r*K + d) % K = d := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hd]
  unfold entry
  rw [hd', Nat.add_assoc, Nat.add_comm (c*(2*K)), Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.zero_add,
    Nat.add_comm (r*K), Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]

theorem extend {N K p : ℕ} (a : Array ℕ) (f : ℕ → RR N K) :
    wr (wr a 0 (rlist N K p f)) (p*N) (rlist N K K (fun d => f (p+d))) =
      wr a 0 (rlist N K (p+K) f) := by
  have hp : (rlist N K p f).length = p*N := length_rlist_sf _ _ _ _
  simp only [wr, List.take_zero, List.nil_append, List.toList_toArray, Nat.zero_add,
    rlist_add, List.length_append, hp]
  rw [List.take_left' hp, ← List.drop_drop, List.drop_left' hp, List.drop_drop]

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))
variable {env : String → ℕ} {s : Store} {N K : ℕ}

include hc in
theorem one {x z : Ref} {i p : ℕ}
    (safe : Safe impl κ (.call ⟨GDec, GDec.tm⟩ [1,"N","K"] [x] [z]) env)
    (hs : Fits impl κ env s) (hN : env "N" = N) (hK : env "K" = K)
    (hx : x.idx.eval κ env = i*N) (hz : z.idx.eval κ env = p*N) :
    Good NF (fun t => Fits impl κ env t ∧ (∀ b, b ≠ z.buf → t.lookup b = s.lookup b) ∧
      ∀ a, s.lookup z.buf = some a → t.lookup z.buf = some (wr a (p*N)
        (rlist N K K (fun d => binaryDigit (rv N K s x.buf i) d))))
      (Node.run impl κ H (.call ⟨GDec, GDec.tm⟩ [1,"N","K"] [x] [z]) env s) := by
  rw [← hz]
  refine call1_vals impl κ H NF hc safe hs (fun cs => ?_)
  change GDec.meaning _ _ cs = _
  rw [show ([1,"N","K"] : List Size).map (·.eval κ env) = [1,N,K] by
    simp [Size.eval, hN, hK], reads_GDec]
  change [rlist N K (1*K) fun q =>
    binaryDigit (relems N K (rdRef κ s env x (1*N)) (q/K)) (q%K)] = _
  rw [one_mul]
  refine congrArg (fun l => [l]) (rlist_congr fun q hq => ?_)
  rw [Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq, relems_rdRef hx (by simp), Nat.add_zero]

include hc in
/-- The exact array update, including any unused tail of the output buffer. -/
theorem run {x z : String} (safe : Safe impl κ (digitRows x z) env)
    (hs : Fits impl κ env s) (hN : env "N" = N) (hK : env "K" = K)
    (hn : env "C2" = 2*K) (pos : 0 < K) (sep : x ≠ z) :
    Good NF (fun t => Fits impl κ env t ∧ (∀ b, b ≠ z → t.lookup b = s.lookup b) ∧
      ∃ a, s.lookup z = some a ∧ (2*K)*(2*K)*N ≤ a.size ∧
        t.lookup z = some (wr a 0 (rlist N K ((2*K)*(2*K)) (entry N K s x))))
      (Node.run impl κ H (digitRows x z) env s) := by
  obtain ⟨nc, sc⟩ := safe
  obtain ⟨_, sr⟩ := sc 0 (by simp [Size.eval, hn, pos])
  have first := sr 0 (by change 0 < 2; decide)
  obtain ⟨b, hb, _⟩ := (bufOK_iff _ _).mp (first.2.2.2.2.2 _ (List.Mem.head _))
  obtain ⟨a, ha, sz, _⟩ := hs z b hb
  let f := entry N K s x
  let I := fun p t => Fits impl κ env t ∧ (∀ y, y ≠ z → t.lookup y = s.lookup y) ∧
    t.lookup z = some (wr a 0 (rlist N K p f))
  have init : I (0*(2*K)) s := by
    refine ⟨hs, fun _ _ => rfl, ?_⟩
    simp [ha, wr]
  unfold digitRows
  refine good_mono NF ?_ (good_loop impl κ H NF (fun c => I (c*(2*K))) ?_ init)
  · intro t ht
    change I (env "C2" * (2*K)) t at ht
    rw [hn] at ht
    obtain ⟨fit, keep, wt⟩ := ht
    refine ⟨fit, keep, a, ha, ?_, wt⟩
    obtain ⟨a', ha', sz', _⟩ := fit z b hb
    rw [wt] at ha'
    cases ha'
    rw [← sz] at sz'
    simp only [wr, List.take_zero, List.nil_append, List.size_toArray, List.length_append,
      length_rlist_sf] at sz'
    omega
  intro c hc' t ht
  obtain ⟨nr, sr⟩ := sc c hc'
  have finish : I ((c+1)*(2*K)) = I (c*(2*K) + Size.eval κ (bindVar env "gc" c) 2 * K) := by
    rw [Nat.succ_mul]; rfl
  rw [finish]
  refine good_loop impl κ H NF (fun r => I (c*(2*K) + r*K)) ?_ (by simpa using ht)
  rintro r hr u ⟨hu, ku, wu⟩
  have fit := (fits_bindVar impl κ r nr u).mpr ((fits_bindVar impl κ c nc u).mpr hu)
  refine good_mono NF ?_ (one impl κ H NF hc (sr r hr) fit
    (N := N) (K := K) (i := r*(2*K)+c) (p := c*(2*K)+r*K)
    (by simp [bindVar, hN]) (by simp [bindVar, hK])
    (by simp [Index.eval, Size.eval, bindVar, hN, hn]; ring)
    (by simp [Index.eval, Size.eval, bindVar, hN, hK, hn]; ring))
  rintro v ⟨hv, kv, wv⟩
  refine ⟨(fits_bindVar impl κ c nc v).mp ((fits_bindVar impl κ r nr v).mp hv),
    fun y hy => (kv y hy).trans (ku y hy), ?_⟩
  have digits : rlist N K K (fun d => binaryDigit (rv N K u x (r*(2*K)+c)) d) =
      rlist N K K (fun d => f (c*(2*K)+r*K+d)) := by
    refine rlist_congr fun d hd => ?_
    rw [rv_congr (ku x sep)]
    exact (block s x c hr hd).symm
  have w := wv _ wu
  dsimp only at w
  rw [digits, extend] at w
  rw [Nat.succ_mul r, ← Nat.add_assoc]
  exact w

include hc in
theorem ringResult {x z : String} (safe : Safe impl κ (digitRows x z) env)
    (hs : Fits impl κ env s) (hN : env "N" = N) (hK : env "K" = K)
    (hn : env "C2" = 2*K) (pos : 0 < K) (sep : x ≠ z) :
    Good NF (fun t => Fits impl κ env t ∧ RingOut N K s t z 0 ((2*K)*(2*K))
      (fun q => binaryDigit (rv N K s x (0 + (q % (2*K) / K * (2*K) + q / (2*K)))) (q % K)))
      (Node.run impl κ H (digitRows x z) env s) := by
  refine good_mono NF ?_ (run impl κ H NF hc safe hs hN hK hn pos sep)
  rintro t ⟨fit, keep, a, ha, bound, wt⟩
  have le : 0*N + (2*K)*(2*K)*N ≤ a.size := by simpa using bound
  rw [← zero_mul N] at wt
  refine ⟨fit, keep, fun q hq => ?_, fun p hp => ?_⟩
  · rw [rv_of_lookup wt, relems_wr_rlist pos a 0 _ le, ite_eq_left (by omega)]
    simp [entry]
  · rw [rv_of_lookup wt, relems_wr_rlist pos a 0 _ le, ite_eq_right (by omega), rv_of_lookup ha]

end DecDigits
end AdvancedCryptography.ExpLUT.Arch
