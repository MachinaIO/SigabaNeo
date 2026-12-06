import PE.Impl.RingBTVW.FamilyHonestCost
import PE.Impl.RingBTVW.Params.FamilyDegrees

/-! A pointwise lower bound on the clock of the KeyGen input guard. -/
namespace AdvancedEncryption.RingBTVW.Family

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Every charged tail step scans the input tape, which this guard keeps intact. -/
private theorem tailClock {j} (u : Fin 3 → Fin j) (h : u 0 ≠ u 2) (i : ℕ) (l : Fin j → ℕ) :
    i * l (u 0) ≤ Prog.timeBoundT (Prog.map u (tailsP 2 i)) l := by
  induction i generalizing l with
  | zero => simp
  | succ i ih =>
    simp only [tailsP, Prog.map, Prim.map, Prog.timeBoundT, Prog.lenBoundT, Prim.lenT]
    specialize ih (Function.update l (u 2) (l (u 2) - 1))
    rw [Function.update_of_ne h] at ih
    have := le_supB l (u 0)
    rw [Nat.succ_mul]
    omega

private theorem guardClock (k : ℕ) (l : Fin 256 → ℕ) :
    k * l 255 ≤ Prog.timeBoundT (Prog.map uL (leP k)) l := by
  let m := Function.update (Function.update l (uL 1) 0) (uL 2) (l 255)
  have ht := tailClock uL (by decide) k m
  have hm : m (uL 0) = l 255 := by
    simp only [m, Function.update_of_ne (by decide : uL 0 ≠ uL 2),
      Function.update_of_ne (by decide : uL 0 ≠ uL 1)]; rfl
  rw [hm] at ht
  simp only [leP,Prog.map,Prog.timeBoundT,Prog.lenBoundT,Prim.map,Prim.lenT]
  have eq : Function.update l (uL 1) 0 (uL 0) = l 255 := by
    rw [Function.update_of_ne (by decide : uL 0 ≠ uL 1)]; rfl
  rw [eq]
  exact ht.trans (by dsimp only [m]; omega)

private theorem guardInput {N K k : ℕ} (hk : 2^K < 2^k) (c : Conf N K k) :
    N^2 * K * k^3 ≤ nKG hk c := by
  simp only [nKG,fixLen,Enum.length_prod,Algo.len_fin,Prog.len_trap,Prog.len_Attr,
    Prog.len_Index,show nA = 128 from rfl]
  nlinarith only [Nat.zero_le ((pw).length),Nat.zero_le c.L,Nat.zero_le c.d,
    Nat.zero_le (c.d*(N*K)),Nat.zero_le (k*(N*K)),Nat.zero_le (N*K),
    Nat.zero_le (N^2*K*k^3)]

private theorem lowerInput (n : ℕ) : n^16 ≤ nKG (digit_capacity n) (config n) := by
  have hp := Nat.pow_le_pow_left (index_le n) 16
  have hd : modulusBits n ≤ digits n := by unfold digits; omega
  apply hp.trans
  apply le_trans _ (guardInput (digit_capacity n) (config n))
  calc (128*scale n)^16 ≤ (degree n)^2 * modulusBits n * (modulusBits n)^3 := by
          rw [degree_eq,modulusBits_eq]; ring_nf; omega
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 3)

private theorem inputPolynomial {N K k d : ℕ → ℕ} (hN : PolyCost N 4) (hK : PolyCost K 2)
    (hk : PolyCost k 2) (hd : PolyCost d 6) (header cap : ℕ) :
    PolyCost (fun n =>
      2 * header + 1 + (2 * (1 * (d n * (N n * K n)) +
        (1 * ((1 + (2 * k n + 2 * k n)) * (N n * K n)) +
          (nA * (2 * (2 * k n * (k n * N n))) * (1 * (2 * k n * (N n * K n))) +
            N n * K n)) + (1 * (2 * k n * (N n * K n)) + N n * K n)) + 1) +
            (2 * cap + 1)) 16 := by
  apply PolyCost.weaken
  · poly_cost
  · decide

theorem key_input_degree : PolyCost (fun n => nKG (digit_capacity n) (config n)) 16 := by
  have hk := digitsUpper
  have hn := ringUpper
  have hw := widthUpper
  have hc := columnsUpper
  simp only [nKG,fixLen,Enum.length_prod,Algo.len_fin,Prog.len_trap,Prog.len_Attr,
    Prog.len_Index,show ∀ n,(config n).d = columns n from fun _ => rfl,
    show ∀ n,(config n).L = bpLen from fun _ => rfl]
  exact inputPolynomial hn hw hk hc _ _

/-- Exact rate of the input-length test in the compiled KeyGen. -/
noncomputable def keyGuardClock (n : ℕ) : ℕ :=
  let k := nKG (digit_capacity n) (config n)
  Prog.timeBoundT (Prog.map uL (leP k)) (Prog.inputBound 255 (k+1))

private theorem guardLower (n : ℕ) : n^32 ≤ keyGuardClock n := by
  let k := nKG (digit_capacity n) (config n)
  have hin : n^16 ≤ k := lowerInput n
  have h := guardClock k (Prog.inputBound 255 (k+1))
  rw [show Prog.inputBound (255 : Fin 256) (k+1) 255 = k+1 from Function.update_self ..] at h
  exact (show n^32 ≤ k*k from by simpa only [←pow_two,←pow_mul] using Nat.pow_le_pow_left hin 2).trans
    ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans h)

theorem tight_keyGuardClock : TightCost keyGuardClock (.polynomial 32 (by decide)) := by
  have leBound {f : ℕ → ℕ} (h : PolyCost f 16) :
      PolyCost (fun n => leT (f n) (f n+1)) 32 := by
    unfold leT
    apply PolyCost.weaken
    · poly_cost
    · decide
  have bound := leBound key_input_degree
  have guardBound (k : ℕ) : Prog.timeBoundT (Prog.map uL (leP k))
      (Prog.inputBound 255 (k+1)) ≤ leT k (k+1) := by
    apply (ubp_leP_map uL k (k+1) (Prog.inputBound 255 (k+1)) _).1
    intro i
    simp only [Prog.inputBound, Function.update_apply]
    split_ifs <;> omega
  have ub := bound.mono (f := keyGuardClock) (fun n => guardBound _)
  apply TightCost.of_polynomial _ (ub.costLe (by decide)) 1
  exact Filter.Eventually.of_forall fun n => by
    rw [one_mul]
    convert (show (n : ℝ)^32 ≤ (keyGuardClock n : ℝ) from by exact_mod_cast guardLower n) using 1
    norm_num

private theorem keyClock (n : ℕ) : keyGuardClock n ≤ ((implementation n).machine .keyGen).time := by
  change _ ≤ (keyMachineP _ _ _ _).time
  rw [time_keyMachineP]
  change keyGuardClock n ≤ _ + (keyGuardClock n + _) + _
  omega

private theorem publicKeyTime (I : Impl sig) (p : PE.Params) :
    (I.machine .keyGen).time ≤ ((PublicHeader.impl PUniv params p I).machine .keyGen).time := by
  change _ ≤ ((Prefix.machine _ _ _).andThenLin _).time
  rw [Machine.time_andThenLin]; omega

private theorem algorithm_le_cost (I : Impl sig) (n : ℕ) :
    (I.machine .keyGen).time ≤ PE.cost (familyParams n) I := by
  simp only [PE.cost,familyParams,Nat.one_mul]; omega

theorem keyGuard_le_charged (n : ℕ) :
    keyGuardClock n ≤ PE.cost (familyParams n) (publicImplementation n) :=
  (keyClock n).trans ((publicKeyTime (implementation n) (familyParams n)).trans
    (algorithm_le_cost (publicImplementation n) n))

/-- The unmodified implementation pays at least the square of its input guard length. -/
theorem honest_cost_lower (n : ℕ) : n^32 ≤ PE.cost (familyParams n) (publicImplementation n) :=
  (guardLower n).trans (keyGuard_le_charged n)

end AdvancedEncryption.RingBTVW.Family
