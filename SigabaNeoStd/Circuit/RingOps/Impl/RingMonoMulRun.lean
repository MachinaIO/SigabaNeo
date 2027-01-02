import SigabaNeoStd.Circuit.RingOps.Impl.RingMonoMulProg
import SigabaNeoStd.Machines.ComponentMachine.Words.Counters

/-!
# The run of the `MonoMul` program

The stores of the phases, the run of each phase, and the run of the whole program (`run_prog`):
for `N ≥ 1` it leaves the words `cw K [t = i] [t = i + N]`, `i < N`, `t = m x mod 2N`, on tape
`0` and every other tape blank.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.LogicTM SigabaNeo.ComponentMachines.BranchGate
open SigabaNeo.ComponentMachines.Monomial SigabaNeo.ComponentMachines.Words Cslib Turing

namespace MonoMulTM

/-! ### Stores -/

/-- The parameter words and the input word. -/
structure Bs where
  (a0 a1 a2 a3 a4 : List Bool)

namespace Bs
variable (B : Bs)
abbrev N : ℕ := bitsVal B.a0
abbrev K : ℕ := bitsVal B.a1
abbrev mv : ℕ := bitsVal B.a3
abbrev xv : ℕ := bitsVal B.a4
/-- The width of the residues modulo `2N`. -/
abbrev W : ℕ := B.a0.length + 2
/-- The residue `t = m x mod 2N`. -/
abbrev t : ℕ := B.mv * B.xv % (2 * B.N)
end Bs

abbrev S0 (B : Bs) : Tape.Store 28 := ofList [B.a0, B.a1, B.a2, B.a3, B.a4]

/-- A residue word. -/
abbrev Wd (B : Bs) (v : ℕ) : List Bool := Component.bitsBE B.W v

/-- The output after `j` rounds. -/
def Y (B : Bs) (j : ℕ) : List Bool :=
  (List.range j).flatMap fun i => cw B.K (decide (B.t = i)) (decide (B.t = i + B.N))

/-- The stores of the phases: the round stores `G B j`. -/
def G (B : Bs) (j : ℕ) : Tape.Store 28 :=
  ofList [B.a0, B.a1, B.a2, B.a3, B.a4, [], [], [], [], ones B.K, ones (B.N * B.K),
    Wd B (2 * B.N), Wd B 1, [decide (2 ≤ B.K)], Wd B j, Wd B (j + B.N), [], [], [], [], [], [], [],
    [], [], Y B j, ones B.N, ones B.N]

/-- The store after `units`. -/
def SU (B : Bs) : Tape.Store 28 :=
  ofList [B.a0, B.a1, B.a2, B.a3, B.a4, [], [], [], [], ones B.K, ones (B.N * B.K), [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], ones B.N, ones B.N]

theorem run_units (B : Bs) : run units (S0 B) = SU B := by
  simp only [units, run_seq]
  rw [run_unaryB (src := 0) (rem := 5) (cnt := 6) (dst := 8) (tmp := 7) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ rfl rfl rfl rfl]
  rw [run_unaryB (src := 1) (rem := 5) (cnt := 6) (dst := 9) (tmp := 7) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ rfl rfl rfl rfl]
  simp only [run_prim, Prim.apply]
  rw [RingArithmetic.run_rep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ _ rfl]
  funext t; fin_cases t <;> simp [SU]

/-! ### The registers -/

theorem lt_two_pow_W (B : Bs) : 2 * B.N < 2 ^ (B.a0.length + 1) := by
  have := bitsVal_lt B.a0
  show 2 * bitsVal B.a0 < _
  rw [pow_succ]; omega

theorem lt_two_pow_W' (B : Bs) {v : ℕ} (hv : v ≤ 2 * B.N) : v < 2 ^ B.W := by
  have h1 := bitsVal_lt B.a0
  have h2 : 2 ^ B.W = 4 * 2 ^ B.a0.length := by simp only [Bs.W, pow_add]; ring
  have h3 : B.N = bitsVal B.a0 := rfl
  omega

theorem Q_eq (B : Bs) : false :: (B.a0 ++ [false]) = Wd B (2 * B.N) := by
  refine eq_bitsBE (by simp) ?_
  rw [bitsVal_cons_false, bitsVal_append_one]; simp

theorem one_eq (B : Bs) : List.replicate (B.a0.length + 1) false ++ [true] = Wd B 1 := by
  refine eq_bitsBE (by simp) ?_
  rw [bitsVal_append_one, bitsVal_replicate_false']; simp

theorem zero_eq (B : Bs) (l : List Bool) (hl : l.length = B.W) :
    (carryOp subBit l l).2 = Wd B 0 :=
  eq_bitsBE (by simp [hl]) (by rw [bitsVal_carryOp_sub_of_le rfl le_rfl, Nat.sub_self])

theorem N_eq (B : Bs) : false :: false :: B.a0 = Wd B B.N :=
  eq_bitsBE (by simp) (by simp)

/-- The store after `rQ`. -/
def SQ (B : Bs) : Tape.Store 28 :=
  ofList [B.a0, B.a1, B.a2, B.a3, B.a4, [], [], [], [], ones B.K, ones (B.N * B.K),
    Wd B (2 * B.N), Wd B 1, [], [], [], [], [], [], [], [], [], [], [], [], [], ones B.N, ones B.N]

/-- The store after `rG`. -/
def SG (B : Bs) : Tape.Store 28 :=
  ofList [B.a0, B.a1, B.a2, B.a3, B.a4, [], [], [], [], ones B.K, ones (B.N * B.K),
    Wd B (2 * B.N), Wd B 1, [decide (2 ≤ B.K)], [], [], [], [], [], [], [], [], [], [], [], [],
    ones B.N, ones B.N]

theorem run_rQ (B : Bs) : run rQ (SU B) = SQ B := by
  have h1 : (carryOp oneOp (Wd B (2 * B.N)) (Wd B (2 * B.N))).2 = Wd B 1 := by
    rw [carryOp_oneOp_snd, Component.length_bitsBE]; simpa using one_eq B
  funext t; fin_cases t <;> simp [rQ, seqs, run_seq, run_prim, Prim.apply, SU, SQ, h1, Q_eq]

theorem run_rG (B : Bs) : run rG (SQ B) = SG B := by
  simp only [rG, seqs, run_seq, run_prim, run_ifBlank, Prim.apply]
  have h7 : Function.update (Function.update (SQ B) 7 (SQ B 9)) 7
      (Function.update (SQ B) 7 (SQ B 9) 7).tail 7 = ones (B.K - 1) := by
    simp [SQ, List.tail_replicate]
  rw [h7]
  by_cases hK : 2 ≤ B.K
  · rw [if_neg (by simp; omega)]
    funext t; fin_cases t <;> simp [SQ, SG, hK]
  · rw [if_pos (by simp; omega)]
    funext t; fin_cases t <;> simp [SQ, SG, hK]

theorem run_rC (B : Bs) : run rC (SG B) = G B 0 := by
  have hW : (Wd B 1).length = B.W := Component.length_bitsBE _ _
  funext t; fin_cases t <;> simp [rC, seqs, run_seq, run_prim, Prim.apply, SG, G, Y,
    zero_eq B _ hW, N_eq]

theorem run_regs (B : Bs) : run regs (SU B) = G B 0 := by
  rw [regs, run_seq, run_rQ, run_seq, run_rG, run_rC]

theorem run_setup (B : Bs) : run setup (S0 B) = G B 0 := by
  rw [setup, run_seq, run_units, run_regs]

/-! ### The rounds -/

theorem bitsVal_Wd (B : Bs) {v : ℕ} (hv : v ≤ 2 * B.N) : bitsVal (Wd B v) = v := by
  rw [bitsVal_bitsBE, Nat.mod_eq_of_lt (lt_two_pow_W' B hv)]

theorem Wd_inj (B : Bs) {u v : ℕ} (hu : u < 2 * B.N) (hv : v < 2 * B.N) :
    Wd B u = Wd B v ↔ u = v := by
  constructor
  · intro h; rw [← bitsVal_Wd B hu.le, ← bitsVal_Wd B hv.le, h]
  · rintro rfl; rfl

theorem run_mulP (B : Bs) (hN : 1 ≤ B.N) (s : Tape.Store 28) (h3 : s 3 = B.a3) (h4 : s 4 = B.a4)
    (h11 : s 11 = Wd B (2 * B.N)) (h12 : s 12 = Wd B 1) (h16 : s 16 = []) (h17 : s 17 = [])
    (h18 : s 18 = []) (h19 : s 19 = []) (h20 : s 20 = []) (h21 : s 21 = []) :
    run mulP s = Function.update (Function.update s 16 (Wd B (B.mv % (2 * B.N)))) 17
      (Wd B B.t) := by
  have hQ : bitsVal (Wd B (2 * B.N)) = 2 * B.N := by
    rw [bitsVal_bitsBE, Nat.mod_eq_of_lt]
    have h1 := bitsVal_lt B.a0
    have h2 : 2 ^ B.W = 4 * 2 ^ B.a0.length := by simp only [Bs.W, pow_add]; ring
    have h3 : B.N = bitsVal B.a0 := rfl
    omega
  have h1 : bitsVal (Wd B 1) = 1 := bitsVal_Wd B (by omega)
  have hlt := lt_two_pow_W B
  simp only [mulP, seqs, run_seq, run_prim, Prim.apply]
  rw [run_mulModX_eq (r := 16) (a := 12) (b := 18) (q := 11) (c := 20) (n := 21)
    (m := B.a0.length + 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) _ (by simp [h12]) (by simp [h11]) (by simp [h11, hQ, hlt])
    (by simp [h11, h12, hQ, h1]; omega) (by simp [h20]) (by simp [h21])]
  have hT : B.mv % (2 * B.N) < 2 * B.N := Nat.mod_lt _ (by omega)
  rw [run_mulModX_eq (r := 17) (a := 16) (b := 19) (q := 11) (c := 20) (n := 21)
    (m := B.a0.length + 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) _ (by simp) (by simp [h11]) (by simp [h11, hQ, hlt])
    (by simp [h11, hQ]; rw [h12, h3, h1, one_mul]; exact (bitsVal_Wd B hT.le).trans_lt hT)
    (by simp [h20]) (by simp [h21])]
  have e1 : Component.bitsBE (B.a0.length + 1 + 1) (bitsVal (Wd B 1) * bitsVal B.a3 % bitsVal
      (Wd B (2 * B.N))) = Wd B (B.mv % (2 * B.N)) := by
    rw [h1, hQ, one_mul]
  funext i
  simp only [Function.update_apply]
  fin_cases i <;> simp [h3, h4, h11, h12, h16, h17, h18, h19, h20, h21, hQ, h1, bitsVal_Wd B hT.le,
    Nat.mod_mul_mod, Bs.t]

theorem run_cmpP (B : Bs) (hN : 1 ≤ B.N) (j : ℕ) (hj : j < B.N) (s : Tape.Store 28)
    (h14 : s 14 = Wd B j) (h15 : s 15 = Wd B (j + B.N)) (h17 : s 17 = Wd B B.t) :
    run cmpP s = Function.update (Function.update s 22 [decide (B.t = j)]) 23
      [decide (B.t = j + B.N)] := by
  have ht : B.t < 2 * B.N := Nat.mod_lt _ (by omega)
  have e1 : (Wd B B.t = Wd B j) ↔ B.t = j := Wd_inj B ht (by omega)
  have e2 : (Wd B B.t = Wd B (j + B.N)) ↔ B.t = j + B.N := Wd_inj B ht (by omega)
  simp only [cmpP, run_seq, run_prim, Prim.apply]
  funext i
  simp only [Function.update_apply]
  fin_cases i <;> simp [h14, h15, h17, e1, e2]

theorem run_loop_snocHead (c d f : Fin 28) (hcd : c ≠ d) (hcf : c ≠ f) (hdf : d ≠ f) (b : Bool)
    (s : Tape.Store 28) (hf : s f = [b]) :
    run (.loop c (.prim (.snocHead d f))) s =
      Function.update (Function.update s d (s d ++ List.replicate (s c).length b)) c [] := by
  let G : ℕ → Tape.Store 28 := fun j => Function.update s d (s d ++ List.replicate j b)
  have e : s = Function.update (G 0) c (s c) := by simp [G]
  have h := Sampler.run_stage c (.prim (.snocHead d f)) G (s c) fun j _ w => by
    funext i
    simp only [G, run_prim, Prim.apply, Function.update_apply]
    by_cases hi : i = c
    · subst hi; simp [hcd]
    · by_cases hid : i = d
      · subst hid
        simp [hi, Ne.symm hdf, hf, List.replicate_succ', Ne.symm hcf]
      · simp [hi, hid]
  rw [← e] at h
  rw [h]

theorem run_wr (B : Bs) (s : Tape.Store 28) (p q : Bool) (h22 : s 22 = [p]) (h23 : s 23 = [q])
    (h13 : s 13 = [decide (2 ≤ B.K)]) (h9 : s 9 = ones B.K) (h24 : s 24 = []) :
    run wr s = Function.update (Function.update s 22 [p && decide (2 ≤ B.K)]) 25
      (s 25 ++ cw B.K p q) := by
  simp only [wr, seqs, run_seq, run_prim, Prim.apply]
  rw [run_loop_snocHead 24 25 23 (by decide) (by decide) (by decide) q _ (by simp [h23])]
  simp only [run_ifBlank, run_prim, Prim.apply]
  rcases Nat.eq_zero_or_pos B.K with hK | hK
  · rw [if_pos (by simp [h9, hK])]
    funext i
    simp only [Function.update_apply]
    fin_cases i <;> simp [h9, h13, h22, h23, h24, hK, cw, carryOp_one, Words.andOp]
  · rw [if_neg (by simp [h9]; omega)]
    funext i
    simp only [Function.update_apply]
    fin_cases i <;> simp [h9, h13, h22, h23, h24, cw, carryOp_one, Words.andOp,
      show B.K ≠ 0 by omega, List.tail_replicate]

theorem add_one_Wd (B : Bs) {v : ℕ} (hv : v + 1 ≤ 2 * B.N) :
    (carryOp addBit (Wd B v) (Wd B 1)).2 = Wd B (v + 1) := by
  have h1 : bitsVal (Wd B 1) = 1 := bitsVal_Wd B (by omega)
  have h2 : bitsVal (Wd B v) = v := bitsVal_Wd B (by omega)
  refine eq_bitsBE (by simp) ?_
  rw [bitsVal_carryOp_add (by simp) (by rw [h1, h2, Component.length_bitsBE]; exact lt_two_pow_W' B hv),
    h1, h2]

theorem run_incP (B : Bs) (j : ℕ) (hj : j < B.N) (s : Tape.Store 28) (h12 : s 12 = Wd B 1)
    (h14 : s 14 = Wd B j) (h15 : s 15 = Wd B (j + B.N)) :
    run incP s = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s 14 (Wd B (j + 1))) 15 (Wd B (j + 1 + B.N))) 16 []) 17 [])
      22 []) 23 [] := by
  have a1 := add_one_Wd B (v := j) (by omega)
  have a2 := add_one_Wd B (v := j + B.N) (by omega)
  rw [Nat.add_right_comm j B.N 1] at a2
  simp only [incP, seqs, run_seq, run_prim, Prim.apply]
  funext i
  simp only [Function.update_apply]
  fin_cases i <;> simp [h12, h14, h15, a1, a2]

/-- **One round.** -/
theorem rstep (B : Bs) (hN : 1 ≤ B.N) (j : ℕ) (hj : j < B.N) (w : List Bool) :
    run rbody (Function.update (G B j) 26 w) = Function.update (G B (j + 1)) 26 w := by
  rw [rbody, run_seq, run_mulP B hN _ (by simp [G]) (by simp [G]) (by simp [G]) (by simp [G])
    (by simp [G]) (by simp [G]) (by simp [G]) (by simp [G]) (by simp [G]) (by simp [G]),
    run_seq, run_cmpP B hN j hj _ (by simp [G]) (by simp [G]) (by simp [G]),
    run_seq, run_wr B _ (decide (B.t = j)) (decide (B.t = j + B.N)) (by simp [G]) (by simp [G]) (by simp [G]) (by simp [G]) (by simp [G]),
    run_incP B j hj _ (by simp [G]) (by simp [G]) (by simp [G])]
  funext i
  simp only [Function.update_apply]
  fin_cases i <;> simp [G, Y, List.range_succ, List.flatMap_append]

theorem run_rounds (B : Bs) (hN : 1 ≤ B.N) :
    run rounds (G B 0) = Function.update (G B B.N) 26 [] := by
  have e : G B 0 = Function.update (G B 0) 26 (ones B.N) := by
    funext i; simp only [Function.update_apply]; fin_cases i <;> simp [G]
  rw [e, rounds, Sampler.run_stage 26 rbody (G B) (ones B.N)
    fun j hj w => rstep B hN j (by simpa using hj) w, List.length_replicate]

theorem run_fin (B : Bs) :
    run fin (Function.update (G B B.N) 26 []) = ofList [Y B B.N] := by
  funext t; fin_cases t <;> simp [fin, line, run_seq, run_prim, Prim.apply, G]

/-- **The run of the program.** -/
theorem run_prog (B : Bs) (hN : 1 ≤ B.N) : run prog (S0 B) = ofList [Y B B.N] := by
  rw [prog, run_seq, pAB, run_seq, run_setup, run_rounds B hN, run_fin]

end MonoMulTM

end SigabaNeo.Circuit.RingOps
