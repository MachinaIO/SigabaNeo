import PE.ExpLUT.Impl.RedShapes
import PE.ExpLUT.Impl.RedParseInstSpec
import PE.ExpLUT.Impl.RedParseInstDims
import SigabaNeoStd.Circuit.Ops.Basic
import PE.ExpLUT.Impl.Parse.TopTime
import PE.ExpLUT.Impl.Red.Basic

/-!
# `ParseInst` on a Turing machine

The machine `ParseTM.prog` (`PE/ExpLUT/Impl/Parse/Top.lean`) computes from
the binary parameters the dimensions `dims S k` in unary, builds the cell word of the instance
word, reads the row-0 coefficients and the values of every ring element (read pass), re-emits the
encoding `encodeRing` of what it read and compares it with the input (check pass), and writes the
coefficients of the six ports, all zero unless the check succeeded. So it recognizes exactly the
words `encodeRing v` (`checkOk_p1_iff`), and on them outputs the coefficients of `Bridge.decode`
(`ParseInstTM.instCoefs_decode`).

Running time: `Θ(Lc · Bc)` with
`Lc = Nx + 1 + R N² K + R N (K + Kp) + K (2b)² N (Kp + 1)` (the primitives) and
`Bc = Nx + W + R N (K + Kp) + Σ_p size p + 1` (the longest word), where `N, K, b, R` are the
dimensions of `dims S k` (`R` rows) and `Kp` the parameter `K`.
-/

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTParse SigabaNeo.ComponentMachines.ExpLUTRed
open AdvancedCryptography.ExpLUT.Arch

namespace ParseInstTM

/-! ### Correctness -/

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : ParseInst.Admissible ps xs) :
    ∃ S k Nx W nb nh Np Kp x l, ps = [S, k, Nx, W, nb, nh, Np, Kp] ∧ xs = [x, [l]] ∧
      x.length = Nx ∧ (∀ y ∈ x, y < 2) ∧ l < 2 ^ W := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [S, k, Nx, W, nb, nh, Np, Kp], [x, l], _, _ =>
    simp [ParseInst, pt, Component.env, Size.eval, List.lookup] at hsh
    obtain ⟨⟨hx, hxb⟩, ⟨hl1, hlb⟩⟩ := hsh
    match l, hl1 with
    | [l], _ =>
      exact ⟨S, k, Nx, W, nb, nh, Np, Kp, x, l, rfl, rfl, hx,
        fun y hy => Nat.lt_succ_of_le (hxb y hy), by simpa using hlb⟩

theorem inputStore_eq (S k Nx W nb nh Np Kp l : ℕ) (x : List ℕ) :
    ParseInst.inputStore 56 [S, k, Nx, W, nb, nh, Np, Kp] [x, [l]] =
      ofList [Component.bitsBE (Nat.size S) S, Component.bitsBE (Nat.size k) k,
        Component.bitsBE (Nat.size Nx) Nx, Component.bitsBE (Nat.size W) W, Component.bitsBE (Nat.size nb) nb,
        Component.bitsBE (Nat.size nh) nh, Component.bitsBE (Nat.size Np) Np, Component.bitsBE (Nat.size Kp) Kp,
        x.flatMap (Component.bitsBE 1), Component.bitsBE W l] := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, ParseInst, pt, Component.env, Size.eval, List.lookup,
    ofList]

theorem words_outputs (S k Nx W nb nh Np Kp : ℕ) (ys : List (List ℕ)) (hys : ys.length = 6) :
    ParseInst.words [S, k, Nx, W, nb, nh, Np, Kp] ParseInst.outputs ys =
      ys.map fun y => y.flatMap (Component.bitsBE Kp) := by
  match ys, hys with
  | [y0, y1, y2, y3, y4, y5], _ =>
    simp [Component.words, ParseInst, pt, Component.env, Size.eval, List.lookup]

/-- **Correctness**: the program writes the outputs of `ParseInst` on the first tapes. -/
theorem run_prog_eq {ps : List ℕ} {xs : List (List ℕ)} (hx : ParseInst.Admissible ps xs) :
    run ParseTM.prog (ParseInst.inputStore 56 ps xs) =
      ParseInst.outputStore0 56 ps (ParseInst.meaning ps xs []) := by
  obtain ⟨S, k, Nx, W, nb, nh, Np, Kp, x, l, rfl, rfl, hxl, hxb, hl⟩ := admissible hx
  rw [inputStore_eq, Ops.flatMap_bitsBE_one hxb, ParseTM.run_prog]
  have hL : bitsVal (Component.bitsBE W l) = l := by rw [bitsVal_bitsBE, Nat.mod_eq_of_lt hl]
  rw [hL]
  have hw : qword Nx x l = (natsToBits x).take l := by simp [qword, Ops.fit_of_length hxl]
  have hm : ParseInst.meaning [S, k, Nx, W, nb, nh, Np, Kp] [x, [l]] [] =
      instCoefs (Dim.dims S k) (Bridge.decode (Dim.dims S k) ((natsToBits x).take l)) := by
    rw [← hw]
    have e0 : par [S, k, Nx, W, nb, nh, Np, Kp] 0 = S := rfl
    have e1 : par [S, k, Nx, W, nb, nh, Np, Kp] 1 = k := rfl
    have e2 : par [S, k, Nx, W, nb, nh, Np, Kp] 2 = Nx := rfl
    have e3 : port [x, [l]] 0 = x := rfl
    have e4 : elem [x, [l]] 1 = l := rfl
    show instCoefs (Dim.dims (par [S, k, Nx, W, nb, nh, Np, Kp] 0)
        (par [S, k, Nx, W, nb, nh, Np, Kp] 1))
      (Bridge.decode (Dim.dims (par [S, k, Nx, W, nb, nh, Np, Kp] 0)
        (par [S, k, Nx, W, nb, nh, Np, Kp] 1))
        (qword (par [S, k, Nx, W, nb, nh, Np, Kp] 2) (port [x, [l]] 0) (elem [x, [l]] 1))) = _
    rw [e0, e1, e2, e3, e4]
  rw [hm, instCoefs_decode (Dim.dims S k) ((natsToBits x).take l) ((natsToBits x).drop l)]
  rw [← RF_eq, dims_N, dims_K, dims_mb, dims_b]
  show ofList _ = fun i => (ParseInst.words _ _ _).getD i.val []
  rw [words_outputs _ _ _ _ _ _ _ _ _ (by simp [portRegs])]
  refine congrArg (fun (l : List (List Bool)) (i : Fin 56) => l.getD i.val []) ?_
  show List.map _ [0, 1, 2, 3, 4, 5] = _
  simp only [portRegs, List.map_cons, List.map_nil, OutTM.outW, OutTM.maskW, List.flatMap_map,
    List.getD_cons_succ, List.getD_cons_zero]

/-! ### Time independent of the data -/

theorem implements :
    (toComponent (progM (relay ParseInst ParseTM.prog))).Implements ParseInst
      fun ps => exactTime (relay ParseInst ParseTM.prog) (canon ParseInst 56 ps) :=
  implements_progT ParseInst ParseTM.prog ParseTM.wf ParseTM.coinFree (fun _ => rfl)
    (by simp [ParseInst])
    (fun _ _ hx => obP_seq_obl ParseTM.obp_dimsPh ParseTM.obl_rest
      (agree_canon ParseInst (P := ParseTM.PP) (fun i hi => by
        rcases i with ⟨i, hi56⟩
        simp only [ParseTM.PP, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
          Fin.ext_iff] at hi
        simp only [ParamOrBlank, ParseInst, List.length_cons, List.length_nil]
        omega) hx))
    fun _ _ hx => run_prog_eq hx

/-! ### Running time -/

/-- The primitive count of the transpose in the output phase is at least `K (2b)² N (Kp + 1)`. -/
theorem oe₁_ge_trans (mb K b N Kp : ℕ) :
    K * (2 * b) * (2 * b) * N * (Kp + 1) ≤ OutTM.oe₁ mb K b N Kp := by
  unfold OutTM.oe₁ OutTM.pe₁ OutTM.te₁ OutTM.ce₁ OutTM.re₁
  have hbe : N * (Kp + 1) ≤ OutTM.be₁ N Kp := by unfold OutTM.be₁; nlinarith
  have hre : (2 * b) * OutTM.be₁ N Kp ≤
      OutTM.be₁ N Kp + (2 + (2 * b - 1) * (1 + OutTM.be₁ N Kp)) := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; simp
    · obtain ⟨c, hc⟩ : ∃ c, 2 * b = c + 1 := ⟨2 * b - 1, by omega⟩
      rw [hc, Nat.add_sub_cancel]; nlinarith
  generalize OutTM.be₁ N Kp = B at hbe hre ⊢
  generalize B + (2 + (2 * b - 1) * (1 + B)) = Rr at hre ⊢
  generalize 2 * b = c at hre ⊢
  have h1 : K * c * c * N * (Kp + 1) ≤ c * (K * Rr) := by
    calc K * c * c * N * (Kp + 1) = c * (K * (c * (N * (Kp + 1)))) := by ring
      _ ≤ c * (K * (c * B)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ hbe))
      _ ≤ c * (K * Rr) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by linarith))
  have h2 : c * (K * Rr) ≤ c * (1 + (1 + K * (1 + Rr) + (1 + K * (1 + Rr) + B))) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  omega

section Cost

open Size

/-- `b = ⌈log₂ (256 S)⌉`. -/
def bS : Size := .clog2 (.mul "S" 256)
/-- `N = 2^(b + 1 + 2 ⌈log₂ (k + 1)⌉ + ⌈log₂ (⌈log₂ (k + 1)⌉ + 1)⌉)`. -/
def NS : Size :=
  let l := Size.clog2 (.add "k" 1)
  .pow2 (.add (.add (.add bS 1) (.mul 2 l)) (.clog2 (.add l 1)))
/-- `unit = (b + 16) (k + 1)`. -/
def unitS : Size := .mul (.add bS 16) (.add "k" 1)
/-- `K = 8 unit (b + 16 + 4 ⌈log₂ (k + 1)⌉)`. -/
def KS : Size :=
  .mul 8 (.mul unitS (.add (.add bS 16) (.mul 4 (.clog2 (.add "k" 1)))))
/-- `m̄ = 3 N K + 408 unit`. -/
def mbS : Size := .add (.mul 3 (.mul NS KS)) (.mul 408 unitS)
/-- The rows `R = m̄ + K + 1 + 2 · K (2b)`. -/
def RS : Size := .add (.add (.add (.add mbS KS) 1) (.mul KS (.mul bS 2))) (.mul KS (.mul bS 2))
/-- `⌈log₂ (x + 1)⌉`, the length of the binary word of `x`. -/
def szS (x : String) : Size := .clog2 (.add x 1)

/-- The primitive count `Nx + 1 + R N² K + R N (K + Kp) + K (2b)² N (Kp + 1)`. -/
def Lc : Size :=
  .add (.add (.add (.add "Nx" 1) (.mul (.mul (.mul RS NS) NS) KS)) (.mul (.mul RS NS) (.add KS "K")))
    (.mul (.mul (.mul (.mul KS (.mul 2 bS)) (.mul 2 bS)) NS) (.add "K" 1))

/-- The longest word `Nx + W + R N (K + Kp) + Σ size p + 1`. -/
def Bc : Size :=
  .add (.add (.add (.add "Nx" "W") (.mul (.mul RS NS) (.add KS "K")))
    (.add (.add (.add (.add (.add (.add (.add (szS "S") (szS "k")) (szS "Nx")) (szS "W"))
      (szS "nb")) (szS "nh")) (szS "N")) (szS "K"))) 1

/-- **The cost of `ParseInst`**: `Lc · Bc`. -/
def cost : Size := .mul Lc Bc

end Cost

theorem cost_eval (S k Nx W nb nh Np Kp : ℕ) :
    cost.eval 0 (ParseInst.env [S, k, Nx, W, nb, nh, Np, Kp]) =
      (Nx + 1 + RF S k * NF S k * NF S k * KF S k + RF S k * NF S k * (KF S k + Kp) +
        KF S k * (2 * addrF S) * (2 * addrF S) * NF S k * (Kp + 1)) *
      (Nx + W + RF S k * NF S k * (KF S k + Kp) + Nat.size S + Nat.size k + Nat.size Nx +
        Nat.size W + Nat.size nb + Nat.size nh + Nat.size Np + Nat.size Kp + 1) := by
  have eS : ParseInst.env [S, k, Nx, W, nb, nh, Np, Kp] "S" = S := rfl
  have ek : ParseInst.env [S, k, Nx, W, nb, nh, Np, Kp] "k" = k := rfl
  have eNx : ParseInst.env [S, k, Nx, W, nb, nh, Np, Kp] "Nx" = Nx := rfl
  have eW : ParseInst.env [S, k, Nx, W, nb, nh, Np, Kp] "W" = W := rfl
  have enb : ParseInst.env [S, k, Nx, W, nb, nh, Np, Kp] "nb" = nb := rfl
  have enh : ParseInst.env [S, k, Nx, W, nb, nh, Np, Kp] "nh" = nh := rfl
  have eN : ParseInst.env [S, k, Nx, W, nb, nh, Np, Kp] "N" = Np := rfl
  have eK : ParseInst.env [S, k, Nx, W, nb, nh, Np, Kp] "K" = Kp := rfl
  simp only [cost, Lc, Bc, RS, mbS, KS, NS, unitS, bS, szS, Size.eval]
  rw [eS, ek, eNx, eW, enb, enh, eN, eK]
  simp only [clog_succ_eq_size, RF, mbF, KF, logUnitF, NF, eF, unitF, addrF]
  ring

theorem canon_eq (S k Nx W nb nh Np Kp : ℕ) :
    canon ParseInst 56 [S, k, Nx, W, nb, nh, Np, Kp] =
      ofList [Component.bitsBE (Nat.size S) S, Component.bitsBE (Nat.size k) k,
        Component.bitsBE (Nat.size Nx) Nx, Component.bitsBE (Nat.size W) W, Component.bitsBE (Nat.size nb) nb,
        Component.bitsBE (Nat.size nh) nh, Component.bitsBE (Nat.size Np) Np, Component.bitsBE (Nat.size Kp) Kp,
        (List.replicate Nx 0).flatMap (Component.bitsBE 1), Component.bitsBE W 0] := by
  rw [canon, show ParseInst.zeroInputs [S, k, Nx, W, nb, nh, Np, Kp] = [List.replicate Nx 0, [0]] by
    simp [Component.zeroInputs, ParseInst, pt, Component.env, Size.eval, List.lookup], inputStore_eq]

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = ParseInst.params.length →
    exactTime ParseTM.prog (canon ParseInst 56 ps) ≤ C * (cost.eval 0 (ParseInst.env ps) + 1) ∧
      cost.eval 0 (ParseInst.env ps) ≤ C * exactTime ParseTM.prog (canon ParseInst 56 ps) := by
  refine ⟨300000000, by norm_num, fun ps hps => ?_⟩
  match ps, hps with
  | [S, k, Nx, W, nb, nh, Np, Kp], _ =>
    rw [cost_eval, canon_eq]
    obtain ⟨h1, h2⟩ := ParseTM.time_bounds S k Nx W nb nh Np Kp
      ((List.replicate Nx 0).flatMap (Component.bitsBE 1)) (Component.bitsBE W 0)
    have hX : ((List.replicate Nx 0).flatMap (Component.bitsBE 1)).length = Nx := by
      rw [Ops.flatMap_bitsBE_one (by simp)]; simp [natsToBits]
    have hL : (Component.bitsBE W 0).length = W := Component.length_bitsBE _ _
    rw [hX, hL] at h1 h2
    generalize exactTime ParseTM.prog _ = T at h1 h2 ⊢
    obtain ⟨hN1, -, -, -, -, -, -, -, hK1, -, -, hR, -⟩ := dim_bounds S k
    have g1 := OutTM.oe₁_ge (mbF S k) (KF S k) (addrF S) (NF S k) Kp
    have g2 := oe₁_ge_trans (mbF S k) (KF S k) (addrF S) (NF S k) Kp
    have g3 := OutTM.oe₁_le (mbF S k) (KF S k) (addrF S) (NF S k) Kp hK1 hN1
    have eR : mbF S k + KF S k + 1 + KF S k * (2 * addrF S) + KF S k * (2 * addrF S) = RF S k := by
      rw [← hR]; ring
    rw [eR] at g1 g3
    generalize OutTM.oe₁ (mbF S k) (KF S k) (addrF S) (NF S k) Kp = O at g1 g2 g3 h1 h2
    generalize Nx + W + RF S k * NF S k * (KF S k + Kp) + Nat.size S + Nat.size k + Nat.size Nx +
      Nat.size W + Nat.size nb + Nat.size nh + Nat.size Np + Nat.size Kp + 1 = B at h1 h2 ⊢
    generalize RF S k * NF S k * (KF S k + Kp) = P at g1 g3 ⊢
    generalize KF S k * (2 * addrF S) * (2 * addrF S) * NF S k * (Kp + 1) = Q at g2 g3 ⊢
    generalize Nx + 1 + RF S k * NF S k * NF S k * KF S k = A at h1 h2 ⊢
    have u1 : (A + O) * B ≤ 100 * ((A + P + Q) * B) := by
      have := Nat.mul_le_mul_right B (show A + O ≤ 100 * (A + P + Q) by omega)
      rwa [Nat.mul_assoc] at this
    have u2 : (A + P + Q) * B ≤ 3 * ((A + O) * B) := by
      have := Nat.mul_le_mul_right B (show A + P + Q ≤ 3 * (A + O) by omega)
      rwa [Nat.mul_assoc] at this
    constructor <;> nlinarith

end ParseInstTM

/-- **`ParseInst` on a Turing machine**: the dimensions in unary, the cell word, a read pass and a
check pass over the instance word, and the six ports, masked by the verdict;
`Θ(Lc · Bc)` steps (`ParseInstTM.cost`). -/
noncomputable def ParseInst.tm : Impl ParseInst :=
  progImpl ParseInst ParseInst.shaped ParseTM.prog ParseInstTM.cost ParseInstTM.implements ParseTM.charges
    ParseInstTM.tight

end AdvancedCryptography.ExpLUT.Red
