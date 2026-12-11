import SigabaNeoStd.Foundations.Cipher
import SigabaNeoStd.Machines.Prog.FramedKit
import CslibFrontier.Probability.PMF.Bind

/-!
# The one-time pad as an explicit implementation of `ShannonCipher` and `Cipher`

Boneh–Shoup (v0.6), Example 2.1 (p. 6): the one-time pad over `L`-bit messages,
`K = M = C = {0,1}^L`, `E(k, m) = k ⊕ m`, `D(k, c) = k ⊕ c`. It is perfectly secure
(Theorem 2.2, p. 9) and therefore semantically secure with advantage `0` (Example 2.9, p. 17).
This file gives the
implementation, as explicit machines with an explicit cost, the facts about the machines the
proofs need, and the two theorems `OTP.shannonCipher_spec` and `OTP.cipher_spec`.

**Proofs.** `OTP.correct_perfectlySecure_of_xor`: any implementation whose `E` and `D` are the
point masses at `k ⊕ m` and `k ⊕ c` on `L`-bit words is correct and perfectly secure (for a
uniform key, `k ⊕ m` is uniform for every message, cslib's `BitString.uniformList_map_of_bijective`).
The machines of the pad are such an implementation (`enc_eq`, `dec_eq`), with cost exactly `N λ L`
(`cost_impl`); semantic security follows from perfect security
(`Cipher.semanticallySecure_of_perfectlySecure`).

**Parameters.** `params λ L = {secBits := λ, keyLen := L, msgLens := {L}}`.

**Machines.** `E` and `D` are the same deterministic machine `otpMachine λ L`: the framed tape
program `xorProg` on 5 tapes, compiled with `FramedKit.machineC` and the closed-form clock
`clock (inLen λ L)`. On an input `encodeTuple [pw, a, b]` it

1. consumes the frame of `pw` (onto tape `1`, then clears it), of `a` (onto tape `1`) and of `b`
   (onto tape `2`) with the library's frame reader `unfrP`;
2. XORs tape `2` into tape `1` with one `carry` primitive (`xorWord a b`: bit `i` is
   `a_i ⊕ b_i`, a missing bit of `b` reading `0`);
3. frames tape `1` with `frP`, so that it holds `encodeTuple [xorWord a b]`.

`otpMachine_run`: on every such input with `|a|, |b| ≤ L`, its output is the point mass at
`encodeTuple [xorWord a b]`. `enc_eq`, `dec_eq`: the algorithm laws `Cipher.enc` and `Cipher.dec`
of the implementation are point masses at `xorWord k m`, `xorWord k c`.

**Registry.** No assumption is needed: the submissions have no premises, and are given for every
registry `R` (`emptyRegistry` is the registry without assumptions).

**Cost.** With `n = inLen λ L = 4λ + 16L + 13` (the length of `encodeTuple [pw, k, m]` for
`|k| = |m| = L`): each machine has the clock `clock n = 1956 n² + 710 n + 80` and the description
length `descLenOTP = 6 · (S + 4) · 3^5 · entryBits 5 (S + 4) 0 = 80117100` with `S = xorProg.size = 1566`
(each frame reader is a loop, whose compiled control costs states). The cost of
`Cipher.cost` counts both machines: `N λ L = 2 · (1956 n² + 710 n + 80 + 80117100)`, which is
exactly the cost of the implementation (`cost_impl`). The quadratic term comes from the frame
reader `unfrP`, whose every round sweeps the tapes, and from the crude uniform length bounds
(`FramedKit.XUBP`); a single-pass reader would make it linear.
-/

namespace SigabaNeo.Foundations

/-- The registry without assumptions. -/
def emptyRegistry : Registry := Registry.of (Name := Empty) Empty.elim

namespace OTP

open SigabaNeo.Tape Cslib Turing

/-! ### Bitwise XOR of words -/

/-- The digit operation of XOR: the output digit `x ⊕ y`, the carry passed along unchanged. -/
def xorOp : DigitOp := fun x y c => (xor x y, c)

/-- `xorWord a b`: the word of `|a|` bits whose bit `i` is `a_i ⊕ b_i` (a missing bit of `b`
reading `false`), computed by one `carry` primitive. -/
def xorWord (a b : List Bool) : List Bool := (carryOp xorOp a b).2

@[simp] theorem xorWord_nil (b : List Bool) : xorWord [] b = [] := rfl

@[simp] theorem xorWord_cons (x : Bool) (xs b : List Bool) :
    xorWord (x :: xs) b = xor x (b.headD false) :: xorWord xs b.tail := rfl

@[simp] theorem length_xorWord (a b : List Bool) : (xorWord a b).length = a.length :=
  length_carryOp xorOp a b

/-- XORing the same word twice cancels it. -/
theorem xorWord_xorWord_right (a b : List Bool) : xorWord (xorWord a b) b = a := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- XOR of words of the same length is commutative. -/
theorem xorWord_comm (a b : List Bool) (h : a.length = b.length) : xorWord a b = xorWord b a := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih => cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [xorWord_cons, List.headD_cons, List.tail_cons, Bool.xor_comm x y]
      rw [ih ys (by simpa using h)]

/-- **Correctness of the pad**: `k ⊕ (k ⊕ m) = m` for words of the same length. -/
theorem xorWord_cancel (k m : List Bool) (h : k.length = m.length) :
    xorWord k (xorWord k m) = m := by
  rw [xorWord_comm k m h, xorWord_comm k (xorWord m k) (by simp [h]), xorWord_xorWord_right]

/-- `· ⊕ m` is a bijection of words (an involution). -/
theorem xorWord_right_bijective (m : List Bool) : Function.Bijective (fun k => xorWord k m) :=
  Function.Involutive.bijective fun k => xorWord_xorWord_right k m

/-! ### The tape program -/

/-- Tapes `0` (source), `1` (destination), `3` (counter), `4` (flag) of the frame reader. -/
def eK : Fin 4 ↪ Fin 5 := ⟨![0, 1, 3, 4], by decide⟩

/-- Tapes `0` (source), `2` (destination), `3` (counter), `4` (flag) of the frame reader. -/
def eM : Fin 4 ↪ Fin 5 := ⟨![0, 2, 3, 4], by decide⟩

/-- Tapes `1` (word), `3` (counter), `4` (scratch) of the framer. -/
def eF : Fin 3 ↪ Fin 5 := ⟨![1, 3, 4], by decide⟩

/-- **The program of `E` and `D`**: on `encodeTuple [pw, a, b]` (tape `0`), read `pw` and drop
it, read `a` onto tape `1` and `b` onto tape `2`, XOR tape `2` into tape `1`, frame tape `1`. -/
def xorProg : XProg 5 :=
  .seq (.frame eK (.prog Prog.unfrP)) <|
  .seq (.prog (.prim (.clear 1))) <|
  .seq (.frame eK (.prog Prog.unfrP)) <|
  .seq (.frame eM (.prog Prog.unfrP)) <|
  .seq (.prog (.prim (.carry xorOp 1 2))) <|
  .frame eF (.prog Prog.frP)

theorem xorProg_coinFree : xorProg.CoinFree := rfl

theorem xorProg_wf : xorProg.WF := by
  refine ⟨Prog.wf_unfrP, trivial, Prog.wf_unfrP, Prog.wf_unfrP, trivial, Prog.wf_frP⟩

/-- The run of `xorProg` on `encodeTuple [pw, a, b]`: tape `1` holds `encodeTuple [xorWord a b]`. -/
theorem xorProg_run (pw a b : List Bool) :
    Prog.run (XProg.flat xorProg) (inputStore 0 (encodeTuple [pw, a, b])) 1 =
      encodeTuple [xorWord a b] := by
  have hK : Function.Injective (eK : Fin 4 → Fin 5) := eK.injective
  have hM : Function.Injective (eM : Fin 4 → Fin 5) := eM.injective
  have hF : Function.Injective (eF : Fin 3 → Fin 5) := eF.injective
  have eK0 : eK 0 = 0 := rfl
  have eK1 : eK 1 = 1 := rfl
  have eK2 : eK 2 = 3 := rfl
  have eK3 : eK 3 = 4 := rfl
  have eM0 : eM 0 = 0 := rfl
  have eM1 : eM 1 = 2 := rfl
  have eM2 : eM 2 = 3 := rfl
  have eM3 : eM 3 = 4 := rfl
  have eF0 : eF 0 = 1 := rfl
  have eF1 : eF 1 = 3 := rfl
  have eF2 : eF 2 = 4 := rfl
  simp only [xorProg, XProg.flat, Prog.run_seq]
  -- read `pw`
  set s0 := inputStore (0 : Fin 5) (encodeTuple [pw, a, b]) with hs0
  have r1 := FramedKit.run_map_unfrP hK s0 pw (encodeTuple [a, b])
    (by rw [eK0, hs0, inputStore]; simp [Prog.encodeTuple_cons])
    (by rw [eK3, hs0, inputStore]; simp)
  rw [r1, eK0, eK1, eK2]
  -- clear tape 1
  rw [Prog.run_prim (.clear 1)]
  set s1 := Prim.apply (.clear 1) (Function.update (Function.update (Function.update s0 0
    (encodeTuple [a, b])) 1 (s0 1 ++ pw)) 3 []) with hs1
  -- read `a`
  have r2 := FramedKit.run_map_unfrP hK s1 a (encodeTuple [b])
    (by rw [eK0, hs1]; simp [Prim.apply, Prog.encodeTuple_cons])
    (by rw [eK3, hs1, hs0, inputStore]; simp [Prim.apply])
  rw [r2, eK0, eK1, eK2]
  set s2 := Function.update (Function.update (Function.update s1 0 (encodeTuple [b])) 1
    (s1 1 ++ a)) 3 [] with hs2
  -- read `b`
  have r3 := FramedKit.run_map_unfrP hM s2 b []
    (by rw [eM0, hs2]; simp [Prog.encodeTuple_single])
    (by rw [eM3, hs2, hs1, hs0, inputStore]; simp [Prim.apply])
  rw [r3, eM0, eM1, eM2]
  set s3 := Function.update (Function.update (Function.update s2 0 []) 2 (s2 2 ++ b)) 3 []
    with hs3
  -- XOR and frame
  rw [Prog.run_prim (.carry xorOp 1 2)]
  have r4 := FramedKit.run_map_frP hF (Prim.apply (.carry xorOp 1 2) s3)
    (by rw [eF2, hs3, hs2, hs1, hs0, inputStore]; simp [Prim.apply])
  rw [r4, eF0, eF1]
  simp [hs3, hs2, hs1, hs0, inputStore, Prim.apply, xorWord,
    Prog.encodeTuple_single]

/-! ### Sizes and the clock -/

/-- The length of the input `encodeTuple [pw, k, m]` of `E` and `D` for `|k| = |m| = L`. -/
def inLen (secBits L : ℕ) : ℕ := 4 * secBits + 16 * L + 13

/-- The clock of the machine on inputs at most `n` long. -/
def clock (n : ℕ) : ℕ := 1956 * n ^ 2 + 710 * n + 80

theorem xorProg_xubp (n : ℕ) :
    FramedKit.XUBP xorProg n
      (Prog.unfrT n + (2 * (2 * n + 1) + 3) + (Prog.unfrT (2 * n) +
        (Prog.unfrT (2 * (2 * n)) + ((2 * (2 * (2 * (2 * n)) + 1) + 3) +
          Prog.frT (2 * (2 * (2 * n))))))) (3 * (2 * (2 * (2 * n))) + 1) := by
  have h1 := FramedKit.xubp_frame eK (FramedKit.xubp_prog (Prog.ubp_unfrP n)) (by omega)
  have h2 := FramedKit.xubp_prog (k := 5) (Prog.ubp_prim0 (.clear 1) rfl (2 * n))
  have h3 := FramedKit.xubp_frame eK (FramedKit.xubp_prog (Prog.ubp_unfrP (2 * n))) (by omega)
  have h4 := FramedKit.xubp_frame eM (FramedKit.xubp_prog (Prog.ubp_unfrP (2 * (2 * n)))) (by omega)
  have h5 := FramedKit.xubp_prog (k := 5) (Prog.ubp_prim0 (.carry xorOp 1 2) rfl (2 * (2 * (2 * n))))
  have h6 := FramedKit.xubp_frame eF (FramedKit.xubp_prog (Prog.ubp_frP (2 * (2 * (2 * n))))) (by omega)
  have h := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))
  refine h.mono (le_of_eq ?_) le_rfl
  omega

theorem totalTime_le_clock (n : ℕ) : XProg.totalTimeT xorProg 0 1 n ≤ clock n := by
  refine (FramedKit.totalTimeT_le (xorProg_xubp n) 0 1).trans (le_of_eq ?_)
  simp only [Prog.unfrT, Prog.frT, clock]
  ring

/-! ### The machine and the implementation -/

/-- The machine of `E` and `D`: `xorProg` with the clock `clock (inLen λ L)`, input on tape `0`,
output on tape `1`. -/
noncomputable def otpMachine (secBits L : ℕ) : Machine :=
  FramedKit.machineC xorProg 0 1 (clock (inLen secBits L))

/-- **The output of the machine** on `encodeTuple [pw, a, b]`, if the input is at most
`inLen λ L` long: the point mass at `encodeTuple [xorWord a b]`. -/
theorem otpMachine_run (secBits L : ℕ) (pw a b : List Bool)
    (hx : (encodeTuple [pw, a, b]).length ≤ inLen secBits L) :
    (otpMachine secBits L).run (encodeTuple [pw, a, b]) = PMF.pure (encodeTuple [xorWord a b]) := by
  rw [otpMachine, FramedKit.run_machineC xorProg xorProg_wf 0 1 (totalTime_le_clock _) _ hx,
    FramedKit.law_eq_run_flat_of_coinFree xorProg xorProg_coinFree, PMF.pure_map, xorProg_run]

theorem otpMachine_deterministic (secBits L : ℕ) : (otpMachine secBits L).Deterministic :=
  FramedKit.deterministic_machineC xorProg xorProg_coinFree 0 1 _

/-- The parameters of the one-time pad over `L`-bit messages at `λ` bits. -/
def params (secBits L : ℕ) : Cipher.Params :=
  { secBits := secBits, keyLen := L, msgLens := {L} }

/-- The implementation of either cipher primitive: every algorithm is `otpMachine λ L`. -/
noncomputable def impl {Alg : Type} (sig : Alg → AlgSig) (secBits L : ℕ) : Impl sig where
  machine _ := otpMachine secBits L
  deterministic _ _ := otpMachine_deterministic secBits L

/-- The description length of the machine. -/
def descLenOTP : ℕ := 6 * (xorProg.size + 4) * 3 ^ 5 * 3 ^ 0 * Machine.entryBits 5 (xorProg.size + 4) 0

/-- **The explicit cost bound**: `2 · (clock (4λ + 16L + 13) + descLenOTP)`. -/
def N (secBits L : ℕ) : ℕ := 2 * (clock (inLen secBits L) + descLenOTP)

/-- The one-time pad as a Shannon cipher: no premises, cost at most `N λ L`. -/
noncomputable def shannonSubmission (R : Registry) (secBits L : ℕ) :
    Submission (ShannonCipher (fun _ => params secBits L)) R where
  impl _ := impl ShannonCipher.sig secBits L
  deps _ := []
  N := ⊥

/-- The one-time pad as a semantically secure cipher: no premises, cost at most `N λ L`. -/
noncomputable def cipherSubmission (R : Registry) (secBits L : ℕ) :
    Submission (Cipher (fun _ => params secBits L)) R where
  impl _ := impl Cipher.sig secBits L
  deps _ := []
  N := ⊥

/-! ### The algorithm laws -/

theorem length_paramsWord (secBits L : ℕ) :
    (Cipher.paramsWord (params secBits L)).length = 2 * secBits + 6 * L + 5 := by
  simp [Cipher.paramsWord, params, encFinset, unary, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  ring

theorem length_input (secBits L : ℕ) (a b : List Bool) :
    (encodeTuple [Cipher.paramsWord (params secBits L), a, b]).length =
      4 * secBits + 12 * L + 13 + 2 * a.length + 2 * b.length := by
  simp only [Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.length_append, Prog.length_frame,
    length_paramsWord, List.length_nil]
  ring

/-- **The output of every algorithm** on two words of at most `L` bits: the one word `a ⊕ b`. -/
theorem run_impl {Alg : Type} {sig : Alg → AlgSig} (hsig : ∀ a, (sig a).outputs.length = 1)
    (secBits L : ℕ) (alg : Alg) (a b : List Bool) (ha : a.length ≤ L) (hb : b.length ≤ L) :
    (impl sig secBits L).run alg (Cipher.paramsWord (params secBits L)) [a, b] =
      PMF.pure [xorWord a b] := by
  have hx : (encodeTuple [Cipher.paramsWord (params secBits L), a, b]).length ≤
      inLen secBits L := by
    rw [length_input, inLen]; omega
  simp only [Impl.run, impl, otpMachine_run secBits L _ a b hx, PMF.pure_map, hsig]
  rw [show (1 : ℕ) = [xorWord a b].length from rfl, decodeTuple_encodeTuple]

/-- The machine's clock plus its description length. -/
theorem otpMachine_cost (secBits L : ℕ) :
    (otpMachine secBits L).time + (otpMachine secBits L).descLen =
      clock (inLen secBits L) + descLenOTP := by
  rw [← Machine.cost, otpMachine, FramedKit.cost_machineC]
  rfl

set_option maxRecDepth 20000 in
theorem xorProg_size : xorProg.size = 1566 := by
  simp [xorProg, XProg.size, Prog.size, Prog.unfrP, Prog.unfrBody, Prog.frP, Prim.pad]

theorem size_1570 : Nat.size 1570 = 11 := by
  apply le_antisymm
  · rw [Nat.size_le]; norm_num
  · exact Nat.succ_le_of_lt (Nat.lt_size.mpr (by norm_num))

theorem descLenOTP_eq : descLenOTP = 80117100 := by
  unfold descLenOTP
  rw [xorProg_size, show (1566 + 4 : ℕ) = 1570 from rfl, Machine.entryBits, size_1570,
    Nat.size_zero]
  norm_num

/-- **The cost bound in closed form**: with `n = 4λ + 16L + 13`,
`N λ L = 2 · (1956 n² + 710 n + 80 + 80117100)`. -/
theorem N_eq (secBits L : ℕ) :
    N secBits L = 2 * (1956 * (4 * secBits + 16 * L + 13) ^ 2 + 710 * (4 * secBits + 16 * L + 13) +
      80 + 80117100) := by
  rw [N, descLenOTP_eq, clock, inLen]


/-! ### Correctness and perfect security -/

/-- **The pad's laws**: an implementation whose `E` and `D` output, on `L`-bit keys and words,
the one word `k ⊕ m` and `k ⊕ c`, has the laws of a correct and perfectly secure cipher at
`params λ L` (for a uniform key, `k ⊕ m` is uniform for every message, cslib's
`BitString.uniformList_map_of_bijective`). -/
theorem laws_of_xor (secBits L : ℕ) (E D : DSL.Word → DSL.Word → DSL.AlgCall DSL.Word)
    (henc : ∀ k m : List Bool, k.length = L → m.length = L → (E k m).law = PMF.pure [xorWord k m])
    (hdec : ∀ k c : List Bool, k.length = L → c.length = L → (D k c).law = PMF.pure [xorWord k c]) :
    Cipher.Laws (params secBits L) E D := by
  have hmsg : ∀ m, Cipher.IsMsg (params secBits L) m → m.length = L := by
    intro m hm
    simpa [Cipher.IsMsg, HasLen, params] using hm
  have hkey : ∀ k, Cipher.IsKey (params secBits L) k → k.length = L := fun _ h => h
  -- For a uniform key, `E(k, m) = k ⊕ m` is uniform for every message of length `L`.
  have key : ∀ m : List Bool, m.length = L →
      (uniformWord L).bind (fun k => (E k m).law) = (uniformWord L).map fun c => [c] := by
    intro m hm
    calc (uniformWord L).bind (fun k => (E k m).law)
        = (uniformWord L).bind (fun k => PMF.pure [xorWord k m]) := by
          refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
          exact henc k m (Cslib.BitString.length_of_mem_support_uniformList hk) hm
      _ = ((uniformWord L).map (fun k => xorWord k m)).map fun c => [c] := by
          rw [PMF.map_comp]; exact PMF.bind_pure_comp _ _
      _ = (uniformWord L).map fun c => [c] := by
          rw [Cslib.BitString.uniformList_map_of_bijective _ (xorWord_right_bijective m)
            (fun k => length_xorWord k m) L]
  refine ⟨fun k m hk hm o ho => ?_, fun k m hk hm c hc o ho => ?_, fun m₀ m₁ h₀ h₁ => ?_⟩
  · rw [henc k m (hkey k hk) (hmsg m hm)] at ho
    exact ⟨_, (PMF.mem_support_pure_iff _ _).mp ho⟩
  · rw [henc k m (hkey k hk) (hmsg m hm), PMF.mem_support_pure_iff, List.cons.injEq] at hc
    rw [hc.1, hdec k _ (hkey k hk) (by rw [length_xorWord]; exact hkey k hk),
      xorWord_cancel k m (by rw [hkey k hk, hmsg m hm])] at ho
    exact (PMF.mem_support_pure_iff _ _).mp ho
  · show (uniformWord L).bind _ = (uniformWord L).bind _
    rw [key m₀ (hmsg m₀ h₀), key m₁ (hmsg m₁ h₁)]

/-- The laws of the pad's machines. -/
theorem laws_impl {Alg : Type} {sig : Alg → AlgSig} (hsig : ∀ a, (sig a).outputs.length = 1)
    (secBits L : ℕ) (e d : Alg) :
    Cipher.Laws (params secBits L)
      (fun k m => DSL.AlgCall.ofImpl (impl sig secBits L) e (Cipher.paramsWord (params secBits L)) [k, m])
      (fun k c => DSL.AlgCall.ofImpl (impl sig secBits L) d (Cipher.paramsWord (params secBits L)) [k, c]) :=
  laws_of_xor secBits L _ _
    (fun k m hk hm => run_impl hsig secBits L e k m hk.le hm.le)
    (fun k c hk hc => run_impl hsig secBits L d k c hk.le hc.le)

theorem shannon_outputs (a : ShannonCipher.Alg) : (ShannonCipher.sig a).outputs.length = 1 := by
  cases a <;> rfl

theorem cipher_outputs (a : Cipher.Alg) : (Cipher.sig a).outputs.length = 1 := by
  cases a <;> rfl

/-- The cost fixed by the algorithm table: each machine once, `N λ L`. -/
theorem shannon_cost (secBits L n : ℕ) :
    (ShannonCipher (fun _ => params secBits L)).cost n (impl ShannonCipher.sig secBits L) =
      N secBits L := by
  simp only [ShannonCipher, DSL.PrimitiveSpec.toPrimitive, DSL.PrimitiveSpec.cost]
  rw [show (Finset.univ : Finset ShannonCipher.Alg) = {.E, .D} by decide, Finset.sum_pair (by decide)]
  simp only [impl, one_mul, one_ne_zero, ite_false, N, otpMachine_cost]
  ring

/-- The cost fixed by the algorithm table: each machine once, `N λ L`. -/
theorem cipher_cost {p : ℕ → Cipher.Params} (secBits L n : ℕ) :
    (Cipher p).cost n (impl Cipher.sig secBits L) = N secBits L := by
  simp only [Cipher, DSL.PrimitiveSpec.toPrimitive, DSL.PrimitiveSpec.cost]
  rw [show (Finset.univ : Finset Cipher.Alg) = {.E, .D} by decide, Finset.sum_pair (by decide)]
  simp only [impl, one_mul, one_ne_zero, ite_false, N, otpMachine_cost]
  ring

/-- **The one-time pad is a Shannon cipher** (Boneh–Shoup, Theorem 2.2): correct, perfectly
secure, at cost at most `N λ L`, with no premises, for every registry. -/
theorem shannonCipher_spec (R : Registry) (secBits L : ℕ) :
    Spec (ShannonCipher (fun _ => params secBits L)) R (shannonSubmission R secBits L) := by
  have h := ShannonCipher.props_of_laws (fun _ => params secBits L)
    (fun _ => impl ShannonCipher.sig secBits L) fun _ => laws_impl shannon_outputs secBits L _ _
  refine ⟨fun i _ => ?_, ?_⟩
  · cases i
    · exact h.1
    · exact h.2
  · change CostRate.Matches (fun n => (ShannonCipher (fun _ => params secBits L)).cost n
      (impl ShannonCipher.sig secBits L)) ⊥
    rw [show (fun n => (ShannonCipher (fun _ => params secBits L)).cost n
      (impl ShannonCipher.sig secBits L)) = fun _ => N secBits L from funext fun n =>
        shannon_cost secBits L n]
    apply CostRate.constant
    simp only [N, clock]
    omega

/-- **The one-time pad is semantically secure** at every `λ` (Example 2.9: its advantage is
`0`), at cost at most `N λ L`, with no premises, for every registry. -/
theorem cipher_spec (R : Registry) (secBits L : ℕ) :
    Spec (Cipher (fun _ => params secBits L)) R (cipherSubmission R secBits L) := by
  have h := Cipher.props_of_laws (fun _ => params secBits L)
    (fun _ => impl Cipher.sig secBits L) fun _ => laws_impl cipher_outputs secBits L _ _
  refine ⟨fun i _ => ?_, ?_⟩
  · cases i
    · exact h.1
    · exact h.2
  · change CostRate.Matches (fun n => (Cipher (fun _ => params secBits L)).cost n
      (impl Cipher.sig secBits L)) ⊥
    rw [show (fun n => (Cipher (fun _ => params secBits L)).cost n
      (impl Cipher.sig secBits L)) = fun _ => N secBits L from funext fun n =>
        cipher_cost secBits L n]
    apply CostRate.constant
    simp only [N, clock]
    omega

/-- A growing family with an n-bit key and message at index n. -/
noncomputable def linearLengthSubmission (R : Registry) :
    Submission (Cipher (fun n => params n n)) R where
  impl n := impl Cipher.sig n n
  deps _ := []
  N := Growth.polynomial 2 (by decide)

theorem linearLength_spec (R : Registry) :
    Spec (Cipher (fun n => params n n)) R (linearLengthSubmission R) := by
  have h := Cipher.props_of_laws (fun n => params n n) (fun n => impl Cipher.sig n n)
    fun n => laws_impl cipher_outputs n n _ _
  constructor
  · intro i _
    cases i
    · exact h.1
    · exact h.2
  · change TightCost (fun n => (Cipher (fun n => params n n)).cost n (impl Cipher.sig n n))
      (.polynomial 2 (by decide))
    simp only [cipher_cost]
    apply TightCost.of_polynomial (a := 2) (by decide) (C := 1)
    swap
    · apply Filter.Eventually.of_forall
      intro n
      norm_num only [Rat.cast_ofNat, Real.rpow_two, one_mul]
      exact_mod_cast (show n ^ 2 ≤ N n n by
        have h : n ≤ inLen n n := by unfold inLen; omega
        have hs := Nat.pow_le_pow_left h 2
        unfold N clock
        omega)
    apply CostLe.of_polynomial 2 (by decide) (2 * (1956 * 33^2 + 710 * 33 + 80 + descLenOTP))
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    norm_num only [Rat.cast_ofNat, Real.rpow_two]
    exact_mod_cast (show N n n ≤ 2 * (1956 * 33^2 + 710 * 33 + 80 + descLenOTP) * n^2 by
      have hi : inLen n n ≤ 33 * n := by unfold inLen; omega
      have hsq := Nat.pow_le_pow_left hi 2
      have hn2 : n ≤ n^2 := by nlinarith
      have hc : descLenOTP ≤ descLenOTP * n^2 := Nat.le_mul_of_pos_right _ (by positivity)
      unfold N clock
      nlinarith)

end OTP

end SigabaNeo.Foundations
