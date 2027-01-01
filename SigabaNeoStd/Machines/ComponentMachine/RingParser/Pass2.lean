import SigabaNeoStd.Machines.ComponentMachine.RingParser.Pass2Run
import SigabaNeoStd.Machines.ComponentMachine.RingParser.Pass2Max
import SigabaNeoStd.Machines.ComponentMachine.RingParser.Pass2Cost

/-!
# The check pass of `ParseInst`

`pass2 : Prog 35` reads the cell word `CL` (tape `0`), the unary sizes `1^m`, `1^N`, `1^K`
(tapes `1`–`3`; only their lengths matter), the row-`0` registers `R0` of the `m` ring elements
(tape `4`) and the `m N` value registers `BV` (tape `5`), and writes

* `A` (tape `6`): `(aOut N r0s).flatten`, the coefficients of the ring elements,
* `B` (tape `7`): `(bOut bvs).flatten`, the reduced values,
* `OK` (tape `8`): `[checkOk N r0s bvs CL]`, the verdict of the check pass.

Main results:

* `run_pass2`: the semantics; no other tape changes and the scratch tapes `9`–`34` are blank
  before and after.
* `wf_pass2`, `coinFree_pass2`, `obl_pass2`: syntactic properties.
* `maxLe_pass2`: every intermediate word has at most `maxLen s + 16` bits.
* `cnt_pass2_ge`, `cnt_pass2_le`: the charged time is `Θ(m N² K M)`.
-/

namespace SigabaNeo.ComponentMachines.RingParser

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

/-- **The semantics of the check pass.** -/
theorem run_pass2 (s : Store 35) (m N K : ℕ) (r0s : List (List (List Bool)))
    (bvs : List (List Bool)) (h1 : (s 1).length = m) (h2 : (s 2).length = N)
    (h3 : (s 3).length = K) (hN : 1 ≤ N) (hr0s : r0s.length = m)
    (hr0 : ∀ r0 ∈ r0s, r0.length = N ∧ ∀ x ∈ r0, x.length = K)
    (hbvs : bvs.length = m * N) (hbv : ∀ x ∈ bvs, x.length = K)
    (h4 : s 4 = (r0s.map List.flatten).flatten) (h5 : s 5 = bvs.flatten)
    (hblank : ∀ t : Fin 35, 9 ≤ t.val → s t = []) :
    run pass2 s = Function.update (Function.update (Function.update s 6
      (aOut N r0s).flatten) 7 (bOut bvs).flatten) 8 [checkOk N r0s bvs (s 0)] := by
  subst h1 h2 h3
  exact Pass2.run_pass2' s r0s bvs hN hr0s (fun r0 hr => ⟨(hr0 r0 hr).2, (hr0 r0 hr).1⟩) hbvs hbv
    h4 h5 hblank

theorem wf_pass2 : pass2.WF := Pass2.wf_pass2

theorem coinFree_pass2 : pass2.CoinFree := Pass2.coinFree_pass2

theorem obl_pass2 : pass2.Obl := Pass2.obl_pass2

/-- **The words of the check pass** stay at most `maxLen s + 16` bits long. -/
theorem maxLe_pass2 (M : ℕ) (s : Store 35) (hM : maxLen s + 16 ≤ M) : MaxLe M pass2 s :=
  Pass2.maxLe_pass2' s hM

/-- **The charged time of the check pass**, from below. -/
theorem cnt_pass2_ge (M : ℕ) (s : Store 35) (m N K : ℕ) (h1 : (s 1).length = m)
    (h2 : (s 2).length = N) (h3 : (s 3).length = K) :
    m * N * N * K * M ≤ cnt M pass2 s := by
  subst h1 h2 h3; exact Pass2.cnt_pass2_ge M s

/-- **The charged time of the check pass**, from above. -/
theorem cnt_pass2_le (M : ℕ) (s : Store 35) (m N K : ℕ) (h1 : (s 1).length = m)
    (h2 : (s 2).length = N) (h3 : (s 3).length = K) (hN : 1 ≤ N) (hK : 1 ≤ K) :
    cnt M pass2 s ≤ 10000 * (m * N * N * K + 1) * (M + 1) := by
  subst h1 h2 h3; exact Pass2.cnt_pass2_le M s hN hK

end SigabaNeo.ComponentMachines.RingParser
