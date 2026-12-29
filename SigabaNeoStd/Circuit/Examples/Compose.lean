import SigabaNeoStd.Circuit.Compose

/-!
# Examples of composite circuits

An "attacker" circuit `adv` copies its input to its output, and an attacker `advQ` asks its oracle
`"0"` about its input. The glue `wrap` copies the composite's input into the attacker's input
`a.x` and the attacker's output `a.y` into the composite's output. The composites are checked by
evaluation (`Implementation.runWith`), and the general theorems are instantiated.
-/

namespace SigabaNeo.Circuit.Examples

open SigabaNeo Circuit

/-- One byte in `x`, copied to `y`. -/
def adv : Implementation where
  name := "adv"
  buffers := [⟨"x", 1, 8⟩, ⟨"y", 1, 8⟩]
  algorithms := [{ name := "f", inputs := ["x"], outputs := ["y"],
                   body := .copy { buf := "y" } { buf := "x" } 1 }]

/-- One byte in `x`, sent to the oracle `"0"`; the answer goes to `y`. -/
def advQ : Implementation where
  name := "advQ"
  buffers := [⟨"x", 1, 8⟩, ⟨"y", 1, 8⟩]
  algorithms := [{ name := "f", inputs := ["x"], outputs := ["y"],
                   body := .oracle "0" [({ buf := "x" }, 1)] [({ buf := "y" }, 1)] }]

/-- The glue: copy `in` to the attacker's `a.x`, run it, copy its `a.y` to `out`. -/
def wrap : Glue where
  buffers := [⟨"in", 1, 8⟩, ⟨"out", 1, 8⟩]
  inputs := ["in"]
  outputs := ["out"]
  pre := .copy { buf := "a.x" } { buf := "in" } 1
  post := .copy { buf := "out" } { buf := "a.y" } 1

example : wrap.Fits "a." := by decide

/-- No oracle. -/
def noOracle : String → List (List ℕ × ℕ) → List (ℕ × ℕ) → Run (List (List ℕ)) :=
  fun _ _ _ => failure

/-- The oracle `"1"` adds one to the first element of its query. -/
def succOracle : String → List (List ℕ × ℕ) → List (ℕ × ℕ) → Run (List (List ℕ)) :=
  fun o ins _ => if o = "1" then pure [[((ins.headD ([], 0)).1.headD 0 + 1)]] else failure

/-- The composite runs the attacker on its input. -/
example : (adv.sandwich wrap "a." id "f").runWith 0 noOracle "main" [#[5]] [] = some [#[5]] := by
  decide

/-- The oracle `"0"` of `advQ` is moved to `"1"`. (`chanName` does this for programs; it parses
numerals with `String.toNat?`, which the kernel does not evaluate, so the evaluated example names
the move directly.) -/
example :
    (advQ.sandwich wrap "a." (fun o => if o = "0" then "1" else "") "f").runWith 0 succOracle
      "main" [#[5]] [] = some [#[6]] := by
  decide

/-- Without forwarding, the attacker's query reaches no answering channel and the run fails. -/
example : (advQ.sandwich wrap "a." id "f").runWith 0 succOracle "main" [#[5]] [] = none := by
  decide

/-- The same run, through the general theorem: the composite is `pre`, the attacker, `post`. -/
example (xs : List (Array ℕ)) :
    (adv.sandwich wrap "a." id "f").run 0 ⟨Run.coins, noOracle⟩ "main" xs = (do
      guardM (xs.length = 1)
      guardM ((adv.sandwich wrap "a." id "f").inputsFit 0 wrap.inputs xs)
      let s₁ ← Node.run (adv.sandwich wrap "a." id "f") 0 ⟨Run.coins, noOracle⟩ wrap.pre
        (adv.sizeEnv 0) ((adv.sandwich wrap "a." id "f").initStore 0 wrap.inputs xs)
      let sA ← Node.run adv 0 (Handler.comap ⟨Run.coins, noOracle⟩ id)
        (.copy { buf := "y" } { buf := "x" } 1) (adv.sizeEnv 0) (wrap.inner adv s₁)
      let s₃ ← Node.run (adv.sandwich wrap "a." id "f") 0 ⟨Run.coins, noOracle⟩ wrap.post
        (adv.sizeEnv 0) (wrap.outer s₁ ++ sA.prefixed "a.")
      wrap.outputs.mapM (Store.get s₃)) :=
  Implementation.run_sandwich (a := adv.algorithms.head!) rfl (by decide) 0 _ xs

/-- The attacker as a program, and the composite program. -/
def advP : Program 1 := { circuit := advQ, alg := "f", κ := 0 }

/-- The composite program with the attacker's channel forwarded to channel `1` of two. -/
def redP : Program 2 := advP.sandwich wrap "a." fun _ => 1

example : redP.Deterministic := by decide

/-- The cost bound, instantiated: `chanName` turns `"0"` into `"1"`, so names grow by at most one
character. -/
example : redP.cost ≤ (1 + "a.".length + 1) * advP.cost + wrap.overhead redP.circuit 0 :=
  Program.cost_sandwich (a := advQ.algorithms.head!) rfl (by decide) 1 fun o => by
    unfold chanName
    split
    · split
      · simp only [show (toString ((1 : Fin 2) : ℕ)).length = 1 from rfl]; omega
      · simp
    · simp

/-- The charges: the attacker's query, charged on channel `1`. -/
example (c : Fin 2 × List Bool → ℕ) :
    redP.queryCost c = Program.charges redP.circuit 0 (Program.charge c) wrap.pre (advQ.sizeEnv 0) +
      advP.queryCost (fun q => c (1, q.2)) +
      Program.charges redP.circuit 0 (Program.charge c) wrap.post (advQ.sizeEnv 0) :=
  Program.queryCost_sandwich (a := advQ.algorithms.head!) rfl (by decide) c

end SigabaNeo.Circuit.Examples
