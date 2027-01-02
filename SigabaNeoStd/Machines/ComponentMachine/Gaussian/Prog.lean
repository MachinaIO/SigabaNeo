import SigabaNeoStd.Machines.ComponentMachine.Gaussian.Blocks

/-!
# The coefficient program of the Gaussian sampler machine

The machine runs on forty tapes. The first twenty are those of the sampler machines
(`SigabaNeo.ComponentMachines.Sampler.Sp`); the coefficient program `innerG` also uses

| tape | word |
| --- | --- |
| `13` | the candidate in `K + 1` bits |
| `14` | the scratch of the reductions |
| `15` | the sign |
| `17` | the negated candidate |
| `18` | the flag of a first acceptance |
| `19` | a copy of the coins |
| `20`, `21`, `22`, `23` | `1^(2X)`, `1^(4X)`, `1^(X² + 2X)`, `1^(8X²)` |
| `24`, `25` | `0^(2X+1)`, `1 0^(2X)` |
| `26` | `1` |
| `27` | `2^K − 2` in `K + 1` bits |
| `28`, `29`, `30`, `31` | the counters of the attempts, tests, triples and bits |
| `32` | the leading magnitude bits in `2X + 1` bits |
| `33` | the preceding rank in `2X + 1` bits |
| `34`, `35` | the current word and its comparison |
| `36`, `37` | the flags of a running test: active, result |
| `38`, `39` | the flags of the attempt and of the coefficient: accepted, found |

Every block is a fixed sequence of column primitives and balanced bit branches.
-/

namespace SigabaNeo.ComponentMachines.Gaussian

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Sampler

/-- Read the next `2X` coins into the word `34`, compare it with the word `b`, and keep the
flag `36` only when it is smaller. -/
def cmpW (b : Fin 40) : Prog 40 :=
  .seq (.prim (.copy 34 24)) <| .seq (.prim (.copy 31 20)) <| .seq (shiftL 31 34 11) <|
  .seq (.prim (.copy 35 34)) <| .seq (.prim (.carry ltOp 35 b)) <| .seq (andF 36 35)
    (.prim (.clear 35))

/-- One triple of an exponential test. -/
def tripleBody : Prog 40 :=
  .seq (cmpW 32) <| .seq (cmpW 32) <| .seq (cmpW 33) <| .seq (.prim (.copy 33 34)) <|
  .seq (xorF 37 36) (.prim (.clear 34))

/-- One exponential test. -/
def testBody : Prog 40 :=
  .seq (.prim (.copy 36 26)) <| .seq (.prim (.copy 37 26)) <| .seq (.prim (.copy 33 25)) <|
  .seq (.prim (.copy 30 21)) <| .seq (.loop 30 tripleBody) <| .seq (andF 38 37) <|
  .seq (.prim (.clear 36)) <| .seq (.prim (.clear 37)) (.prim (.clear 33))

/-- Read the sign, the leading magnitude bits and the magnitude modulo `2^K − 1`. -/
def readA : Prog 40 :=
  .seq (.prim (.pop 11 15)) <|
  .seq (.prim (.copy 19 11)) <| .seq (.prim (.copy 32 24)) <| .seq (.prim (.copy 31 20)) <|
  .seq (shiftL 31 32 19) <| .seq (.prim (.clear 19)) <|
  .seq (.prim (.copy 13 9)) <| .seq (.prim (.copy 31 22)) (.loop 31 (hornerStepG 13 11 8 14))

/-- The tests of an attempt. -/
def testsA : Prog 40 :=
  .seq (.prim (.copy 38 26)) <| .seq (.prim (.copy 29 6)) (.loop 29 testBody)

/-- The negated candidate `2^K − 2 − r`. -/
def negA : Prog 40 := .seq (.prim (.copy 17 27)) (sub 17 13)

/-- Take the negated candidate on a set sign, and keep the candidate when it is the first
accepted one. -/
def commitA : Prog 40 :=
  .seq (selF 15 13 17) <|
  .seq (.prim (.copy 18 38)) <| .seq (andNotF 18 39) <| .seq (selF 18 12 13) <|
  .seq (orF 39 38) <|
  .seq (.prim (.clear 15)) <| .seq (.prim (.clear 32)) <| .seq (.prim (.clear 13)) <|
  .seq (.prim (.clear 38)) <| .seq (.prim (.clear 17)) (.prim (.clear 18))

/-- The selection of an attempt. -/
def selectA : Prog 40 := .seq negA commitA

/-- One attempt. -/
def attemptBody : Prog 40 := .seq readA (.seq testsA selectA)

/-- One coefficient: the first accepted attempt, or zero. -/
def innerG : Prog 40 :=
  .seq (.prim (.copy 39 26)) <| .seq (setZero 39) <| .seq (.prim (.copy 28 23)) <|
  .seq (.loop 28 attemptBody) (.prim (.clear 39))

end SigabaNeo.ComponentMachines.Gaussian
