import SigabaNeoStd.Graph.Examples.FixedSubmission
import SigabaNeoStd.Graph.Examples.Fixed
import SigabaNeoStd.Graph.FixedBridge

namespace SigabaNeo.Fixed.Test
open SigabaNeo.Fixed

def byte : Width := ⟨8, by decide⟩

example : Subgraph [.uint byte, .uint byte] [.uint byte.next] := Standard.add byte
example : (Standard.add one).work = 5 := rfl
example : (Standard.add byte).work = 68 := rfl
example : (Standard.sub byte).work = 90 := rfl
example : (Standard.mul byte).work = 1236 := rfl
example : (Example.mix byte).graph.work = 145 := rfl
example : (Example.mix byte).graph.coins = 1 := rfl
example : Examples.shared.coins = 1 ∧ Examples.fresh.coins = 2 := ⟨rfl, rfl⟩
example : (Graph.parallel (Standard.add byte).graph (Standard.add byte).graph).work = 136 := rfl
example : (Graph.parallel (Standard.add byte).graph (Standard.add byte).graph).span = 68 := rfl

def bitNot : Graph [.bit] [.bit] :=
  .bind (.circuit (.bit (.wire .here)) (.seq Net.inv .word) (t := .bit))
    (.ret (.cons (.wire .here) .nil))

example : (Graph.loop (10^30) bitNot).work = 10^30 := rfl
example : ((Graph.loop 3 bitNot).run (.cons (Val.flag true) .nil) 0).get .here =
    Val.flag false := rfl

-- A certificate cannot silently change the computed value or its cost.
#check_failure (rfl : (Standard.add byte).work = 67)
#check_failure (rfl : (Net.add 1).eval (1#1, 1#1) = 0#2)
#check_failure (fun (x : Bool → Bool) ↦ (x : Net Bool Bool))

end SigabaNeo.Fixed.Test
