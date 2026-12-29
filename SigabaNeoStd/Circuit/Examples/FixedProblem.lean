import SigabaNeo.Trusted.Fixed.Submission

/-! A small typed test problem for the fixed submission path. Both games are
identical by construction. This example makes no cryptographic claim. -/

namespace SigabaNeo.Fixed.Example

def w (k : Nat) : Width := ⟨k+1, Nat.succ_pos k⟩

def signature (v : Width) : Signature :=
  ⟨"Mix", [.uint v, .uint v], [.uint v.next.next, .bits one], true⟩

def goal (v : Width) (g : Circuit (signature v).inputs (signature v).outputs) : Prop :=
  g.coins = 1 ∧ ∀ (x y : Val (.uint v)) r,
    result (g.output (.cons x (.cons y .nil)) r) =
      (2 * (x.data.toNat + y.data.toNat), r.val)

noncomputable def trivialGame : Game [.bit] :=
  ⟨PMF.pure (.cons (Val.flag false) .nil), PMF.pure (.cons (Val.flag false) .nil)⟩

noncomputable def addAndSample : Problem where
  count := 1
  positive := by decide
  sig k _ := signature (w k)
  preview := 7
  correct f := ∀ k i, goal (w k) (f k i)
  sourcePorts _ := [.bit]
  targetPorts _ := [.bit]
  assumption _ := trivialGame
  challenge _ _ := trivialGame
  budget _ := 1
  loss _ := 1
  loss_pos _ := by decide
  budget_nonneg _ := zero_le_one

end SigabaNeo.Fixed.Example
