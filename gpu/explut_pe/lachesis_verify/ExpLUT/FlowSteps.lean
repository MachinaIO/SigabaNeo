import ExpLUT.FlowSimulation

/-! Local proof rules for a projected control path. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

variable {g : Graph} {p : Contract} {x : File} {i b w : Nat}
  {j k : Target} {d : Reg} {op : AluOp} {xs : List (Src Reg)}
  {a : Src Reg} {n l q : Nat} {sp : Win}

/-- Compositional rules expose a node and charge precisely the outgoing
    instruction plus its silent prefix. -/
theorem Safe.calc (node : g.node i = .calc op d xs j) {v : Nat}
    (hv : op.apply (xs.map (value x)) = v)
    (pos : j.gap+1 ≤ b)
    (cont : Safe g p j.key (put x d v) w (b-(j.gap+1))) :
    Safe g p i x w b := by
  apply Safe.step (by omega)
  rw [node, Node.ok,hv]
  exact ⟨_, by omega, cont⟩

theorem Safe.arg (node : g.node i = .arg l q d j) {v : Nat}
    (hv : p.arg l q = some v)
    (pos : j.gap+1 ≤ b)
    (cont : Safe g p j.key (put x d v) w (b-(j.gap+1))) :
    Safe g p i x w b := by
  apply Safe.step (by omega)
  rw [node, Node.ok]
  exact ⟨v,hv,_,by omega,cont⟩

theorem Safe.read (node : g.node i = .read sp l n a j)
    (mem : p.read w sp l n (value x a))
    (pos : j.gap+1 ≤ b)
    (cont : Safe g p j.key x w (b-(j.gap+1))) :
    Safe g p i x w b := by
  apply Safe.step (by omega)
  rw [node, Node.ok]
  exact ⟨mem,_,by omega,cont⟩

theorem Safe.write (node : g.node i = .write sp l n a j) {w' : Nat}
    (mem : p.write w sp l n (value x a) w')
    (pos : j.gap+1 ≤ b)
    (cont : Safe g p j.key x w' (b-(j.gap+1))) :
    Safe g p i x w b := by
  apply Safe.step (by omega)
  rw [node, Node.ok]
  exact ⟨w',mem,_,by omega,cont⟩

theorem Safe.branch (node : g.node i = .branch d j k) {t : Target}
    (choice : (if x d != 0 then j else k) = t)
    (pos : t.gap+1 ≤ b)
    (cont : Safe g p t.key x w (b-(t.gap+1))) :
    Safe g p i x w b := by
  apply Safe.step (by omega)
  rw [node, Node.ok,choice]
  exact ⟨_,by omega,cont⟩

theorem Safe.both (node : g.node i = .both j k)
    (pos : max j.gap k.gap+1 ≤ b)
    (yes : Safe g p j.key x w (b-(j.gap+1)))
    (no : Safe g p k.key x w (b-(k.gap+1))) :
    Safe g p i x w b := by
  apply Safe.step (by omega)
  rw [node,Node.ok]
  exact ⟨⟨_,by omega,yes⟩,_,by omega,no⟩

theorem Safe.go (node : g.node i = .go j)
    (pos : j.gap+1 ≤ b)
    (cont : Safe g p j.key x w (b-(j.gap+1))) :
    Safe g p i x w b := by
  apply Safe.step (by omega)
  rw [node, Node.ok]
  exact ⟨_,by omega,cont⟩

theorem Safe.stop (node : g.node i = .stop) (pos : 0 < b) :
    Safe g p i x w b := by
  apply Safe.step pos
  rw [node,Node.ok]
  trivial

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.Safe.calc
#print axioms Flow.Safe.arg
#print axioms Flow.Safe.read
#print axioms Flow.Safe.write
#print axioms Flow.Safe.branch
#print axioms Flow.Safe.both
#print axioms Flow.Safe.go
#print axioms Flow.Safe.stop
end ExpLUT
