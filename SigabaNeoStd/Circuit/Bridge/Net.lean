import SigabaNeoStd.Circuit.Bridge.Scan

/-! Lower typed nets to straight-line code with exactly one write per NAND. -/
namespace SigabaNeo.Fixed.Compilation
open SigabaNeo.Circuit.Direct
set_option autoImplicit false
set_option maxHeartbeats 600000


variable {a b : WireTy} {s n : Nat} {x : Bus}

def padded (p : Route) (n i : Nat) : Pin := if i<n then p i else .lit false

theorem padded_bit {p : Route} {v : BitVec n} (h : Word s x p v) (i : Nat) :
    Bit s x (padded p n i) (v.getLsbD i) := by
  rw [padded]
  split
  · exact h i (by assumption)
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    exact Bit.lit _ _ _

def net : {a b : WireTy} → Net a b → Layout a → Build (Layout b)
  | _,_,.id,p => give p
  | _,_,.fst,p => give p.1
  | _,_,.snd,p => give p.2
  | _,_,.pair f g,p => next (net f p) fun u => finish (net g p) fun v => (u,v)
  | _,_,.seq f g,p => next (net f p) (net g)
  | _,_,.nand,p => gate p.1 p.2
  | _,_,.lit b,_ => give (.lit b)
  | _,_,.word,p => give (fun _ => p)
  | _,_,.cons (w:=w),p => give (high p.2 w p.1)
  | _,_,.get (w:=w) i,p => give (padded p w i)
  | _,_,.resize (w:=w) _,p => give (padded p w)
  | _,_,.shl k,p => give fun i => if i<k then .lit false else p (i-k)
  | _,_,.scan (w:=w) f g,p => scan (net f) (net g) p.1.1 p.1.2 p.2 w

def NetCorrect (g : Net a b) :=
  ∀ {s : Nat} {x : Bus} (p : Layout a) (v : a.Value), Matches s x p v →
    Produces (net g p) s x g.schedule.count (fun r t y => Matches (a:=b) t y r (g.eval v))

theorem cell_correct {g : Net.Cell} (h : NetCorrect g) : CellCorrect (net g) g.eval g.schedule.count := by
  intro s x p q r u v b hp hq hr
  exact h (s:=s) (x:=x) (p,q,r) (u,v,b) ⟨hp,hq,hr⟩

theorem net_correct (g : Net a b) : NetCorrect g := by
  induction g <;> intro s x p v h
  case id => exact Produces.give h
  case fst => exact Produces.give h.1
  case snd => exact Produces.give h.2
  case pair f g ihf ihg =>
    rw [Net.schedule,Schedule.count,net,Net.eval]
    apply (ihf _ _ h).next
    intro q t y e hq
    apply (ihg _ _ (h.later e)).finish
    intro r u z e' hr
    exact ⟨hq.later e',hr⟩
  case seq f g ihf ihg =>
    rw [Net.schedule,Schedule.count,net,Net.eval]
    exact (ihf _ _ h).next fun _ _ _ _ hq => ihg _ _ hq
  case nand =>
    exact gate_correct h.1 h.2
  case lit => exact Produces.give (Bit.lit _ _ _)
  case word =>
    apply Produces.give
    intro i hi
    change i<1 at hi
    change Bit s x p ((BitVec.ofBool v).getLsbD i)
    rw [BitVec.getLsbD_ofBool,decide_eq_true (by omega : i=0),Bool.true_and]
    exact h
  case cons =>
    exact Produces.give (high_word h.2 h.1)
  case get i => exact Produces.give (padded_bit h i)
  case resize w m =>
    apply Produces.give
    intro i hi
    change Bit s x (padded p w i) ((BitVec.setWidth m v).getLsbD i)
    rw [BitVec.getLsbD_setWidth,decide_eq_true hi,Bool.true_and]
    exact padded_bit h i
  case shl w k =>
    apply Produces.give
    intro i hi
    change Bit s x (if i<k then .lit false else p (i-k)) (((v : BitVec w) <<< k).getLsbD i)
    rw [BitVec.getLsbD_shiftLeft,decide_eq_true hi,Bool.true_and]
    split
    · rename_i he
      simp only [decide_eq_true he,Bool.not_true,Bool.false_and]
      exact Bit.lit _ _ _
    · rename_i he
      simp only [decide_eq_false he,Bool.not_false,Bool.true_and]
      exact h _ (by omega)
  case scan w f g ihf ihg =>
    rcases v with ⟨⟨u,v⟩,c⟩
    rw [Net.eval,iterate_eq f.eval g.eval u v c]
    exact scan_correct (cell_correct ihf) (cell_correct ihg) h.1.1 h.1.2 h.2 w le_rfl

end SigabaNeo.Fixed.Compilation
