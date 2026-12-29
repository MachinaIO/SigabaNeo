import SigabaNeoStd.Circuit.Direct.Basic

/-!
# From structured blocks to Fixed.Net

Compile each shared value once and expose its outputs by zero-cost
projections. A sequential composition passes the entire intermediate value
to the next net. A fold also keeps a reference to the original inputs.
-/
namespace SigabaNeo.Circuit.Direct
open SigabaNeo.Fixed
set_option autoImplicit false

structure Lines (A : WireTy) where
  pin : Nat → Net A .bit
  free : ∀ i, (pin i).schedule.count = 0

variable {A B : WireTy}

namespace Lines
def read (p : Lines A) (a : A.Value) : Bus := fun i => (p.pin i).eval a

def route (p : Lines A) (r : Route) : Lines A where
  pin i := match r i with
    | .lit b => .lit b
    | .input j => p.pin j
  free i := by cases r i <;> simp [Net.schedule,Schedule.count,p.free]

theorem read_route (p : Lines A) (r : Route) (x : A.Value) :
    (p.route r).read x = Pin.read (p.read x) ∘ r := by
  funext i
  cases h : r i <;> simp [read,route,h,Net.eval,Pin.read]

def both (w : Nat) (p : Lines A) (q : Lines B) : Lines (.pair A B) where
  pin i := if i < w then .seq .fst (p.pin i) else .seq .snd (q.pin (i-w))
  free i := by split <;> simp [Net.schedule,Schedule.count,p.free,q.free]

theorem read_both (w : Nat) (p : Lines A) (q : Lines B) (a : A.Value) (b : B.Value) :
    (both w p q).read (a,b) = append w (p.read a) (q.read b) := by
  funext i
  simp only [read,both,append]
  split <;> rfl

def word (n : Nat) : Lines (.vec n) := ⟨fun i => .get i, fun _ => rfl⟩

def pack (p : Lines A) (start : Nat) : (w : Nat) → Net A (.vec w)
  | 0 => .seq (.lit false) (.seq .word (.resize 0))
  | w+1 => .seq (.pair (p.pin (start+w)) (pack p start w)) .cons

theorem pack_free (p : Lines A) (s w : Nat) : (p.pack s w).schedule.count = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [pack,Net.schedule,Schedule.count,p.free,ih]

theorem pack_read (p : Lines A) (x : A.Value) (s w i : Nat) (hi : i < w) :
    ((p.pack s w).eval x).getLsbD i = p.read x (s+i) := by
  induction w with
  | zero => omega
  | succ w ih =>
    rw [pack,Net.eval,Net.eval,Net.eval,BitVec.getLsbD_cons]
    split
    · next h => subst i; rfl
    · exact ih (by omega)

def cell : Lines (.pair .bit (.pair .bit .bit)) where
  pin i := if i = 0 then .fst else if i = 1 then .seq .snd .fst else .seq .snd .snd
  free i := by split <;> first | rfl | split <;> rfl

theorem cell_read (a b c : Bool) : cell.read (a,b,c) = Block.triple a b c := by
  funext i
  simp only [read,cell,Block.triple]
  split <;> first | rfl | split <;> rfl
end Lines

/-- Both the data path and the exact count are checked when constructing the result. -/
structure Built (A : WireTy) (f : A.Value → Bus) (cost : Nat) where
  Out : WireTy
  net : Net A Out
  lines : Lines Out
  correct : ∀ x, lines.read (net.eval x) = f x
  exact : net.schedule.count = cost

namespace Built
variable {f g : A.Value → Bus} {m n : Nat}

def route (p : Lines A) : Built A p.read 0 :=
  ⟨A,.id,p,fun _ => rfl,rfl⟩

def both (w : Nat) (a : Built A f m) (b : Built A g n) :
    Built A (fun x => append w (f x) (g x)) (m+n) :=
  ⟨_,.pair a.net b.net, .both w a.lines b.lines, by
    intro x
    rw [Net.eval,Lines.read_both,a.correct,b.correct], by
    rw [Net.schedule, Schedule.count, a.exact, b.exact]⟩

def chain (a : Built A f m) (h : Bus → Bus)
    (b : Built a.Out (fun x => h (a.lines.read x)) n) :
    Built A (fun x => h (f x)) (m+n) :=
  ⟨_,.seq a.net b.net,b.lines, by
    intro x
    rw [Net.eval,b.correct,a.correct], by
    rw [Net.schedule, Schedule.count, a.exact,b.exact]⟩

def keep (w : Nat) (a : Built A f m) (p : Lines A) :
    Built A (fun x => append w (f x) (p.read x)) m :=
  both w a (route p)

def asWord (w : Nat) (a : Built A f m) : Net A (.vec w) :=
  .seq a.net (a.lines.pack 0 w)

theorem asWord_exact (w : Nat) (a : Built A f m) : (a.asWord w).schedule.count = m := by
  simp [asWord,Net.schedule,Schedule.count,a.exact,Lines.pack_free]

theorem asWord_read (w : Nat) (a : Built A f m) (x : A.Value) (i : Nat) (h : i < w) :
    ((a.asWord w).eval x).getLsbD i = f x i := by
  rw [asWord,Net.eval,Lines.pack_read _ _ _ _ _ h,a.correct,Nat.zero_add]

def asCell {f : (Bool × Bool × Bool) → Bus} (a : Built (.pair .bit (.pair .bit .bit)) f m) : Net.Cell :=
  .seq a.net (.pair (a.lines.pin 1) (a.lines.pin 0))

theorem asCell_eval {f : (Bool × Bool × Bool) → Bus} (a : Built (.pair .bit (.pair .bit .bit)) f m)
    (x : Bool × Bool × Bool) : a.asCell.eval x = (f x 1,f x 0) := by
  rw [← a.correct x]
  rfl

theorem asCell_exact {f : (Bool × Bool × Bool) → Bus} (a : Built (.pair .bit (.pair .bit .bit)) f m) :
    a.asCell.schedule.count = m := by
  simp [asCell,Net.schedule,Schedule.count,a.exact,a.lines.free]
end Built

namespace Block

abbrev Lowerable (b : Block) := ∀ {A : WireTy} (p : Lines A),
  Built A (fun x => b.run (p.read x)) b.work

def lowerScan (w : Nat) (cin : Bool) (a b : Block)
    (fa : a.Lowerable) (fb : b.Lowerable) : (scan w cin a b).Lowerable := by
  intro A p
  let first := fa Lines.cell
  let rest := fb Lines.cell
  refine ⟨.vec (w+1), .seq (.pair (.pair (p.pack 0 w) (p.pack w w)) (.lit cin))
    (.seq (.scan first.asCell rest.asCell) .cons), Lines.word _, ?_, ?_⟩
  · intro x
    simp only [Lines.word,Net.eval]
    suffices h : (fun (i : Fin w) (c : Bool) =>
        (if i.val = 0 then first.asCell.eval else rest.asCell.eval)
        (((p.pack 0 w).eval x).getLsbD i, ((p.pack w w).eval x).getLsbD i,c)) =
        (fun (i : Fin w) (c : Bool) =>
          let z := (if i.val = 0 then a.evaluate else b.evaluate)
            (triple (p.read x i) (p.read x (w+i)) c)
          (z.read 1,z.read 0)) by
      rw [h]
      simp only [run,evaluate,scanWord]
      rfl
    funext i c
    rw [Lines.pack_read _ _ _ _ _ i.isLt, Lines.pack_read _ _ _ _ _ i.isLt,Nat.zero_add]
    split <;> rw [Built.asCell_eval,Lines.cell_read] <;> rfl
  · simp only [Net.schedule,Schedule.count,Lines.pack_free,Built.asCell_exact,List.length_nil,
      Nat.zero_add,Nat.add_zero]
    rfl

def lowerBatch (n w : Nat) (r : Nat → Route) (a : Block)
    (fa : a.Lowerable) : (batch n w r a).Lowerable := by
  intro A p
  let f := fun (t : Nat) (x : A.Value) (i : Nat) =>
    if w ≠ 0 ∧ i/w < t then a.run (Pin.read (p.read x) ∘ r (i/w)) (i%w) else false
  have build (t : Nat) : Built A (f t) (t*a.work) := by
    induction t with
    | zero =>
      refine ⟨A,.id,⟨fun _ => .lit false,fun _ => rfl⟩,?_,by simp [Net.schedule,Schedule.count]⟩
      intro x
      funext i
      simp [f,Lines.read,Net.eval]
    | succ t ih =>
      let last := fa (p.route (r t))
      let zero : Lines A := ⟨fun _ => .lit false,fun _ => rfl⟩
      have h := Built.both (t*w) ih (Built.keep w last zero)
      rw [Nat.succ_mul]
      refine ⟨_,h.net,h.lines,?_,h.exact⟩
      intro x
      rw [h.correct,Lines.read_route]
      funext i
      simp only [append,f]
      by_cases hw : w = 0
      · simp [hw,zero,Lines.read,Net.eval]
      have hp : 0 < w := Nat.pos_of_ne_zero hw
      by_cases hl : i < t*w
      · have ht : i/w < t := (Nat.div_lt_iff_lt_mul hp).mpr hl
        simp [hl,ht,hw,Nat.lt_succ_of_lt ht]
      by_cases hu : i < (t+1)*w
      · have he : i/w = t := by
          have := (Nat.div_lt_iff_lt_mul hp).mpr hu
          have := (Nat.le_div_iff_mul_le hp).mpr (Nat.le_of_not_lt hl)
          omega
        have hm : i%w = i-t*w := by rw [Nat.mod_eq_sub_mul_div,he,Nat.mul_comm]
        rw [Nat.succ_mul] at hu
        simp [hl,hw,he,hm,show i-t*w < w by omega]
      · have hge : ¬ i/w < t+1 := by rw [Nat.div_lt_iff_lt_mul hp]; exact hu
        rw [Nat.succ_mul] at hu
        simp [hl,hge,show ¬ i-t*w < w by omega,zero,Lines.read,Net.eval]
  let h := build n
  refine ⟨_,h.net,h.lines,?_,h.exact⟩
  intro x
  rw [h.correct]
  funext i
  simp only [f,run,evaluate,Array.getElem?_ofFn]
  by_cases hw : w = 0 <;> by_cases hi : i/w < n <;> simp [hw,hi]

def lowerFold (n w : Nat) (init : Block) (r : Nat → Route) (a : Block)
    (fi : init.Lowerable) (fa : a.Lowerable) : (fold n w init r a).Lowerable := by
  intro A p
  induction n with
  | zero =>
    simp only [work,schedule,Schedule.count,Nat.zero_mul,Nat.add_zero]
    exact fi p
  | succ n ih =>
    let next := Built.keep w ih (p.route (r n))
    let h := next.chain a.run (fa next.lines)
    refine ⟨_,h.net,h.lines,?_,?_⟩
    · intro x
      rw [h.correct,Lines.read_route]
      simp [run,evaluate,List.range_succ]
    · rw [h.exact]
      simp [work,schedule,Schedule.count,Nat.succ_mul,Nat.add_assoc]

def lower : (a : Block) → a.Lowerable
  | .wires r => fun p => ⟨_,.id,p.route r,fun x => Lines.read_route p r x,rfl⟩
  | .nand => fun p =>
    ⟨.bit,.seq (.pair (p.pin 0) (p.pin 1)) .nand,⟨fun _ => .id,fun _ => rfl⟩,fun _ => rfl,
      by simp [Net.schedule,Schedule.count,p.free,work,schedule]⟩
  | .pair w a b => fun p => Built.both w (a.lower p) (b.lower p)
  | .seq a b => fun p => Built.chain (a.lower p) b.run (b.lower (a.lower p).lines)
  | .scan w cin a b => lowerScan w cin a b a.lower b.lower
  | .batch n w r a => lowerBatch n w r a a.lower
  | .fold n w i r a => lowerFold n w i r a i.lower a.lower

def toNet (a : Block) (n m : Nat) : Net (.vec n) (.vec m) :=
  (a.lower (Lines.word n)).asWord m

theorem toNet_exact (a : Block) (n m : Nat) : (a.toNet n m).schedule.count = a.work :=
  Built.asWord_exact _ _

theorem toNet_correct (a : Block) (n m : Nat) (x : BitVec n) (i : Nat) (hi : i < m) :
    ((a.toNet n m).eval x).getLsbD i = a.run x.getLsbD i :=
  Built.asWord_read m (a.lower (Lines.word n)) x i hi

/-- A deterministic fixed interface. Random inputs, when present, occupy
explicit pins. A block does not sample or call the oracle internally. -/
def toCircuit (a : Block) (n m : Width) : Fixed.Circuit [.bits n] [.bits m] :=
  .bind (t := .bits m) (.circuit (.word (.wire .here)) (a.toNet n.n m.n))
    (.ret (.cons (.wire .here) .nil))

theorem toCircuit_exact (a : Block) (n m : Width) : (a.toCircuit n m).work = a.work :=
  toNet_exact a n.n m.n

theorem toCircuit_correct (a : Block) (n m : Width) (x : BitVec n.n) (i : Nat) (hi : i < m.n) :
    (((a.toCircuit n m).run (.cons ⟨x⟩ .nil) 0).get .here).data.getLsbD i = a.run x.getLsbD i :=
  toNet_correct a n.n m.n x i hi

end Block
end SigabaNeo.Circuit.Direct
