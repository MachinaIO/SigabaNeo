import ExpLUT.InitReadback

/-! A byte-exact postimage function. No mutable memory or replay state
is needed to compose the numerical circuits. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify

theorem range_aligned {c : Context} {r : PEArray} (mem : r ∈ c.ranges) :
    r.width % 8 = 0 := by
  rcases c with ⟨⟨t,b⟩,_,_,_,_,_⟩
  cases t <;> cases b <;>
    simp [Context.ranges,Mode.n,Mode.L,Mode.rows,List.range_succ] at * <;>
    grind

namespace Launch

def owners (out : List PEArray) := out.flatMap fun d =>
  (List.range d.count).map fun i => (d,i)

def hit (x : Nat) (t : PEArray × Nat) :=
  let a := t.1.base+t.2*t.1.stride
  decide (a ≤ x ∧ x < a+t.1.width)

def written (out : List PEArray) (x : Nat) :=
  ((owners out).find? (hit x)).isSome

def paint (g : Launch) (old : ByteMemory) : ByteMemory := fun x =>
  match (owners g.out).find? (hit x) with
  | none => old x
  | some (d,i) =>
    let a := d.base+i*d.stride
    let j := (x-a)/8
    some (byteOf (g.number i (a+8*j)) ((x-a)%8))

variable {g : Launch} {m u : Bytes} {x : Nat}

theorem paint_some (old : ByteMemory) (g : Launch) (x : Nat) :
    (g.paint old x).isSome ↔ (old x).isSome ∨ written g.out x := by
  unfold paint written
  cases (owners g.out).find? (hit x) <;> simp

theorem paint_other {old : ByteMemory} (h : ¬ written g.out x) :
    g.paint old x = old x := by
  unfold paint
  unfold written at h
  cases hx : (owners g.out).find? (hit x) <;> simp_all

theorem owner_of (h : ∃ i, g.owns i x) : written g.out x := by
  obtain ⟨i,hi⟩ := h
  simp only [owns,Dense.ownsByte,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at hi
  obtain ⟨d,hd,ic,le,lt⟩ := hi.2
  exact List.find?_isSome.mpr ⟨(d,i),List.mem_flatMap.mpr ⟨d,hd,
    List.mem_map.mpr ⟨i,List.mem_range.mpr ic,rfl⟩⟩,decide_eq_true ⟨le,lt⟩⟩

theorem Published.paint_eq (pub : g.Published m u) (comp : g.Complete u) :
    stored g.p.heap u = g.paint (stored g.p.heap m) ∧
    snapshot g.p.heap u = g.paint (snapshot g.p.heap m) := by
  suffices ∀ x, stored g.p.heap u x = g.paint (stored g.p.heap m) x ∧
      snapshot g.p.heap u x = g.paint (snapshot g.p.heap m) x from
    ⟨funext fun x => (this x).1,funext fun x => (this x).2⟩
  intro x
  unfold paint
  cases hm : (owners g.out).find? (hit x) with
  | none =>
    exact pub.outside x fun i _ ho => by
      have used := owner_of (g := g) (x := x) ⟨i,ho⟩
      simp [written,hm] at used
  | some t =>
    obtain ⟨d,i⟩ := t
    have hm' := List.mem_of_find?_eq_some hm
    obtain ⟨r,mem,atRow⟩ := List.mem_flatMap.mp hm'
    obtain ⟨j,ij,eq⟩ := List.mem_map.mp atRow
    change (r,j) = (d,i) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have width : r.width%8 = 0 := by
      have m' := mem
      change r ∈ g.a.out g.p g.steps g.stage at m'
      rw [translate (a := g.a) (c := g.cfg 0) _ _ _ rfl] at m'
      obtain ⟨d,hd,eq⟩ := List.mem_map.mp m'
      rw [← eq]
      exact range_aligned (c := g.cfg 0) (r := d) hd
    let a := r.base+j*r.stride
    have hitx := List.find?_some hm
    have inRow : a ≤ x ∧ x < a+r.width := of_decide_eq_true hitx
    have cells := (comp r mem j (List.mem_range.mp ij) ((x-a)/8)
      (by change (x-(r.base+j*r.stride))/8 < r.width/8; unfold a at *;omega)).2.2.2
      ((x-a)%8) (by omega)
    have same : r.base+j*r.stride+8*((x-a)/8)+(x-a)%8 = x := by unfold a at *; omega
    rw [same] at cells
    exact cells.2

theorem Complete.primary (h : g.Complete u) {i j : Nat} (hi : i < g.a.n)
    (hj : j < g.a.destinationPort.count) :
    let a := g.a.dest g.p i+8*j
    g.At u i a (g.number i a) := by
  have row := h _ (g.a.member g.p g.steps g.stage) i hi j
    (by change j < 8*g.a.destinationPort.count/8; omega)
  dsimp only [Mode.primary] at row
  dsimp only [Mode.dest,Mode.pointer]
  rw [Nat.add_right_comm (g.a.origin g.p) _ (i*g.a.stride)] at row
  exact row

end Launch

end Verify
end ExpLUT.InitPTX

namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink InitPTX InitPTX.Verify

theorem dense_init_numeric {a : Mode} {p : Dense.Plan} {steps : Nat} {st : Stage} {m : Bytes}
    (code : codeReady a (p.kernel a.task.kind)) (budget : ceiling a ≤ p.fuel)
    (inputs : Input a p.toLayout steps m) :
    let g := actual a p steps st m
    ∃ u, Checked.job p (a.shape steps) m (st,.grid a.task.op a.n) = some u ∧
      g.Published m u ∧ g.Complete u ∧
      stored p.heap u = g.paint (stored p.heap m) ∧
      snapshot p.heap u = g.paint (snapshot p.heap m) := by
  obtain ⟨u,ok,pub⟩ := dense_init (st := st) code budget inputs
  have comp := pub.complete (words_lt _ _)
  exact ⟨u,ok,pub,comp,pub.paint_eq comp⟩

end ExpLUT
