import ExpLUT.InitLayout

/-! Connect an arithmetic cut to the exact layout, initial byte arrays,
and exterior frame of an in-place update. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {a : Mode} {p : Dense.Layout} {steps i : Nat} {st : Stage}
  {m : Bytes} {body : Code} {x y q : Nat → Nat} {fuel : Nat} {f : Replay.Frame}

def Outside (out : List PEArray) (src size : Nat) :=
  ∀ field ∈ out, src+size ≤ field.base ∨ field.limit ≤ src

theorem exterior {out : List PEArray} {src size n u : Nat} (act : i < n)
    (clear : Outside out src size) (lo : src ≤ u) (hi : u < src+size) :
    Dense.readsByte out n i u := by
  simp only [Dense.readsByte,decide_eq_true act,Bool.true_and,Bool.or_eq_true]
  right
  apply List.all_eq_true.mpr
  intro b hb
  rw [Dense.outside,decide_eq_true_eq]
  rcases clear _ hb with h|h <;> omega

theorem covered {h : Heap} {x : Nat} {v : Nat → Nat} {n : Nat}
    (input : HoldsArray (snapshot h m) x n v) : CoveredBytes h x (8*n) := by
  intro j hj
  obtain ⟨_,bytes⟩ := input (j/8) (by omega)
  have := bytes (j%8) (by omega)
  rw [show x+8*(j/8)+j%8 = x+j by omega] at this
  cases eq : location h (x+j)
  · simp [snapshot,stored,eq] at this
  · rfl

structure Residues (a : Mode) (p : Dense.Layout) (steps : Nat) (st : Stage)
    (m : Bytes) (i : Nat) (x y q : Nat → Nat) : Prop where
  act : i < a.n
  room : Dense.Room p (a.shape steps) st a.task.op a.n
  aligned : a.origin p % 8 = 0
  input : HoldsArray (snapshot p.heap m) (a.dest p i) (32*a.L) y
  bounds : ∀ j < 32*a.L, x j < q (j/16) ∧ y j < q (j/16) ∧ 2*q (j/16) ≤ B
  table : a.mix.reload = true →
    HoldsArray (snapshot p.heap m) p.cfg (2*a.L) q ∧ p.cfg%8 = 0 ∧ p.cfg+16*a.L ≤ B ∧
    Outside (a.out p steps st) p.cfg (16*a.L)

theorem Residues.inputs (data : Residues a p steps st m i x y q) (ne : a.task ≠ .key) :
    a.mix.Inputs (a.lane p steps st body i) m (a.pointer p i) x y q := by
  have port : a.destinationPort = a.mix.port := by rw [Mode.destinationPort,ite_eq_right ne]
  have count := a.count ne
  have dst : a.dest p i = a.pointer p i+a.mix.off := by rw [Mode.dest,port]; rfl
  have bytes := data.input
  rw [← count] at bytes
  have cov : CoveredBytes p.heap (a.dest p i) (8*a.destinationPort.count) := by
    rw [port]; exact covered bytes
  have cell := Mode.slot (body := body) data.room data.act data.aligned cov
  rw [port,dst] at cell
  rw [dst] at bytes
  refine ⟨a.safe ne,cell,bytes,?_,by rw [count]; exact data.bounds⟩
  intro reload j hj
  obtain ⟨qbytes,al,fit,clear⟩ := data.table reload
  have addr : (a.lane p steps st body i).p.cfg = p.cfg := rfl
  rw [addr]
  refine ⟨qbytes _ (by omega),by simp [Nat.add_mod,al],by omega,?_⟩
  intro u lo hi
  exact exterior data.act clear (by omega) (by omega)

def Mode.output (a : Mode) (p : Dense.Layout) (i : Nat) (x y q : Nat → Nat) :=
  paint (a.dest p i) (Mix.result x y q) 0 (32*a.L)

theorem output_word (a : Mode) (p : Dense.Layout) (i : Nat) (x y q : Nat → Nat)
    (u : ByteMemory) (j b : Nat) (hj : j < 32*a.L) (hb : b < 8) :
    a.output p i x y q u (a.dest p i+8*j+b) =
      some (byteOf ((x j + y j)%q (j/16)) b) := by
  rw [Mode.output,paint,ite_eq_left (by omega),
    show (a.dest p i+8*j+b-a.dest p i)/8 = j by omega,
    show (a.dest p i+8*j+b-a.dest p i)%8 = b by omega]
  rfl

theorem setup_companion_finish
    (op : a.task = .setup ∨ a.task = .companion)
    (tmpl : Template a body) (fr : Fresh m)
    (data : Residues a p steps st m i x y q)
    (pc : f.pc = a.cut)
    (live : a.mix.Live (a.lane p steps st body i) (a.pointer p i) x q
      (regs ((a.lane p steps st body i).w m) f)) (budget : 1569 ≤ fuel) :
    ∃ u g, run ((a.lane p steps st body i).w m) fuel f = some ⟨g,u⟩ ∧
      g.pc = body.length ∧ Fresh u ∧
      stored p.heap u = a.output p i x y q (stored p.heap m) ∧
      snapshot p.heap u = a.output p i x y q (snapshot p.heap m) := by
  have ne : a.task ≠ .key := by rcases op with h|h <;> simp [h]
  have enc : a.task ≠ .enc := by rcases op with h|h <;> simp [h]
  have tail := tmpl.tail enc
  rw [Mode.lastStores,ite_eq_right ne,← pc] at tail
  have small : 7*a.mix.count < fuel := by
    rw [a.count ne,Mode.L]
    split <;> omega
  have ans := Mix.finish (tail := [(none,.exit)]) (data.inputs ne) fr live tail small
  unfold Mode.output
  rw [Mode.dest,Mode.destinationPort,ite_eq_right ne,← a.count ne]
  exact ans

theorem enc_anchor (op : a.task = .enc)
    (tmpl : Template a body) (fr : Fresh m)
    (data : Residues a p steps st m i x y q)
    (pc : f.pc = a.cut)
    (live : a.mix.Live (a.lane p steps st body i) (a.pointer p i) x q
      (regs ((a.lane p steps st body i).w m) f)) :
    let l := a.lane p steps st body i
    ∃ u, ∃ g : Replay.Frame, Fresh u ∧
      g.pc = f.pc+(a.mix.code 0 a.mix.count).length+a.mix.count ∧
      stored p.heap u = a.output p i x y q (stored p.heap m) ∧
      snapshot p.heap u = a.output p i x y q (snapshot p.heap m) ∧
      ∀ n, run (l.w m) (n+a.mix.count+(a.mix.code 0 a.mix.count).length) f = run (l.w u) n g := by
  have ne : a.task ≠ .key := by simp [op]
  have tail := tmpl.last.split
  rw [Mode.lastStores,ite_eq_right ne,← pc] at tail
  obtain ⟨u,g,fresh,pc',_,sto,snap,replay⟩ := Mix.publish (data.inputs ne) fr live tail
  unfold Mode.output
  rw [Mode.dest,Mode.destinationPort,ite_eq_right ne,← a.count ne]
  exact ⟨u,g,fresh,pc',sto,snap,replay⟩

end ExpLUT.InitPTX
