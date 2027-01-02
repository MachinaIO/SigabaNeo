import SigabaNeoStd.Lattices.GPU.Runtime.DecomposeRead
import SigabaNeoStd.Lattices.GPU.Runtime.DecomposeStore
import SigabaNeoStd.Lattices.GPU.Runtime.Traverse

namespace SigabaNeo.Lattices.GPU.Runtime.Decompose
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7200000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {d k j z : ℕ}

/-! The inner loop writes all destination towers of one digit. On its
last iteration the outer loop advances to the next digit or job. -/

abbrev owns (h : Valid v) (i : ℕ) :=
  (Jobs.gather (p:=v.call) v.owner h.owner).owns i

abbrev state (h : Valid v) (A M : Mem) (R : Loc → Prop) (i j k : ℕ) :=
  Emitted v.call v.value A M R (owns h i) (written v i j k)

theorem emit (h : Valid v) (d : Device v.call P L code) (hi : i < v.work) (hj : j < v.digits)
    (own : ∀ l, owns h i l → W l) {N : Mem} (s : state h P.init M R i j 0 N) :
    ∃ U, Through P t R W N (v.emit L i j) U (v.between L i j) ∧
      state h P.init M R i (j+1) 0 U := by
  have f := (h.range i).1
  have beginAt : Through P t R W N (v.emit L i j) N (settled v L i j (v.first i)) := by
    rw [settled,ite_eq_left f];exact startWrite h d hi j
  suffices ∃ U, Through P t R W N (settled v L i j (v.first i)) U (settled v L i j (v.stop i)) ∧
      state h P.init M R i j (v.stop i) U by
    obtain ⟨U,run,endAt⟩ := this
    rw [show settled v L i j (v.stop i) = v.between L i j from ite_eq_right (Nat.lt_irrefl _)] at run
    exact ⟨U,beginAt.chain run,endAt.shrink (next h i j)⟩
  refine loopMemory (settled v L i j) (state h P.init M R i j) f.le
    (s.shrink (first h i j)) ?_
  intro k low high A a
  have bound := h.dst hi hj (high.trans_le (h.range i).2)
  have allow : ∀ l, bytes 6 (v.width*v.dst i j k) v.width l → owns h i l :=
    fun _ w => ⟨_,bound,h.recover i hj low high,w⟩
  refine ⟨output v i j k A,?_,a.put bound allow ?_ (step h i j k)⟩
  · rw [settled,ite_eq_left high]
    exact write h d hi hj high a.access (fun l w => own l (allow l w))
  · change v.result i j k % _ = v.value (v.dst i j k) % _
    rw [value_eq h i hj low high];rfl

def head (v : Input) (L : PtxHeapLayout 1 1) (i j : ℕ) :=
  if j < v.digits then v.digitAt L i j else point 254 (v.regs L i)

theorem nextDigit (h : Valid v) (d : Device v.call P L code) (i : ℕ) (hj : j < v.digits) :
    Through P t R W M (v.between L i j) M (head v L i (j+1)) := by
  have b := Nat.lt_of_le_of_lt hj h.fields.2.1
  have cmp : IntOp.taken (IntOp.ltU 64 (plus j 1) v.digits) = decide (j+1 < v.digits) := by
    rw [inc b,IntOp.lt_branch b h.fields.2.1]
  rw [head];split
  · rename_i yes
    have take := congrArg some (cmp.trans (decide_eq_true yes))
    refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
    exact path%[2,take,rfl,rfl,rfl,congrArg some (inc b),kept% 32]
  · rename_i no
    have take := congrArg some (cmp.trans (decide_eq_false no))
    refine through (path:=.block 2 [] (.branch false .stop)) (d.code t) ?_
    exact path%[2,take,rfl,rfl,kept% 25]

theorem body (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (r : Accesses P.init M R) (own : ∀ l, owns h i l → W l) :
    ∃ N, Through P t R W M ((v.cycle L).body i) N ((v.cycle L).test v.call (plus i v.call.step)) ∧
      Emitted v.call v.value P.init M R (owns h i) (fun k => k < v.count ∧ v.owner k = i) N := by
  have start : Through P t R W M ((v.cycle L).body i) M (head v L i 0) := by
    rw [head,ite_eq_left h.digits]
    exact (read h d hi r).chain ((center h d i r).chain ((round h d i).chain (startDigits h d hi)))
  suffices ∃ N, Through P t R W M (head v L i 0) N (head v L i v.digits) ∧
      state h P.init M R i v.digits 0 N by
    obtain ⟨N,run,done⟩ := this
    refine ⟨N,(start.chain run).chain ?_,done.shrink (fun k a => ⟨a.1,a.2,.inl (h.digit k)⟩)⟩
    rw [head,ite_eq_right (Nat.lt_irrefl _)]
    refine through (path:=.block 2 [] .stop) (d.code t) ?_
    exact path%[2,rfl,rfl,kept% 26]
  refine loopMemory (head v L i) (fun j => state h P.init M R i j 0) (Nat.zero_le _)
    (Emitted.empty r (fun _ => by simp [written])) ?_
  intro j _ hj A a
  obtain ⟨N,run,s⟩ := emit h d hi hj own a (t:=t)
  rw [head,ite_eq_left hj]
  exact ⟨N,(digit h d hi hj).chain (run.chain (nextDigit h d i hj)),s⟩

theorem correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    v.call.Correct gadgetDecomposeArt v.value := by
  refine Invocation.certify (ntt:=false) gadgetDecompose_ptx_decoded
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl h.pos fits ?_
  intro P L d
  exact Cycle.gather d rfl (valid v L) h.pos h.limit h.owner
    (fun _ _ _ => boot h d) (fun _ _ hi _ _ _ => body h d hi)

end SigabaNeo.Lattices.GPU.Runtime.Decompose
