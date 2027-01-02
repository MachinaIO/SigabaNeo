import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetExit
import SigabaNeoStd.GPU.PTX.Block.Reported
import SigabaNeoStd.GPU.PTX.Block.Assembly

/-! # Logical inputs, outputs and reports of one tower -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plan Octet

set_option maxRecDepth 49000
set_option maxHeartbeats 6900000


structure Data where
  target : ℕ → ℕ
  ap : ℕ → ℕ
  proposal : ℕ → ℕ
  tape : WordTape
  flag : ℕ
  seed : ℕ

structure Input (p : Plan) (heap : List Alloc) (d : Data) : Prop where
  source : Source p heap d.tape (p.prog heap).init
  target : ArrayAt (p.prog heap).init 8 0 8 (p.s.count*p.s.n) d.target
  ap : ArrayAt (p.prog heap).init 3 p.s.ap 8 (p.s.count*p.s.n) d.ap
  proposal : ArrayAt (p.prog heap).init 3 0 8 p.s.coords d.proposal
  flag : Word.At (p.prog heap).init 3 p.s.drawStatus 4 d.flag
  seed : Word.At (p.prog heap).init 6 p.s.outStatus 4 d.seed

namespace Plan
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}

variable {d : Data}

def row (p : Plan) (d : Data) (k : ℕ) :=
  p.outcome d.tape k (d.target (p.slot k)) (d.ap (p.slot k)) d.flag
def digitsOf (p : Plan) (d : Data) (k : ℕ) := (p.row d k).getD (fun _ => 0)
def value (p : Plan) (d : Data) (k j : ℕ) :=
  (d.proposal (p.index k j) + p.digitsOf d k j)%2^64
def code (p : Plan) (d : Data) (k : ℕ) :=
  if (p.row d k).isSome then 0 else p.error (d.target (p.slot k)) d.flag
def result (p : Plan) (d : Data) (t : p.Id) :=
  if coeff t < p.s.n ∧ lane t = 0 then p.code d (coeff t) else 0
def flag (p : Plan) (d : Data) := Word.worst d.seed p.s.n (p.code d)

theorem report_le (p : Plan) (d : Data) (t : p.Id) : p.result d t ≤ p.flag d := by
  unfold result
  split
  · rename_i h
    exact (Finset.le_sup (f:=p.code d) (Finset.mem_range.mpr h.1)).trans (le_max_right ..)
  exact Nat.zero_le _

theorem code_lt (p : Plan) (h : d.flag < 2^32) (k : ℕ) : p.code d k < 2^32 := by
  unfold code
  split
  · decide
  exact p.error_lt _ h

theorem flag_lt (a : Input p heap d) : p.flag d < 2^32 :=
  Word.worst_lt a.source.valid.shape.n_pos a.seed.1 (fun k _ => p.code_lt a.flag.1 k)

theorem exact_max (h : p.Valid) (d : Data) : ∃ t, max d.seed (p.result d t) = p.flag d := by
  obtain ⟨k,hk,e⟩ := Finset.exists_mem_eq_sup (Finset.range p.s.n)
    ⟨0,Finset.mem_range.mpr h.shape.n_pos⟩ (p.code d)
  have lt := Finset.mem_range.mp hk
  obtain ⟨t,ht,eq⟩ := getLane (lt.trans_le (capacity h).1) (by decide : 0 < 8)
  refine ⟨t,?_⟩
  unfold members at ht
  simp only [flag,Word.worst,result,ht,eq,lt,and_self,ite_true,e]

theorem row_some {w : ℕ → ℕ} (ok : p.row d k = some w) :
    ¬p.prime ≤ d.target (p.slot k) := by
  intro bad
  rw [row,outcome,ite_eq_left bad] at ok
  contradiction

theorem failed_site (p : Plan) (k x : ℕ) :
    p.finalSite k x none = p.failedAt k x := by
  by_cases bad : p.prime ≤ x
  · funext i;rw [finalSite,ite_eq_left bad,failedAt,decide_eq_true bad];rfl
  funext i;rw [finalSite,ite_eq_right bad,failedAt,decide_eq_false bad];rfl

theorem leaderExit (a : Input p heap d) (hk : k < p.s.n) (hu : coeff u = k)
    (lead : lane u = 0) (same : p.stable (p.prog heap).init M)
    (read : ∀ l, p.reading k l → R l) (free : ∀ l, p.status.owns l → ¬R l)
    (out : p.published N k (p.digitsOf d k) d.proposal)
    (data : p.resultAt M k (p.row d k))
    (hs : Live s (p.finalSite k (d.target (p.slot k)) (p.row d k) 0)) :
    Maximum.Run (p.prog heap) (· = u) 0 p.status (p.flag d) (p.result d) R (p.regionOf k)
      ⟨fun _ => s,M⟩ N := by
  have f := a.source.update same
  have prop : ArrayAt M 3 0 8 p.s.coords d.proposal := by
    intro i hi
    apply (a.proposal i hi).agree
    rintro _ ⟨r,hr,rfl⟩
    have le : 8*p.s.coords ≤ p.s.v := by unfold Shape.v;omega
    exact same _ (.inr (.inl ⟨8*i+r,by unfold drawBytes drawStatus;omega,by simp⟩))
  have value : p.result d u = p.code d k := by
    rw [result,hu,ite_eq_left ⟨hk,lead⟩]
  unfold digitsOf at out
  cases eq : p.row d k with
  | none =>
    have b : Word.At M 3 p.s.drawStatus 4 d.flag := by
      apply a.flag.agree
      rintro _ ⟨j,hj,rfl⟩
      exact same _ (.inr (.inl ⟨p.s.drawStatus+j,by unfold drawBytes;omega,by simp⟩))
    rw [eq,failed_site] at hs
    rw [eq] at out
    rw [code,eq] at value
    exact failedExit f hk u b prop out hs value (p.report_le d u) read free
  | some w =>
    have bad := row_some eq
    rw [eq,finalSite,ite_eq_right bad] at hs
    rw [eq] at out
    rw [code,eq] at value
    exact successfulExit f hk u prop (data w eq) out hs value read

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
