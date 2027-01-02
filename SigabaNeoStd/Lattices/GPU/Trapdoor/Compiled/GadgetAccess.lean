import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetData

/-! # Ownership of each grid row, including padded octets -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Octet

set_option maxRecDepth 52000
set_option maxHeartbeats 6100000


namespace Plan
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}

def selected (p : Plan) (k : ℕ) (l : Loc) := k < p.s.n ∧ p.regionOf k l

def assigned (p : Plan) (k : ℕ) (u : p.Id) (l : Loc) :=
  lane u = 0 ∧ p.selected k l

def permitted (p : Plan) (k : ℕ) (u : p.Id) (l : Loc) :=
  scratch u l ∨ p.assigned k u l

def readable (p : Plan) (k : ℕ) (u : p.Id) (l : Loc) :=
  p.common l ∨ p.permitted k u l

def reads (p : Plan) (k : ℕ) := region k (p.readable k)
def area (p : Plan) (k : ℕ) (l : Loc) := p.selected k l ∨ p.workspace k l

theorem owner (ht : coeff u = k) (w : p.permitted k u l) : p.area k l :=
  w.elim (fun a => .inr ⟨u,ht,a⟩) (fun a => .inl a.2)

theorem perm_common (w : p.permitted k u l) : ¬p.common l := by
  rcases w with a|⟨_,_,_,_,a⟩
  · exact work_free (Depot.region.private a)
  exact disjoint a

theorem perm_thread (ht : coeff u = k) (hv : coeff v = k)
    (a : p.permitted k u l) (b : p.permitted k v l) : u = v := by
  rcases a with a|a <;> rcases b with b|b
  · exact Depot.whole.thread a b
  · exact False.elim (clearOfLocal b.2.2 (Depot.region.private a))
  · exact False.elim (clearOfLocal a.2.2 (Depot.region.private b))
  exact unique ht hv (a.1.trans b.1.symm)

theorem separate (h : p.Valid) (a : p.area k l) (b : p.area j l) : k = j := by
  rcases a with ⟨hk,i,hi,a⟩|a <;> rcases b with ⟨hj,r,hr,b⟩|b
  · exact (exclusive h hk hj hi hr a b).1
  · exact False.elim (clearOfLocal (p:=p) (k:=k) ⟨i,hi,a⟩ (workspace_private b))
  · exact False.elim (clearOfLocal (p:=p) (k:=j) ⟨r,hr,b⟩ (workspace_private a))
  exact work_separated a b

theorem apart_status (h : p.Valid) (a : p.area k l) : ¬p.status.owns l := by
  rcases a with ⟨hk,w⟩|a
  · exact clearOfStatus h hk w
  exact work_clear a

theorem apart_common (a : p.area k l) : ¬p.common l := by
  rcases a with ⟨_,_,_,w⟩|a
  · exact disjoint w
  exact work_free (workspace_private a)

theorem status_common (a : p.status.owns l) : ¬p.common l := by
  obtain ⟨_,_,rfl⟩ := (Word.target_owns _).mp a
  rintro (⟨_,_,e⟩|⟨_,_,e⟩|⟨_,e⟩|⟨_,e⟩) <;> cases e

theorem apart_readable (h : p.Valid) (ht : coeff u = k) (l : Loc) (a : p.status.owns l) :
    ¬p.readable k u l := by
  rintro (b|b)
  · exact status_common a b
  exact apart_status h (owner ht b) a

theorem assigned_eq (hk : k < p.blocks*8) :
    region k (p.assigned k) = p.selected k := by
  obtain ⟨t,ht,e⟩ := getLane hk (by decide : 0 < 8)
  exact funext fun _ => propext
    ⟨fun ⟨_,_,_,a⟩ => a,fun a => ⟨t,ht,e,a⟩⟩

def task (h : p.Valid) (heap : List Alloc) (d : Data) (Y : Mem)
    (hk : k < p.blocks*8) : Goal p k where
  heap := heap
  active := hk
  read := p.readable k
  own := p.permitted k
  free := by
    intro t u ht hu l w v
    rcases v with (a|a)|a
    · exact False.elim (perm_common w a)
    all_goals exact perm_thread ht hu w a
  sep := fun _ ht _ w => apart_status h (owner ht w)
  apart := fun _ ht => apart_readable h ht
  output := p.selected k
  image := Y
  cap := p.flag d
  result := p.result d

theorem access (h : p.Valid) (heap : List Alloc) (d : Data) (Y : Mem)
    (hk : k < p.s.n) (lt : k < p.blocks*8) : Access (task h heap d Y lt) := by
  refine ⟨⟨fun _ _ _ a => a.imp_right Or.inl,fun _ _ _ => Or.inl⟩,?_⟩
  exact fun j hj _ _ _ a => .inr ⟨a.1,hk,j,hj,.inl a.2⟩

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
