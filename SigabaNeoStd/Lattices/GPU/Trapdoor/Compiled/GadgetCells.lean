import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetAreas
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetNext

/-! # Strided destination cells and exclusive writes by the leader -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plan Octet

set_option maxRecDepth 65536
set_option maxHeartbeats 6300000

variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


namespace Plan

def made (p : Plan) (k j : ℕ) (t : p.Id) (l : Loc) := lane t = 0 ∧ p.column k j l
def put (p : Plan) (M : Mem) (k j x : ℕ) := Word.put M 6 (8*p.index k j) 8 x
def valueAt (p : Plan) (M : Mem) (k j x : ℕ) := Word.At M 6 (8*p.index k j) 8 x
def blockAt (p : Plan) (M : Mem) (k : ℕ) (v : ℕ → ℕ) :=
  ∀ j < p.digits, p.valueAt M k j (v j)

theorem cell_step (p : Plan) (k j : ℕ) : p.cell k j = p.cell k 0 + j*p.s.n := by
  rw [cell,cell,Nat.add_zero,Nat.add_mul,Nat.add_right_comm]

theorem index_step (p : Plan) (k j : ℕ) : p.index k j = p.index k 0 + j*p.s.n := by
  rw [Plan.index,Plan.index,Nat.add_zero,← Nat.add_assoc,Nat.add_mul,Nat.add_right_comm]

theorem adjacent {r : ℕ} (hk : k < p.s.n) (hr : r < p.s.n)
    (ha : p.column k i l) (hb : p.column r j l) : k = r ∧ i = j := by
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,e⟩ := hb
  have z := (Loc.heap.inj e).2
  have v : p.index k i = p.index r j := by omega
  unfold Plan.index at v
  have split := Coordinates.split_eq hk hr (i:=p.s.m+(p.first+i)) (j:=p.s.m+(p.first+j))
  rw [Nat.mul_comm p.s.n,Nat.mul_comm p.s.n] at split
  obtain ⟨h,e⟩ := split v
  exact ⟨e,by omega⟩

theorem stored (p : Plan) (hx : x < 2^64) (M : Mem) (k j : ℕ) :
    p.valueAt (p.put M k j x) k j x := ⟨hx,fun _ => Word.hit _ _ _ _ _⟩

theorem apart (h : p.column k j l) : ¬p.common l := by
  obtain ⟨i,_,rfl⟩ := h
  rintro (⟨_,_,e⟩|⟨_,_,e⟩|⟨_,e⟩|⟨_,e⟩) <;> cases e

theorem other (a : p.column k i l) (w : p.workspace j l) : False := by
  obtain ⟨_,_,e⟩ := a
  exact (workspace_private w).alloc _ _ e

theorem write (f : Source p heap tape M) (u : p.Id) (hk : k < p.s.n) (hj : j < p.digits)
    (eq : y = p.addr.out+8*p.index k j) (v : p.valueAt N k j x) :
    Store ((p.prog heap).env u) N (.sp .global) 8 (disp y) x (p.column k j) := by
  have ht := (f.valid.tile hk hj).2
  rw [eq,disp_eq (f.regions.output.lt f.placed (by decide) ht)]
  have loc := f.regions.output.locate f.adm ordinary u.1 u.2 (by decide) ht
  rw [Nat.zero_add] at loc
  exact Word.At.store v loc

theorem destination (f : Source p heap tape M) (hk : k < p.s.n) (hj : j < p.digits)
    (e : y = j) :
    (p.dest k+((((y*p.s.n)%2^64) <<< 3)%2^64))%2^64 = p.addr.out+8*p.index k j := by
  have l := f.regions.output.lt f.placed (by decide) (f.valid.tile hk hj).2
  rw [index_step] at l ⊢
  rw [e,Plan.dest,Nat.mod_eq_of_lt (show j*p.s.n < 2^64 by omega),
    Nat.shiftLeft_eq,Nat.mod_eq_of_lt (show j*p.s.n*2^3 < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem put_change {g : Goal p k}
    (own : ∀ t, coeff t = k → ∀ l, p.made k j t l → g.own t l)
    (M : Mem) (x : ℕ) : Change g M (p.put M k j x) (p.made k j) := by
  obtain ⟨t,ht,first⟩ := getLane g.active (by decide : 0 < 8)
  exact ⟨own,fun l miss => Word.frame l (fun w => miss ⟨t,ht,first,w⟩)⟩

end Plan

theorem Source.stored (f : Source p heap tape M) (k j x : ℕ) :
    Source p heap tape (p.put M k j x) :=
  f.update fun l h => Word.frame l (fun w => Plan.apart w h)

namespace Stage

def Recorded (b : Stage p) (M : Mem) (f : ℕ → ℕ) :=
  ∀ j < p.digits, written p b.i j → p.valueAt M b.row j (f j)

variable {v : ℕ → ℕ}

theorem Recorded.kept (h : b.Recorded M v)
    (eq : ∀ l, ¬p.workspace b.row l → M l = N l) : b.Recorded N v := by
  intro j hj hw
  exact Word.At.agree (h j hj hw) (fun l m => eq l (Plan.other m))

theorem Recorded.same (h : b.Recorded M v) (bnd : b.Valid) (e : b.i = p.extras) (x : ℕ) :
    (b.next x).Recorded M (b.save x v) := by
  intro j hj w
  rw [next_i,bnd.written_iff hj] at w
  rw [next_row,save,ite_eq_left e]
  exact h j hj (w.resolve_right (fun o => o.1 e))

theorem Recorded.put (h : b.Recorded M v) (bnd : b.Valid) (e : b.i ≠ p.extras)
    (hx : x < 2^64) :
    (b.next x).Recorded (p.put M b.row b.place x) (b.save x v) := by
  intro j hj w
  rw [next_i,bnd.written_iff hj] at w
  rw [next_row,save,ite_eq_right e]
  by_cases atSlot : j = b.place
  · rw [atSlot,Function.update_self]
    exact p.stored hx M _ _
  rw [Function.update_of_ne atSlot]
  exact Word.At.put_of (h j hj (w.resolve_right fun a => atSlot a.2))
    fun _ c m => atSlot (Plan.adjacent bnd.row bnd.row c m).2

end Stage

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
