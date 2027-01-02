import SigabaNeoStd.GPU.PTX.Block.LaneSet
import SigabaNeoStd.GPU.PTX.Block.MaximumSequence
import SigabaNeoStd.GPU.PTX.Block.MaximumMemory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Ballot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Region

/-! # Full warps of the two 64-thread sampler kernels -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Warp64

open PtxSym PtxSym.Block PtxSym.Block.Scalar
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000


abbrev Id (n : ℕ) := Fin n × Fin 64
variable {n k i : ℕ} {P : Machine (Id n)} {t u : Id n}

def index (t : Id n) := t.1.val*64+t.2.val
def row (t : Id n) := index t / 32
def lane (t : Id n) := t.2.val % 32
def members (k : ℕ) (t : Id n) := row t = k

theorem row_lt (t : Id n) : row t < 2*n := by unfold row index; omega
theorem lane_lt (t : Id n) : lane t < 32 := Nat.mod_lt _ (by decide)

theorem unique (h : row t = row u) (eq : lane t = lane u) : t = u := by
  unfold row index at h
  unfold lane at eq
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem obtain_lane (hk : k < 2*n) (hi : i < 32) : ∃ t : Id n, members k t ∧ lane t = i := by
  refine ⟨(⟨k/2,by omega⟩,⟨k%2*32+i,by omega⟩),?_,?_⟩
  · change (k/2*64+(k%2*32+i))/32 = k; omega
  · change (k%2*32+i)%32 = i; omega

structure Geometry (P : Machine (Id n)) : Prop where
  cta : ∀ t, P.cta t = t.1.val
  tid : ∀ t, (P.env t).tid = t.2.val

theorem Geometry.lane_val (g : Geometry P) (t : Id n) : (P.env t).lane.val = lane t := by
  change (P.env t).tid%32 = _
  rw [g.tid]; rfl

theorem Geometry.cover (g : Geometry P) (hk : k < 2*n) : Cover P (members k) .warp := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨t,h,_⟩ := obtain_lane hk (by decide : 0 < 32)
    exact ⟨t,h⟩
  · intro t ht u
    unfold members row index at ht ⊢
    simp only [part,Scope.width,g.cta,g.tid,reduceCtorEq,false_or]
    omega
  · intro t ht j _
    obtain ⟨u,hu,eq⟩ := obtain_lane hk j.isLt
    exact ⟨u,hu,Fin.ext ((g.lane_val u).trans eq)⟩

variable {M N : Mem} {R W U : WriteSet} {x : State (Id n)}
  {H J : Id n → Thread → Prop} {word : Maximum.Word} {cap : ℕ} {result : Id n → ℕ}

/-- The intermediate register states form a finite set even when instructions
may return different flag values. -/
def Phase (P : Machine (Id n)) (k : ℕ) (R W : WriteSet) (x : State (Id n)) (N : Mem)
    (H : Id n → Thread → Prop) :=
  ∃ F : Id n → Thread → Prop, (∀ t, members k t → Set.Finite {s | F t s}) ∧
    (∀ t s, members k t → F t s → H t s) ∧ Choice.Run P (members k) 1 R W x N F

theorem Phase.map (p : Phase P k R W x N H)
    (f : ∀ t s, members k t → H t s → J t s) : Phase P k R W x N J := by
  obtain ⟨F,h,a,r⟩ := p
  exact ⟨F,h,fun t s ht b => f t s ht (a t s ht b),r⟩

theorem Phase.finish (p : Phase P k R W x M H)
    (sep : ∀ l, W l → ¬word.owns l)
    (tail : ∀ v : Id n → Thread, (∀ t, members k t → H t (v t)) →
      Maximum.Run P (members k) 1 word cap result R U ⟨v,M⟩ N)
    (start : ∀ l, R l → ¬W l → x.mem l = M l)
    (keep : ∀ l, W l → ¬U l → M l = N l) :
    Maximum.Run P (members k) 1 word cap result R (fun l => W l ∨ U l) x N := by
  obtain ⟨F,h,a,r⟩ := p
  exact Maximum.Run.afterChoice r h sep (fun v hv => tail v fun t ht => a t _ ht (hv t ht))
    start keep

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Warp64
