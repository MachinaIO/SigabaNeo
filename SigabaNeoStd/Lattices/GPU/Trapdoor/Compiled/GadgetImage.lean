import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetData

/-! # Exact updates to the proposal column and correction planes -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Octet

set_option maxRecDepth 53000
set_option maxHeartbeats 7200000


namespace Plan
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}

variable {d : Data} {e u' : Word.Edit}

def valueEdit (p : Plan) (d : Data) (k j : ℕ) : Word.Edit :=
  ⟨6,8*p.index k j,8,p.value d k j⟩
def planeEdit (p : Plan) (d : Data) (k j b : ℕ) : Word.Edit :=
  ⟨3,p.right b+4*p.cell k j,4,Signed.residue (primeAt b) (p.digitsOf d k j)⟩
def updates (p : Plan) (d : Data) (k j : ℕ) :=
  p.valueEdit d k j :: (List.range p.s.corrections).map (p.planeEdit d k j)
def edits (p : Plan) (d : Data) (i : ℕ) := p.updates d (i%p.s.n) (i/p.s.n)
def image (p : Plan) (d : Data) (M : Mem) :=
  Word.put (Word.scatter M (p.digits*p.s.n) (p.edits d)) 6 p.s.outStatus 4 (p.flag d)

theorem statusAt (a : Input p heap d) (M : Mem) :
    Word.At (p.image d M) 6 p.s.outStatus 4 (p.flag d) :=
  ⟨flag_lt a,fun _ => Word.hit _ _ _ _ _⟩

theorem edit_cases (m : e ∈ p.updates d k j) :
    e = p.valueEdit d k j ∨ ∃ b < p.s.corrections, p.planeEdit d k j b = e := by
  simpa only [updates,List.mem_cons,List.mem_map,List.mem_range] using m

theorem edit_covers (m : e ∈ p.updates d k j) (a : e.covers l) : p.writes k j l := by
  rcases edit_cases m with rfl|⟨b,hb,rfl⟩
  · exact .inl a
  exact .inr ⟨b,hb,a⟩

theorem edit_lt (m : e ∈ p.updates d k j) : e.val < 2^(8*e.width) := by
  rcases edit_cases m with rfl|⟨b,hb,rfl⟩
  · exact Nat.mod_lt _ (by decide : 0 < 2^64)
  have small : 0 < primeAt b ∧ primeAt b < 2^32 := by
    unfold primeAt Plane.prime
    split <;> decide
  change Signed.residue (primeAt b) (p.digitsOf d k j) < 2^32
  have := Nat.mod_lt (Signed.magnitude (p.digitsOf d k j)) small.1
  simp only [Signed.residue]
  split <;> omega

theorem edit_unique (h : p.Valid) (hk : k < p.s.n) (hj : j < p.digits)
    (m : e ∈ p.updates d k j) (n : u' ∈ p.updates d k j)
    (a : e.covers l) (b : u'.covers l) : e = u' := by
  rcases edit_cases m with rfl|⟨v,_,rfl⟩ <;> rcases edit_cases n with rfl|⟨w,_,rfl⟩
  · rfl
  · exact False.elim (different (p:=p) (k:=k) (r:=k) (i:=j) (j:=j) (d:=w) a b)
  · exact False.elim (different (p:=p) (k:=k) (r:=k) (i:=j) (j:=j) (d:=v) b a)
  have eq := pairwise (b':=v) (d:=w) h hk hk hj hj a b
  rw [eq.2.2]

theorem edit_at (h : p.Valid) (hk : k < p.s.n) (hj : j < p.digits)
    (m : e ∈ p.updates d k j) (M : Mem) :
    Word.At (p.image d M) e.slot e.start e.width e.val := by
  have lt : p.s.n*j+k < p.digits*p.s.n := by
    have := Nat.mul_le_mul_left p.s.n hj
    rw [Nat.mul_succ,Nat.mul_comm p.s.n p.digits] at this
    omega
  have mem : e ∈ p.edits d (p.s.n*j+k) := by
    rw [edits,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hk,Nat.mul_add_div h.shape.n_pos,
      Nat.div_eq_of_lt hk,Nat.add_zero]
    exact m
  refine Word.At.put_of (Word.scatter_at lt mem (edit_lt m) ?_) ?_
  · intro i hi u' n l a b
    have r := Nat.mod_lt i h.shape.n_pos
    have t := (Nat.div_lt_iff_lt_mul h.shape.n_pos).mpr hi
    obtain ⟨rfl,rfl⟩ := exclusive h hk r hj t (edit_covers m a) (edit_covers n b)
    exact ⟨Nat.div_add_mod _ _,edit_unique h r t m n a b⟩
  · exact fun _ a b => clearOfStatus h hk ⟨j,hj,edit_covers m a⟩ ((Word.target_owns _).mpr b)

theorem output (h : p.Valid) (hk : k < p.s.n) (d : Data) (M : Mem) :
    p.published (p.image d M) k (p.digitsOf d k) d.proposal := by
  intro j hj
  refine ⟨edit_at h hk hj (d:=d) (e:=p.valueEdit d k j) (List.mem_cons_self ..) M,?_⟩
  intro b hb
  have m : p.planeEdit d k j b ∈ p.updates d k j :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b,List.mem_range.mpr hb,rfl⟩)
  exact edit_at h hk hj m M

theorem preserved (h : p.Valid) (l : Loc) (no : ∀ k < p.s.n, ¬p.regionOf k l)
    (sep : ¬p.status.owns l) : p.image d M l = M l := by
  unfold image
  rw [← Word.frame _ (fun e => sep ((Word.target_owns _).mpr e))]
  apply Word.scatter_miss
  rintro i hi ⟨u,m,c⟩
  exact no _ (Nat.mod_lt i h.shape.n_pos)
    ⟨_,(Nat.div_lt_iff_lt_mul h.shape.n_pos).mpr hi,edit_covers m c⟩

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
