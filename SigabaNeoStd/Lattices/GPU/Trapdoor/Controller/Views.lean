import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Matrix

/-! # Building the operand records used by the public and signed products -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


variable {s : Shape} {u : Buffers} {v : Operand} {a : Span} {k w n r c t : ℕ}

theorem degree_bound {w t : ℕ} (h : s.Valid) (hw : w ≤ 8) (ht : t ≤ 64) :
    w*s.n*t < 2^64 := (Nat.mul_le_mul (Nat.mul_le_mul hw h.n_le) ht).trans_lt (by decide)

theorem Operand.dense (hu : u.Valid) (width : v.w = 4 ∨ v.w = 8) (hn : 0 < v.n)
    (hr : 0 < v.rows) (hc : 0 < v.cols) (one : v.step = 1)
    (win : Window u v.base v.w (v.w*v.n*(v.rows*v.cols))) : v.Valid u := by
  have lim := win.less hu
  have rows : v.rows*v.stride < 2^64 := by
    rw [Operand.stride,one,Nat.mul_one,Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hc)).trans_lt lim
  have cols : v.cols*v.stride < 2^64 := by
    rw [Operand.stride,one,Nat.mul_one,Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hr)).trans_lt lim
  have small : v.stride < 2^64 := (Nat.le_mul_of_pos_left _ hr).trans_lt rows
  refine ⟨hu,width,hn,by omega,?_,?_,?_⟩
  · rw [Operand.len,one,extent_dense _ _ _ (Nat.mul_pos hr hc)]
    exact win
  · unfold Operand.row; split <;> assumption
  · unfold Operand.col; split <;> assumption

theorem Operand.publicRows (hu : u.Valid) (h : s.Valid) (ht : 0 < t ∧ t ≤ 64)
    (win : Window u a 8 (extent 8 s.n t r)) :
    (Operand.mk s.n 8 r 1 t false false a).Valid u := by
  have lim := degree_bound h (show 8 ≤ 8 from le_rfl) ht.2
  refine ⟨hu,Or.inr rfl,h.n_pos,ht.1,?_,?_,lim⟩
  · simpa only [Operand.len,Nat.mul_one] using win
  · change 1*(8*s.n*t) < _
    simpa only [Nat.one_mul] using lim

theorem reciprocal_lt (p : ℕ) : Barrett.reciprocal p < 2^(8*16) := Reciprocal.reciprocal_lt p

/-- The by-value sign and stride changes for both operands are determined
by the host's two flags. All fields of both reciprocal records are used. -/
def signed (s : Shape) (count : ℕ) (a b d : ℕ → Span) (r k c : ℕ)
    (op := Launch.Op.direct) (tr := false) (extra : Option (ℕ → Span) := none) : Multiply :=
  ⟨s.n,4,r,k,c,count,id,Launch.scratch,pack 128 [s.lower.mu,s.upper.mu],
    a,b,d,extra,1,1,op == .transpose,tr,op == .conjugate⟩

def nativePair (u : Buffers) (f : ℕ → Span) (i : ℕ) := ptr u (f i)

variable {count : ℕ} {x y d : ℕ → Span} {op : Launch.Op} {tr : Bool}
  {extra : Option (ℕ → Span)}

theorem signed_labels (s : Shape) (u : Buffers) (count : ℕ) (x y d : ℕ → Span)
    (r k c : ℕ) (op : Launch.Op) (tr : Bool) (extra : Option (ℕ → Span))
    {κ : Type} (f : Shared → κ) :
    ((signed s count x y d r k c op tr extra).batches u).map (reindex f) =
      Launch.multiply s f count (nativePair u x) (nativePair u y) (nativePair u d)
        r k c op tr (extra.map (nativePair u)) := by
  simp only [Multiply.batches,Launch.multiply,Launch.chunks,List.map_map,Function.comp_def]
  cases extra <;> rfl

theorem signed_fit (hu : s.Valid) (v : (signed s count x y d r k c op tr extra).Valid u)
    (cnt : 0 < count ∧ count ≤ 2) :
    Launch.All Shared.sizes ((signed s count x y d r k c op tr extra).batches u) := by
  have e := signed_labels s u count x y d r k c op tr extra id
  have same : reindex id = id := by funext j; rfl
  rw [same,List.map_id] at e
  rw [e]
  exact Launch.multiply_fits hu (fun _ => rfl) _ _ _ _ _ _ _ _ _ _ cnt v.rows v.inner.2 v.cols.2

theorem signed_runs (hu : s.Valid) (v : (signed s count x y d r k c op tr extra).Valid u)
    (cnt : 0 < count ∧ count ≤ 2) (B : Bank) {κ : Type}
    (f : Shared → κ) (im : κ → Artifact) (id : ∀ op, im (f op) = op.artifact) :
    Runs u im (Launch.multiply s f count (nativePair u x) (nativePair u y) (nativePair u d)
      r k c op tr (extra.map (nativePair u))) B
        ((signed s count x y d r k c op tr extra).apply u B) := by
  rw [← signed_labels]
  exact (v.runs (signed_fit hu v cnt) B).reindex f id

private theorem slice_pair {x y z p : ℕ} (e : [x,y].getD z 0 = p) (hp : p < 2^(8*16)) :
    Slice (pack 128 [x,y]) (16*z) 16 p := by
  have g := Slice.packed 16 [x,y] z
  rw [e,Nat.mod_eq_of_lt hp] at g
  exact g

theorem signed_mu (s : Shape) (z : ℕ) (hz : z < 2) :
    Slice (pack 128 [s.lower.mu,s.upper.mu]) (16*z) 16 (Barrett.reciprocal (Launch.scratch z)) := by
  refine slice_pair ?_ (reciprocal_lt _)
  have pair (f : ℕ → ℕ) (x y : ℕ) : [f x,f y].getD z 0 = f (if z = 0 then x else y) := by
    rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl <;> rfl
  unfold Modulus.mu
  exact pair Barrett.reciprocal s.lower.p s.upper.p

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
