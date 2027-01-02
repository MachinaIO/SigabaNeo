import SigabaNeoStd.Lattices.GPU.Runtime.Storage
import SigabaNeoStd.Lattices.GPU.Runtime.MixedTable

namespace SigabaNeo.Lattices.GPU.Runtime.Storage
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

/-! Indexed accesses to the allocated scratch buffer. All offsets are
in 64-bit words. A slice can be contiguous or strided. -/
open Regs DoubleWord
local notation "B" => (2^64 : ℕ)
variable {a : ℕ} {p : Invocation a} {e : Env Reg Loc} {L : PtxHeapLayout a 1}
  {A M N : Mem} {R W : Loc → Prop} {o d j k n x y addr : ℕ}
  {f : ℕ → ℕ} {F : Mixed.Series}

def slot (o d k : ℕ) := o+k*d
def saved (F : Mixed.Series) (o d n : ℕ) (M : Mem) :=
  ∀ k < n, Word.At M 3 (8*slot o d k) 8 (F.digit k)
def cache (M : Mem) (o d k x : ℕ) := Word.put M 3 (8*slot o d k) 8 x

theorem saved_zero (F : Mixed.Series) (o d : ℕ) (M : Mem) : saved F o d 0 M :=
  fun _ h => (Nat.not_lt_zero _ h).elim

theorem save (old : saved F o d k M) (hd : 0 < d) (lt : F.digit k < B) :
    saved F o d (k+1) (cache M o d k (F.digit k)) := by
  intro j hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|less
  · have out := Word.stored M 3 (8*slot o d j) 8 (F.digit j)
    rw [Nat.mod_eq_of_lt lt] at out;exact out
  refine (old j less).agree ?_
  intro l h
  refine Word.frame l (fun w => ?_)
  have e : slot o d j = slot o d k := bytes.unique h w
  have := Nat.mul_lt_mul_of_pos_right less hd
  unfold slot at e;omega

theorem scratch (u : Arena p L e A) (hi : 8*k+8 ≤ p.scratch) :
    e.elems (.sp .global) 8 1 (IntOp.ptr L.scratchAddr k 3) =
      some [(List.range 8).map fun j => .heap 3 (8*k+j)] := by
  have lim := u.ok.scratch_bounds.2.1
  rw [IntOp.ptr_eq (by omega)]
  exact u.scratch _ (Nat.mul_mod_right ..) hi

theorem load (u : Arena p L e A) (hi : 8*k+8 ≤ p.scratch)
    (allow : ∀ l, bytes 3 (8*k) 8 l → R l) (v : Word.At M 3 (8*k) 8 x)
    (eq : addr = IntOp.ptr L.scratchAddr k 3) :
    Load e R M (.sp .global) 8 addr x :=
  move (v.load (scratch u hi) allow) eq

theorem store (u : Arena p L e A) (hi : 8*k+8 ≤ p.scratch)
    (allow : ∀ l, bytes 3 (8*k) 8 l → W l) (M : Mem)
    (eq : addr = IntOp.ptr L.scratchAddr k 3) (val : x = y) :
    let N := Word.put M 3 (8*k) 8 y
    Written W M N (Store e N (.sp .global) 8 addr x) := by
  rw [eq,val]
  exact Word.store M y (scratch u hi) allow

theorem readWord (u : Arena p L e A) (width : p.width = 8) (hi : k < p.count)
    (allow : ∀ l, bytes 6 (8*k) 8 l → R l) (v : Word.At M 6 (8*k) 8 x)
    (eq : addr = IntOp.ptr (L.outAddrs 0) k 3) :
    Load e R M (.sp .global) 8 addr x := by
  have lim := (u.ok.out_bounds 0).2.1
  change L.outAddrs 0+p.width*p.count < 2^48 at lim
  have view := u.dest (.inr width) hi
  rw [width] at view lim
  rw [eq,IntOp.ptr_eq (by omega)]
  exact v.load view allow

theorem writeWord (u : Arena p L e A) (width : p.width = 8) (hi : k < p.count)
    (allow : ∀ l, bytes 6 (8*k) 8 l → W l) (M : Mem)
    (eq : addr = IntOp.ptr (L.outAddrs 0) k 3) (val : x = y) :
    let N := Word.put M 6 (8*k) 8 y
    Written W M N (Store e N (.sp .global) 8 addr x) := by
  have own : ∀ l, bytes 6 (p.width*k) p.width l → W l := by rwa [width]
  have a := storeAt u (j:=3) hi width (.inr rfl) own (.inr rfl) M y
  rw [width] at a
  rw [eq,val];exact a

theorem preserve {s : ℕ} (h : Word.At M s (8*j) 8 x) (k : ℕ) (ne : j ≠ k) (y : ℕ) :
    Word.At (Word.put M s (8*k) 8 y) s (8*j) 8 x :=
  h.agree (fun l a => Word.frame l (fun b => ne (bytes.unique a b)))

theorem previous (a k : ℕ) :
    ofInt 64 (↑(plus a (scaled (k+1) 3)) + (-8:ℤ)) = IntOp.ptr a k 3 := by
  rw [Regs.ptr_eq,plus_eq,scaled_eq (by decide)]
  unfold ofInt base;omega

end SigabaNeo.Lattices.GPU.Runtime.Storage
