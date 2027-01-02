import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionNext
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionPartialSum

/-! # Reading partial sums at runtime tile and workspace offsets -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 32768
set_option maxHeartbeats 6800000


def address (s : Shape) (a j k : ℕ) :=
  let d := ((s.tiles*extend j%2^64+k)%2^64+s.stride*s.n%2^64)%2^64
  ((d <<< 4)%2^64+a)%2^64

def ptrHi (a : ℕ) := ofInt 64 ((a:ℤ)+8)

structure Fetch (s : Shape) (a j : ℕ) (f : ℕ → ℤ) (e : Env Reg Loc) (R : WriteSet) (M : Mem) : Prop where
  tiles : Load e R M (.sp .param) 8 262224 s.tiles
  n : Load e R M (.sp .param) 4 262148 s.n
  stride : Load e R M (.sp .param) 8 262216 s.stride
  work : Load e R M (.sp .param) 8 1048576 a
  pair : ∀ k < s.tiles,
    Load e R M .generic 8 (disp (address s a j k)) (lo (f k)) ∧
    Load e R M .generic 8 (ptrHi (address s a j k)) (hi (f k))

def Mode.fetch (m : Mode) (s : Shape) (a n i j x k : ℕ) (y : ℤ) :=
  point (m.atSite 84 69)
    ((m.atSite 73 47,lo y)::(m.atSite 75 49,hi y)::(m.atSite 81 55,k)::
     (m.atSite 72 46,s.tiles)::(m.atSite 78 52,s.stride*s.n%2^64)::
     (m.atSite 80 54,s.tiles*extend j%2^64)::m.fields a n j x i)

def Mode.loaded (m : Mode) (a n i j x : ℕ) (y : ℤ) :=
  point m.partials.pc
    ((m.atSite 73 47,lo y)::(m.atSite 75 49,hi y)::m.fields a n j x i)

variable {s : Shape} {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M : Mem}
  {m : Mode} {a n j i x k : ℕ} {y : ℤ} {f : ℕ → ℤ}

theorem startTest (h : s.Valid) (hi : i < 256) :
    IntOp.taken (bit (Cmp.le.on 64 false s.tiles i)) = decide (s.tiles ≤ i) := by
  rw [taken_bit]
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,
    Nat.mod_eq_of_lt (show s.tiles < 2^64 by have := h.tiles_range;omega),
    Nat.mod_eq_of_lt (show i < 2^64 by omega),Int.ofNat_le]

theorem beginRead (hc : (P.env t).code = m.code)
    (h : s.Valid) (b : Fetch s a j f (P.env t) R M) (hi : i < 256) (n x : ℕ) :
    Through P t R blank M (m.loop a n j x i) M
      (if s.tiles ≤ i then m.loaded a n i j x 0 else m.fetch s a n i j x i 0) := by
  have test := startTest h hi
  split
  next inactive =>
    rw [decide_eq_true inactive] at test
    cases m <;>
      refine through (path:=.block 4 [.load s.tiles] (.branch true .stop)) hc ?_
    · exact path%[b.tiles,3,congrArg some test,rfl,rfl,kept% 25]
    · exact path%[b.tiles,3,congrArg some test,rfl,rfl,kept% 30]
  next live =>
    rw [decide_eq_false live] at test
    cases m
    · refine through (path:=.block 4 [.load s.tiles] (.branch false
        (.block 7 [.load s.n,.load s.stride] .stop))) hc ?_
      exact path%[b.tiles,3,congrArg some test,b.n,1,b.stride,4,rfl,rfl,kept% 29]
    · refine through (path:=.block 4 [.load s.tiles] (.branch false
        (.block 7 [.load s.stride,.load s.n] .stop))) hc ?_
      exact path%[b.tiles,3,congrArg some test,b.stride,1,b.n,4,rfl,rfl,kept% 34]

theorem readOne (hc : (P.env t).code = m.code)
    (h : s.Valid) (b : Fetch s a j f (P.env t) R M)
    (hk : k < s.tiles) (n i x : ℕ) (y : ℤ) :
    Through P t R blank M (m.fetch s a n i j x k y) M
      (if k+256 < s.tiles then m.fetch s a n i j x (k+256) (y+f k)
       else m.loaded a n i j x (y+f k)) := by
  obtain ⟨l,r⟩ := b.pair k hk
  have inc : (k+256)%2^64 = k+256 := Nat.mod_eq_of_lt (by have := h.tiles_range;omega)
  have test : IntOp.taken (ltU 64 ((k+256)%2^64) s.tiles) = decide (k+256 < s.tiles) := by
    have := h.tiles_range
    rw [inc,lt_branch (by omega) (by omega)]
  have low := addLo (f k) y
  have high := addHi (f k) y
  split
  next more =>
    rw [decide_eq_true more] at test
    cases m
    · refine through (path:=.block 20 [.load a,.load (lo (f k)),.load (hi (f k))]
        (.branch true .stop)) hc ?_
      exact path%[b.work,4,l,r,13,congrArg some test,rfl,rfl,congrArg some low,
        congrArg some high,congrArg some inc,kept% 26]
    · refine through (path:=.block 19 [.load (lo (f k)),.load (hi (f k))]
        (.branch true .stop)) hc ?_
      exact path%[4,l,r,13,congrArg some test,rfl,rfl,congrArg some low,
        congrArg some high,congrArg some inc,kept% 31]
  next last =>
    rw [decide_eq_false last] at test
    cases m
    · refine through (path:=.block 20 [.load a,.load (lo (f k)),.load (hi (f k))]
        (.branch false .stop)) hc ?_
      exact path%[b.work,4,l,r,13,congrArg some test,rfl,rfl,congrArg some low,
        congrArg some high,kept% 23]
    · refine through (path:=.block 19 [.load (lo (f k)),.load (hi (f k))]
        (.branch false .stop)) hc ?_
      exact path%[4,l,r,13,congrArg some test,rfl,rfl,congrArg some low,
        congrArg some high,kept% 28]


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
