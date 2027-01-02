import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Cell
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Region
import SigabaNeoStd.GPU.PTX.Block.Width
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttOps

/-! # The interleaved gadget row

Column `j` belongs to tower `j / digits`. Every tower has a separate view
of the same output array and advances by the full CRT stride. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Subtract

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp Lachesis Lachesis.Front

def slot (s : Shape) (i : ℕ) := i/s.n*s.count*s.n+i%s.n
def column (s : Shape) (m : Modulus) (a j : ℕ) :=
  if j/s.digits = a then (s.base%m.p)^(j%s.digits)%m.p else 0

def difference (p x y : ℕ) := if x < y then x+p-y else x-y

def value (s : Shape) (m : Modulus) (a i y : ℕ) :=
  difference m.p (column s m a (i/s.n)) y

def edit (s : Shape) (m : Modulus) (a b : ℕ) (f : ℕ → ℕ) (i : ℕ) : Word.Edit :=
  ⟨6,b+8*slot s i,8,value s m a i (f i)⟩

def edits (s : Shape) (m : Modulus) (a b : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  [edit s m a b f i]

variable {s : Shape} {m : Modulus} {a b i j p x y dst : ℕ} {f : ℕ → ℕ}

theorem slot_inj (h : s.Valid) (eq : slot s i = slot s j) : i = j := by
  have e := Coordinates.split_eq (Nat.mod_lt i h.n_pos) (Nat.mod_lt j h.n_pos)
    (i:=i/s.n*s.count) (j:=j/s.n*s.count)
  rw [Nat.mul_comm s.n,Nat.mul_comm s.n] at e
  obtain ⟨u,v⟩ := e eq
  have both := Nat.eq_of_mul_eq_mul_right h.towers.1 u
  rw [← Nat.div_add_mod i s.n,both,v,Nat.div_add_mod]

theorem separate (h : s.Valid) (l : Loc) (h₁ : Word.touches (edits s m a b f i) l)
    (h₂ : Word.touches (edits s m a b f j) l) : i = j := by
  simp only [Word.touches,edits,List.mem_singleton,exists_eq_left,Word.Edit.covers,
    edit,bytes] at h₁ h₂
  obtain ⟨u,hu,rfl⟩ := h₁
  obtain ⟨v,hv,eq⟩ := h₂
  have := (Loc.heap.inj eq).2
  exact slot_inj h (by omega)

theorem column_lt (valid : m.Valid s.n) (a j : ℕ) : column s m a j < m.p := by
  have hp : 0 < m.p := by have := valid.1; omega
  unfold column
  split
  · exact Nat.mod_lt _ hp
  · exact hp

theorem difference_lt (hx : x < p) (hy : y < p) : difference p x y < p := by
  unfold difference
  split <;> omega

theorem difference_eq (hx : x < p) (hy : y < p) :
    difference p x y = (x+p-y)%p := by
  by_cases lt : x < y
  · rw [difference,ite_eq_left lt,Nat.mod_eq_of_lt (by omega)]
  rw [difference,ite_eq_right lt,show x+p-y = x-y+p by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

def subCode (p x y : ℕ) :=
  let lt := AluOp.apply (.setp .lt 64 false) [x,y]
  let d := AluOp.apply (.sub 64) [x,y]
  AluOp.apply (.add 64) [d,AluOp.apply .selp [p,0,lt]]

/-- Online sampling also accepts raw words from an arbitrary input key.
The subtraction has the same wraparound as the transform butterfly. -/
theorem subCode_word (hx : x < 2^64) (hy : y < 2^64) (p : ℕ) :
    subCode p x y = Transform.subMod64 x y p := by
  rw [← Ntt.sub64_eq hx hy p,Ntt.sub64]
  change DoubleWord.plus (DoubleWord.minus x y) (choose p 0 (ltU 64 x y)) = _
  rw [DoubleWord.plus_eq,DoubleWord.plus_eq,Nat.add_comm]

theorem subCode_eq (hp : p < 2^64) (hx : x < p) (hy : y < p) :
    subCode p x y = difference p x y := by
  rw [subCode_word (hx.trans hp) (hy.trans hp),Transform.subMod64_eq hp.le hx hy,
    difference_eq hx hy]

def addr (dst j count n r : ℕ) :=
  let l := AluOp.apply (.mulLo 64) [AluOp.apply (.and 64) [j,4294967295],count]
  ptr dst (((l*n)%2^64+r)%2^64) 3

theorem addr_eq (h : s.Valid) (hi : i < s.cells) (lt : dst+8*slot s i < 2^64) :
    addr dst (i/s.n) s.count s.n (i%s.n) = dst+8*slot s i := by
  have ht := h.towers
  have m := Nat.mul_le_mul (Cell.column_lt h hi).le (ht.2)
  have w := h.width_le
  have len : i/s.n*s.count < 2^64 := by omega
  unfold slot at lt ⊢
  rw [addr,lower32 (Cell.column_fits h hi)]
  change ptr dst ((((i/s.n*s.count)%2^64*s.n)%2^64+i%s.n)%2^64) 3 = _
  rw [Nat.mod_eq_of_lt len,Nat.mod_eq_of_lt (show i/s.n*s.count*s.n < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  exact ptr_eq lt

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Subtract
