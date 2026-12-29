import SigabaNeoStd.Circuit.Direct.Facts

/-! Public descriptors of word arrays. Slicing and updating a region
creates a new routing function without allocating one object per wire. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Block
set_option autoImplicit false

structure Row where
  size : Nat
  width : Nat
  source : Nat → Route

def movePin (n : Nat) : Pin → Pin
  | .lit b => .lit b
  | .input i => .input (n+i)

theorem move_read (n : Nat) (a x : Bus) (p : Pin) :
    Pin.read (append n a x) (movePin n p) = Pin.read x p := by
  cases p with
  | lit => rfl
  | input => exact append_right _ _

namespace Row

def atBit (r : Row) (j i : Nat) : Pin :=
  if i < r.width then r.source j i else .lit false

def word (r : Row) (x : Bus) (j : Nat) := bits r.width (Pin.read x ∘ r.source j)

def read (r : Row) (x : Bus) := (List.range r.size).map (r.word x)

@[simp] theorem length (r : Row) (x : Bus) : (r.read x).length = r.size := by simp [read]

theorem word_lt (r : Row) (x : Bus) (j : Nat) : r.word x j < 2^r.width := bits_lt _ _

theorem bit (r : Row) (x : Bus) (j i : Nat) :
    Pin.read x (r.atBit j i) = (r.word x j).testBit i := by
  by_cases hi : i < r.width
  · exact (congrArg (Pin.read x) (ite_eq_left hi)).trans (bits_at (Pin.read x ∘ r.source j) hi).symm
  · rw [atBit,ite_eq_right hi,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (r.word_lt x j)
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))]
    rfl

theorem get (r : Row) (x : Bus) {j : Nat} (hj : j < r.size) :
    (r.read x).getD j 0 = r.word x j := by simp [read,List.getD,hj]

theorem ext_read {r : Row} {x : Bus} {l : List Nat} (hl : l.length = r.size)
    (h : ∀ j < r.size, r.word x j = l.getD j 0) : r.read x = l := by
  apply List.ext_getElem (by rw [length,hl])
  intro j hj hk
  have e := h j (by omega)
  simpa [read,List.getD,hk] using e

def zero (n : Nat) : Row := ⟨n,0,fun _ => literal 0⟩
def shift (r : Row) (n : Nat) : Row :=
  ⟨r.size,r.width,fun j i => movePin n (r.source j i)⟩
def slice (r : Row) (start count : Nat) : Row :=
  ⟨count,r.width,fun i => r.source (start+i)⟩
def join (a b : Row) : Row :=
  ⟨a.size+b.size,max a.width b.width,append a.size a.atBit b.atBit⟩
def patch (a : Row) (j : Nat) (b : Row) :=
  ((a.slice 0 j).join b).join (a.slice (j+b.size) (a.size-(j+b.size)))

@[simp] theorem read_zero (n : Nat) (x : Bus) :
    (zero n).read x = List.replicate n 0 := by
  apply ext_read (by simp [zero])
  intro j hj
  simp [word,bits,zero,List.getD,show j<n from hj]

@[simp] theorem read_shift (r : Row) (n : Nat) (a x : Bus) :
    (r.shift n).read (append n a x) = r.read x := by
  have he (j : Nat) : (r.shift n).word (append n a x) j = r.word x j := by
    unfold word
    apply bits_eq
    intro i _
    exact move_read n a x (r.source j i)
  simp only [read,funext he]
  rfl

theorem read_slice (r : Row) (x : Bus) (i n : Nat) (h : i+n ≤ r.size) :
    (r.slice i n).read x = ((r.read x).drop i).take n := by
  apply ext_read (by simp [slice];omega)
  intro j hj
  change j < n at hj
  simp [List.getD,hj,read,slice,word,show i+j<r.size by omega]

theorem read_join (a b : Row) (x : Bus) :
    (a.join b).read x = a.read x ++ b.read x := by
  apply ext_read (by simp [join])
  intro j hj
  change j < a.size+b.size at hj
  by_cases h : j<a.size
  · rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using h),
      ← List.getD_eq_getElem?_getD,get _ _ h]
    apply bits_nat (Nat.lt_of_lt_of_le (a.word_lt x j)
      (Nat.pow_le_pow_right (by decide) (le_max_left a.width b.width)))
    intro i _
    simp only [Function.comp_apply,join,append_left h,bit]
  · have ht : j-a.size < b.size := by omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp;omega),
      length,← List.getD_eq_getElem?_getD,get _ _ ht]
    apply bits_nat (Nat.lt_of_lt_of_le (b.word_lt x (j-a.size))
      (Nat.pow_le_pow_right (by decide) (le_max_right a.width b.width)))
    intro i _
    simp only [Function.comp_apply,join,append,ite_eq_right h,bit]

theorem read_patch (a b : Row) (x : Bus) (i : Nat) (h : i+b.size ≤ a.size) :
    (a.patch i b).read x =
      (a.read x).take i ++ b.read x ++ (a.read x).drop (i+b.size) := by
  rw [patch,read_join,read_join,read_slice _ _ _ _ (by omega),List.drop_zero,
    read_slice _ _ _ _ (by omega),List.take_of_length_le
      (by simp : ((a.read x).drop (i+b.size)).length ≤ a.size - (i+b.size))]

def fits (r : Row) (w : Nat) : Block :=
  if r.width ≤ w then constant 1 else
    seq (batch r.size 1 (fun j => append r.width (r.source j) (literal (2^w))) (lt r.width))
      (all r.size)

theorem fits_ok (r : Row) (x : Bus) (w : Nat) :
    (r.fits w).run x 0 = ((r.read x).all fun v => v < 2^w) := by
  apply Bool.eq_iff_iff.mpr
  have e : ((r.read x).all fun v => v < 2^w) = true ↔ ∀ j < r.size, r.word x j < 2^w := by
    simp [read]
  rw [e,fits]
  split
  · rename_i h
    exact iff_of_true rfl fun j _ => Nat.lt_of_lt_of_le (r.word_lt x j)
      (Nat.pow_le_pow_right (by decide) h)
  rename_i h
  rw [seq_run,all_iff]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [batch_one _ _ _ hj,lt_bit _ (r.word_lt x j)
    (by exact Nat.pow_lt_pow_right (by decide : 1 < 2) (show w < r.width by omega)),
    decide_eq_true_eq]
  · intro i hi
    simp only [Function.comp_apply,append_left hi]
    exact (bits_at (Pin.read x ∘ r.source j) hi).symm
  · intro i _
    simp only [Function.comp_apply,append_right,literal,Pin.read]

def pack (r : Row) (w : Nat) : Route := fun i => r.atBit (i/w) (i%w)

theorem pack_at (r : Row) (x : Bus) (w i : Nat) (hi : i < r.size*w) :
    Pin.read x (r.pack w i) = values w (r.read x) i := by
  have hw : 0<w := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hi
  rw [pack,bit,values,get _ _ ((Nat.div_lt_iff_lt_mul hw).mpr hi)]

end Row
end SigabaNeo.Circuit.Direct.Compiler
