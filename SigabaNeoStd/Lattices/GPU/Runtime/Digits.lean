import SigabaNeoStd.Lattices.GPU.Runtime.Arrays

/-! Positional encoding used at the boundary between arbitrary-precision
coefficients and physical words. There is always at least one limb, even
for a zero-bit port. -/

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX SigabaNeo.Fixed PtxSym
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

namespace Digits

def width (bits w : ℕ) := (bits-1)/w+1

theorem positive (bits w : ℕ) : 0 < width bits w := Nat.succ_pos _

theorem enough {w : ℕ} (bits : ℕ) (hw : 0 < w) :
    2^bits ≤ (2^w)^width bits w := by
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [width,Nat.mul_succ]
  have := Nat.div_add_mod (bits-1) w
  have := Nat.mod_lt (bits-1) hw
  omega

def digit (b x i : ℕ) := x / b^i % b

def pack (b d : ℕ) (x : ℕ → ℕ) := ∑ j ∈ Finset.range d, x j * b^j

theorem unpack (b d x : ℕ) : pack b d (digit b x) = x % b^d := by
  unfold pack
  induction d with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    rw [Finset.sum_range_succ,ih,pow_succ,Nat.mod_mul,digit,Nat.mul_comm (b^d)]

theorem join {b d x : ℕ} (hx : x < b^d) : pack b d (digit b x) = x := by
  rw [unpack,Nat.mod_eq_of_lt hx]

theorem pack_congr {b d : ℕ} {x y : ℕ → ℕ} (h : ∀ j < d, x j = y j) :
    pack b d x = pack b d y :=
  Finset.sum_congr rfl fun j hj => congrArg (· * b^j) (h j (Finset.mem_range.mp hj))

theorem pack_add (b d : ℕ) (x y : ℕ → ℕ) :
    pack b d (fun j => x j + y j) = pack b d x + pack b d y := by
  simp only [pack,add_mul,Finset.sum_add_distrib]

theorem within {i j n d : ℕ} (hi : i < n) (hj : j < d) : i*d+j < n*d := by
  have h := Nat.mul_le_mul_right d hi
  rw [Nat.succ_mul] at h; omega

theorem row {j d : ℕ} (i : ℕ) (hj : j < d) : (i*d+j)/d = i := by
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hj),Nat.div_eq_of_lt hj,
    Nat.zero_add]

theorem column {j d : ℕ} (i : ℕ) (hj : j < d) : (i*d+j)%d = j := by
  rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]

def flatten (d : ℕ) (f : ℕ → ℕ → ℕ) (k : ℕ) := f (k/d) (k%d)

theorem flatten_at {d j : ℕ} (f : ℕ → ℕ → ℕ) (i : ℕ) (hj : j < d) :
    flatten d f (i*d+j) = f i j := by rw [flatten,row _ hj,column _ hj]

/-- A row of independent carry-preserving additions per coefficient. -/
def limbs (b d : ℕ) (x : ℕ → ℕ) := flatten d (fun i j => x i / b^j)

def read (b d : ℕ) (out : ℕ → ℕ) (i : ℕ) := pack b d (fun j => out (i*d+j))

variable {l : List Artifact} (h : HasImages l) {n : ℕ}

def add (n bits : ℕ) (x y : ℕ → ℕ) : Checked l (ℕ → ℕ) :=
  let d := width bits 32
  (Arrays.add h (n*d) (limbs (2^32) d x) (limbs (2^32) d y)).map (read (2^32) d)

theorem value_add (bits : ℕ) (x y : ℕ → ℕ) {i : ℕ} (hi : i < n)
    (hx : x i < 2^bits) (hy : y i < 2^bits) :
    (add h n bits x y).value i = x i + y i := by
  let d := width bits 32
  have hfit : 2^bits ≤ (2^32)^d := enough bits (by decide)
  simp only [add,Checked.value_map,read]
  refine Eq.trans (b := pack (2^32) d (fun j =>
    digit (2^32) (x i) j + digit (2^32) (y i) j)) ?_ ?_
  · apply pack_congr
    intro j hj
    rw [Arrays.value_add _ _ _ (within hi hj),limbs,limbs,flatten_at _ _ hj,flatten_at _ _ hj]
    rfl
  · rw [pack_add,join (hx.trans_le hfit),join (hy.trans_le hfit)]

def words (d : ℕ) (x : ℕ → ℕ) (k : ℕ) := UInt64.ofNat (limbs (2^64) d x k)

def select (n bits : ℕ) (b : ℕ → Bool) (x y : ℕ → ℕ) : Checked l (ℕ → ℕ) :=
  let d := width bits 64
  (Arrays.select h (n*d) (fun k => b (k/d)) (words d x) (words d y)).map
    fun out => read (2^64) d (fun k => (out k).toNat)

theorem value_select (bits : ℕ) (b : ℕ → Bool) (x y : ℕ → ℕ) {i : ℕ} (hi : i < n)
    (ht : (if b i then x i else y i) < 2^bits) :
    (select h n bits b x y).value i = if b i then x i else y i := by
  have hfit : 2^bits ≤ (2^64)^width bits 64 := enough bits (by decide)
  simp only [select,Checked.value_map,read]
  refine Eq.trans ?_ (join (ht.trans_le hfit))
  apply pack_congr
  intro j hj
  rw [Arrays.value_select _ _ _ _ (within hi hj),row _ hj]
  split <;> rw [words,UInt64.toNat_ofNat',limbs,flatten_at _ _ hj] <;> rfl

end Digits
end SigabaNeo.Lattices.GPU.Runtime
