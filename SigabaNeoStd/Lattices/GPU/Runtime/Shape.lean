import SigabaNeoStd.Lattices.GPU.Runtime.Reduction
import SigabaNeoStd.Lattices.GPU.Runtime.Ports

namespace SigabaNeo.Lattices.GPU.Runtime
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

/-! Matrix storage is row, column, CRT tower, coefficient. Both the
reciprocal table and the launch parameters are derived from that shape. -/

structure Shape where
  rows : ℕ
  cols : ℕ
  degree : ℕ
  limbs : ℕ
  width : ℕ
  modulus : ℕ → ℕ

namespace Shape
local notation "B" => (2^64 : ℕ)
open Reduction

def polys (s : Shape) := s.rows*s.cols
def stride (s : Shape) := s.degree*s.limbs
def count (s : Shape) := s.polys*s.stride
def limb (s : Shape) (i : ℕ) := (i/s.degree)%s.limbs
def q (s : Shape) (i : ℕ) := s.modulus (s.limb i)
def matrix (s : Shape) (data : ℕ → ℕ) : Buffer := ⟨s.width,s.count,data⟩
def atWord (s : Shape) (data : ℕ → ℕ) (i : ℕ) := (s.matrix data).get i
def residue (s : Shape) (data : ℕ → ℕ) (i : ℕ) := s.atWord data i % s.q i

def invWord (s : Shape) (i : ℕ) :=
  let mu := Barrett.reciprocal (s.modulus (i/2))
  if i%2 = 0 then mu else mu/B

def header (s : Shape) : List ℕ :=
  [s.rows,s.cols,s.degree,s.limbs,s.width,inverse s.cols,inverse s.degree,
    inverse s.limbs,inverse s.stride]

def table (s : Shape) (args : List ℕ) : List ℕ :=
  s.header ++ (List.ofFn fun i : Fin s.limbs => s.modulus i) ++
    (List.ofFn fun i : Fin (2*s.limbs) => s.invWord i) ++ args

def params (s : Shape) (args : List ℕ) := (s.table args).map UInt64.ofNat

structure Valid (s : Shape) : Prop where
  rows : 0 < s.rows
  cols : 0 < s.cols
  degree : 0 < s.degree
  limbs : 0 < s.limbs
  width : s.width = 4 ∨ s.width = 8
  bound : s.count < 2^62
  moduli : ∀ i < s.limbs, 2 ≤ s.modulus i ∧ s.modulus i ≤ 2^(8*s.width)

variable {s : Shape} {i j : ℕ}

theorem Valid.polys (h : s.Valid) : 0 < s.polys := Nat.mul_pos h.rows h.cols
theorem Valid.stride (h : s.Valid) : 0 < s.stride := Nat.mul_pos h.degree h.limbs
theorem Valid.count (h : s.Valid) : 0 < s.count := Nat.mul_pos h.polys h.stride

theorem Valid.small (h : s.Valid) :
    s.rows < B ∧ s.cols < B ∧ s.degree < B ∧ s.limbs < B ∧ s.stride < B ∧ s.polys < B := by
  have a : s.count < B := lt_trans h.bound (by decide)
  have b : s.polys < B := (Nat.le_mul_of_pos_right _ h.stride).trans_lt a
  have c : s.stride < B := (Nat.le_mul_of_pos_left _ h.polys).trans_lt a
  exact ⟨(Nat.le_mul_of_pos_right _ h.cols).trans_lt b,
    (Nat.le_mul_of_pos_left _ h.rows).trans_lt b,
    (Nat.le_mul_of_pos_right _ h.limbs).trans_lt c,
    (Nat.le_mul_of_pos_left _ h.degree).trans_lt c,c,b⟩

theorem Valid.width_lt (h : s.Valid) : s.width < B := by rcases h.width with e|e <;> omega
theorem Valid.limit (h : s.Valid) : 2^(8*s.width) ≤ B := by
  rcases h.width with e|e <;> rw [e]; decide
theorem Valid.at_lt (h : s.Valid) (data : ℕ → ℕ) (i : ℕ) : s.atWord data i < B :=
  (Buffer.fits (s.matrix data) i).trans_le h.limit

theorem Valid.limb (h : s.Valid) (i : ℕ) : s.limb i < s.limbs := Nat.mod_lt _ h.limbs
theorem Valid.q (h : s.Valid) (i : ℕ) : 0 < s.q i ∧ s.q i ≤ B :=
  ⟨lt_of_lt_of_le (by decide : 0 < 2) (h.moduli _ (h.limb i)).1,
    (h.moduli _ (h.limb i)).2.trans h.limit⟩

theorem length (s : Shape) (args : List ℕ) :
    (s.params args).length = 9+3*s.limbs+args.length := by
  simp only [params,table,header,List.length_map,List.length_append,List.length_ofFn,
    List.length_cons,List.length_nil]
  omega

/-- A scalar is read at its natural index. The 64-bit encoding also
handles torus moduli without a host-side exception. -/
def Has (s : Shape) (args : List ℕ) (j v : ℕ) :=
  ∃ h : j < (s.params args).length, ((s.params args)[j]'h).toNat = v

theorem has_of {args : List ℕ} {v : ℕ}
    (h : (s.table args)[j]? = some v) : s.Has args j (v%B) := by
  have hh : j < (s.params args).length := by
    rw [params,List.length_map];exact (List.getElem?_eq_some_iff.mp h).choose
  refine ⟨hh,?_⟩
  simp only [params,List.getElem_map,(List.getElem?_eq_some_iff.mp h).choose_spec]
  rfl

theorem has_header (s : Shape) (args : List ℕ) {v : ℕ}
    (e : s.header[j]? = some v) (lt : v < B) : s.Has args j v := by
  have h := (List.getElem?_eq_some_iff.mp e).choose
  have eq : (s.table args)[j]? = some v := by
    rw [table,List.append_assoc,List.append_assoc,List.getElem?_append_left h,e]
  exact (Nat.mod_eq_of_lt lt) ▸ has_of eq

theorem has_q (s : Shape) (args : List ℕ) (h : i < s.limbs) :
    s.Has args (9+i) (s.modulus i%B) := by
  apply has_of
  rw [table,List.append_assoc,List.append_assoc,List.getElem?_append_right (by simp [header]),
    show 9+i-s.header.length = i by simp [header],
    List.getElem?_append_left (by simpa using h), List.getElem?_ofFn]
  simp [h]

theorem has_inv (s : Shape) (args : List ℕ) (h : j < 2*s.limbs) :
    s.Has args (9+s.limbs+j) (s.invWord j%B) := by
  apply has_of
  rw [table,List.append_assoc,List.getElem?_append_right (by simp [header];omega),
    show 9+s.limbs+j-(s.header ++ List.ofFn (fun i : Fin s.limbs => s.modulus i)).length = j
      by simp [header];omega,
    List.getElem?_append_left (by simpa using h), List.getElem?_ofFn]
  simp [h]

theorem has_hi (s : Shape) (args : List ℕ) (h : i < s.limbs) :
    s.Has args (9+s.limbs+(2*i+1)) (Barrett.reciprocal (s.modulus i)/B) := by
  have e := s.has_inv args (show 2*i+1 < 2*s.limbs by omega)
  rw [invWord,show (2*i+1)/2 = i by omega,ite_eq_right (by omega),
    Nat.mod_eq_of_lt (by rw [upper]; exact inverse_lt _)] at e
  exact e

theorem has_lo (s : Shape) (args : List ℕ) (h : i < s.limbs) :
    s.Has args (9+s.limbs+2*i) (Barrett.reciprocal (s.modulus i)%B) := by
  have e := s.has_inv args (show 2*i < 2*s.limbs by omega)
  rw [invWord,show 2*i/2 = i by omega,ite_eq_left (by omega)] at e
  exact e

theorem has_arg (s : Shape) {args : List ℕ} {x : ℕ} (h : args[i]? = some x) :
    s.Has args (9+3*s.limbs+i) (x%B) := by
  apply has_of
  have len : ((s.header ++ List.ofFn (fun i : Fin s.limbs => s.modulus i)) ++
      List.ofFn (fun i : Fin (2*s.limbs) => s.invWord i)).length = 9+3*s.limbs := by
    simp [header];omega
  rw [table,List.getElem?_append_right (by rw [len];omega),len,Nat.add_sub_cancel_left,h]

end Shape
end SigabaNeo.Lattices.GPU.Runtime
