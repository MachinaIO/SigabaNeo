import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixHeaderLaunch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Views

/-!
# The four views of the matrix product kernel

`raw_matrix_mul_kernel` receives each matrix as a 768-byte structure passed by
value. The structure holds sixteen limb views of 48 bytes each.

| bytes | field |
| --- | --- |
| 0..7 | address of the first word |
| 8..15 | byte step between rows |
| 16..23 | byte step between columns |
| 24..31 | byte step between words |
| 32..35 | width of a word, always 4 |
| 36..39 | index of the limb, never read by the kernel |
| 40..47 | modulus of the limb |

This file gives the four 64-bit values of a direct, transposed or conjugated
view, proves that the wrapping address arithmetic of the kernel lands on the
expected word, states when a packed argument holds a view and turns that into the
parameter loads of `Reads`. A packed argument that holds sixteen chosen views and
sixteen chosen moduli is constructed at the end.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-! ## The values of a view -/

/-- The limb view of an `m` by `n` matrix at byte address `a`. A transposed view
exchanges the two steps. A conjugated view starts at the last word and steps
backwards with the unsigned stride `2^64-4`. -/
def Parameters.view (a m n : ℕ) (op : Transform.View.Op) : Parameters where
  address := u (a + if op = .conjugate then 1023*4 else 0)
  rowStep := u (if op = .transpose then 4096 else n*4096)
  colStep := u (if op = .transpose then m*4096 else 4096)
  stride := u (if op = .conjugate then 2^64-4 else 4)

/-- The kernel address agrees with the address arithmetic of the host. -/
theorem Parameters.view_cell (a m n : ℕ) (op : Transform.View.Op) {i j : ℕ} (hj : j < n)
    (k : ℕ) :
    (Parameters.view a m n op).atCell i j k = Transform.View.cell a m n op (i*n+j) k := by
  have hr : (i*n+j) / n = i :=
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
  have hc : i*n+j-i*n = j := by omega
  simp only [Parameters.atCell, Parameters.view, Transform.View.cell, hr, hc,
    ← UInt64.ofNat_mul, ← UInt64.ofNat_add, UInt64.toNat_ofNat']
  congr 1
  ring

/-- Word `k` of the cell in row `i` and column `j` of a view that fits the address
space. The words of a conjugated view are read in reverse order. -/
theorem Parameters.view_atCell {a m n : ℕ} (fit : a + m*n*4096 ≤ 2^64)
    (op : Transform.View.Op) (i : Fin m) (j : Fin n) (k : Fin 1024) :
    (Parameters.view a m n op).atCell i j k =
      a + Transform.View.polyIndex m n op i j * 4096 + (Transform.View.physical op k).val * 4 :=
  (Parameters.view_cell a m n op j.isLt k).trans (Transform.View.cell_eq fit op i j k).1

/-- The four bytes of a word stay inside the matrix. -/
theorem Parameters.view_bounds {a m n : ℕ} (fit : a + m*n*4096 ≤ 2^64)
    (op : Transform.View.Op) (i : Fin m) (j : Fin n) (k : Fin 1024) :
    a ≤ (Parameters.view a m n op).atCell i j k ∧
      (Parameters.view a m n op).atCell i j k + 4 ≤ a + m*n*4096 := by
  rw [Parameters.view_cell a m n op j.isLt k]
  exact (Transform.View.cell_eq fit op i j k).2

/-! ## Packed arguments -/

/-- The 768-byte argument `x` holds the view `v` in the 48 bytes of limb `limb`. -/
structure Packed (x limb : ℕ) (v : Parameters) : Prop where
  address : bits x (8*(48*limb)) (8*8) = v.address.toNat
  rowStep : bits x (8*(48*limb+8)) (8*8) = v.rowStep.toNat
  colStep : bits x (8*(48*limb+16)) (8*8) = v.colStep.toNat
  stride : bits x (8*(48*limb+24)) (8*8) = v.stride.toNat
  width : bits x (8*(48*limb+32)) (8*4) = 4

/-- Parameter loads move to a memory that agrees on every byte they read. -/
theorem Reads.transport {env : Env Reg Loc} {R S : WriteSet} {M N : Mem} {base : ℕ}
    {v : Parameters} (h : Reads env R M base v) (inc : ∀ l, R l → S l)
    (same : ∀ l, R l → M l = N l) : Reads env S N base v :=
  ⟨h.1.transport inc same,h.2.1.transport inc same,h.2.2.1.transport inc same,
    h.2.2.2.1.transport inc same,h.2.2.2.2.transport inc same⟩

variable {rows inner cols count : ℕ} {acc : Bool} {left right dst add : ℕ}
  {heap : List Alloc} {R : WriteSet} {M : Mem}

/-- The limb view of argument `k` in the first memory of the launch. -/
theorem reads_init (ro : ∀ n j, R (.byte n none j)) (t : Id rows cols count) {k limb : ℕ}
    {v : Parameters} (hk : k < 4) (hl : limb < 16)
    (p : Packed ([left,right,dst,add][k]?.getD 0) limb v) :
    Reads ((machine rows inner cols count acc left right dst add heap).env t) R
      ((launch rows inner cols count acc left right dst add heap).init raw_matrix_mul_kernel)
      (262144*(k+1)+48*limb) v := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [Nat.add_assoc] using
      view_load ro t hk (.inr rfl) (b := 48*limb+8) (by omega) (by omega) p.rowStep
  · exact view_load ro t hk (.inr rfl) (b := 48*limb) (by omega) (by omega) p.address
  · simpa only [Nat.add_assoc] using
      view_load ro t hk (.inr rfl) (b := 48*limb+16) (by omega) (by omega) p.colStep
  · simpa only [Nat.add_assoc] using
      view_load ro t hk (.inr rfl) (b := 48*limb+24) (by omega) (by omega) p.stride
  · simpa only [Nat.add_assoc] using
      view_load ro t hk (.inl rfl) (b := 48*limb+32) (by omega) (by omega) p.width

/-- The limb view of argument `k` in any memory that still holds the argument bytes
of the launch. -/
theorem reads (ro : ∀ n j, R (.byte n none j)) (t : Id rows cols count) {k limb : ℕ}
    {v : Parameters} (hk : k < 4) (hl : limb < 16)
    (same : ∀ n j, M (.byte n none j) =
      (launch rows inner cols count acc left right dst add heap).init raw_matrix_mul_kernel
        (.byte n none j))
    (p : Packed ([left,right,dst,add][k]?.getD 0) limb v) :
    Reads ((machine rows inner cols count acc left right dst add heap).env t) R M
      (262144*(k+1)+48*limb) v :=
  (reads_init (R := fun l => ∃ n j, l = .byte n none j) (fun n j => ⟨n,j,rfl⟩) t hk hl p).transport
    (by rintro _ ⟨n,j,rfl⟩; exact ro n j) (by rintro _ ⟨n,j,rfl⟩; exact (same n j).symm)

/-- The view of the left operand. -/
theorem reads_left (ro : ∀ n j, R (.byte n none j)) (t : Id rows cols count) {limb : ℕ}
    {v : Parameters} (hl : limb < 16)
    (same : ∀ n j, M (.byte n none j) =
      (launch rows inner cols count acc left right dst add heap).init raw_matrix_mul_kernel
        (.byte n none j))
    (p : Packed left limb v) :
    Reads ((machine rows inner cols count acc left right dst add heap).env t) R M
      (262144+48*limb) v :=
  reads ro t (k := 0) (by decide) hl same p

/-- The view of the right operand. -/
theorem reads_right (ro : ∀ n j, R (.byte n none j)) (t : Id rows cols count) {limb : ℕ}
    {v : Parameters} (hl : limb < 16)
    (same : ∀ n j, M (.byte n none j) =
      (launch rows inner cols count acc left right dst add heap).init raw_matrix_mul_kernel
        (.byte n none j))
    (p : Packed right limb v) :
    Reads ((machine rows inner cols count acc left right dst add heap).env t) R M
      (524288+48*limb) v :=
  reads ro t (k := 1) (by decide) hl same p

/-- The view of the destination. -/
theorem reads_dst (ro : ∀ n j, R (.byte n none j)) (t : Id rows cols count) {limb : ℕ}
    {v : Parameters} (hl : limb < 16)
    (same : ∀ n j, M (.byte n none j) =
      (launch rows inner cols count acc left right dst add heap).init raw_matrix_mul_kernel
        (.byte n none j))
    (p : Packed dst limb v) :
    Reads ((machine rows inner cols count acc left right dst add heap).env t) R M
      (786432+48*limb) v :=
  reads ro t (k := 2) (by decide) hl same p

/-- The view of the matrix that an accumulating launch adds. -/
theorem reads_add (ro : ∀ n j, R (.byte n none j)) (t : Id rows cols count) {limb : ℕ}
    {v : Parameters} (hl : limb < 16)
    (same : ∀ n j, M (.byte n none j) =
      (launch rows inner cols count acc left right dst add heap).init raw_matrix_mul_kernel
        (.byte n none j))
    (p : Packed add limb v) :
    Reads ((machine rows inner cols count acc left right dst add heap).env t) R M
      (1048576+48*limb) v :=
  reads ro t (k := 3) (by decide) hl same p

/-! ## Construction of a packed argument -/

/-- The 48 bytes of one limb view with modulus `p` as a little-endian number. The
word width is 4 and the four bytes of the limb index, which the kernel never
reads, are zero. -/
def Parameters.word (v : Parameters) (p : UInt64) : ℕ :=
  v.address.toNat + 2^64*(v.rowStep.toNat + 2^64*(v.colStep.toNat +
    2^64*(v.stride.toNat + 2^64*(4 + 2^64*p.toNat))))

theorem Parameters.word_lt (v : Parameters) (p : UInt64) : v.word p < 2^384 := by
  have m := p.toNat_lt
  have a := v.address.toNat_lt
  have r := v.rowStep.toNat_lt
  have c := v.colStep.toNat_lt
  have s := v.stride.toNat_lt
  unfold Parameters.word
  omega

/-- The first `n` digits `d 0`, `d 1`, ... in base `B`. -/
private def stack (B : ℕ) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => stack B d n + d n * B^n

private theorem stack_lt {B : ℕ} {d : ℕ → ℕ} (hd : ∀ i, d i < B) (n : ℕ) :
    stack B d n < B^n := by
  induction n with
  | zero => simp [stack]
  | succ n ih =>
    have h := Nat.mul_le_mul_right (B^n) (Nat.succ_le_of_lt (hd n))
    rw [Nat.succ_mul] at h
    rw [stack, pow_succ, Nat.mul_comm (B^n) B]
    omega

private theorem stack_digit {B : ℕ} {d : ℕ → ℕ} (hd : ∀ i, d i < B) {l n : ℕ} (hl : l < n) :
    stack B d n / B^l % B = d l := by
  have pos : 0 < B := (Nat.zero_le _).trans_lt (hd 0)
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h|rfl
    · have e : d n * B^n = B^l * (B * (d n * B^(n-l-1))) := by
        rw [show n = l + (1 + (n-l-1)) by omega, pow_add, pow_add, pow_one,
          show l + (1 + (n-l-1)) - l - 1 = n-l-1 by omega]
        ac_rfl
      rw [stack, e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left, ih h]
    · rw [stack, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (stack_lt hd l),
        Nat.zero_add, Nat.mod_eq_of_lt (hd l)]

/-- A field of a 48-byte limb is a field of the whole argument. -/
private theorem slice (x l : ℕ) {o w : ℕ} (h : o+w ≤ 48) :
    bits x (8*(48*l+o)) (8*w) = bits (bits x (384*l) 384) (8*o) (8*w) := by
  unfold bits
  rw [show 8*(48*l+o) = 384*l + 8*o by omega, pow_add, ← Nat.div_div_eq_div_mul]
  generalize x / 2^(384*l) = y
  obtain ⟨r,hr⟩ : ∃ r, 384 = 8*o + (8*w + r) := ⟨384-8*o-8*w,by omega⟩
  rw [hr, pow_add, Nat.mod_mul_right_div_self, pow_add, Nat.mod_mul_right_mod]

/-- The 768-byte argument whose limb `i` holds the view `f i` and the modulus `p i`. -/
def pack (f : ℕ → Parameters) (p : ℕ → UInt64) : ℕ :=
  stack (2^384) (fun i => (f i).word (p i)) 16

theorem pack_lt (f : ℕ → Parameters) (p : ℕ → UInt64) : pack f p < 2^(8*768) := by
  have e : 8*768 = 384*16 := rfl
  rw [e, pow_mul]
  exact stack_lt (fun i => (f i).word_lt (p i)) 16

private theorem pack_field (f : ℕ → Parameters) (p : ℕ → UInt64) {limb : ℕ} (hl : limb < 16)
    (o w : ℕ) (h : o+w ≤ 48) :
    bits (pack f p) (8*(48*limb+o)) (8*w) = (f limb).word (p limb) / 2^(8*o) % 2^(8*w) := by
  rw [slice _ _ h]
  unfold bits pack
  rw [pow_mul, stack_digit (fun i => (f i).word_lt (p i)) hl]

/-- Every limb of the constructed argument holds its view. -/
theorem pack_packed (f : ℕ → Parameters) (p : ℕ → UInt64) {limb : ℕ} (hl : limb < 16) :
    Packed (pack f p) limb (f limb) := by
  have a := (f limb).address.toNat_lt
  have r := (f limb).rowStep.toNat_lt
  have c := (f limb).colStep.toNat_lt
  have s := (f limb).stride.toNat_lt
  have m := (p limb).toNat_lt
  refine ⟨(pack_field f p hl 0 8 (by decide)).trans ?_,
    (pack_field f p hl 8 8 (by decide)).trans ?_,(pack_field f p hl 16 8 (by decide)).trans ?_,
    (pack_field f p hl 24 8 (by decide)).trans ?_,(pack_field f p hl 32 4 (by decide)).trans ?_⟩
  · show (f limb).word (p limb) / 2^0 % 2^64 = _
    unfold Parameters.word
    omega
  · show (f limb).word (p limb) / 2^64 % 2^64 = _
    unfold Parameters.word
    omega
  · show (f limb).word (p limb) / 2^128 % 2^64 = _
    unfold Parameters.word
    omega
  · show (f limb).word (p limb) / 2^192 % 2^64 = _
    unfold Parameters.word
    omega
  · show (f limb).word (p limb) / 2^256 % 2^32 = _
    unfold Parameters.word
    omega

set_option exponentiation.threshold 384 in
/-- Every limb of the constructed argument holds its modulus in bytes 40 to 47,
where the kernel loads it from the destination. -/
theorem pack_modulus (f : ℕ → Parameters) (p : ℕ → UInt64) {limb : ℕ} (hl : limb < 16) :
    bits (pack f p) (8*(48*limb+40)) 64 = (p limb).toNat := by
  have a := (f limb).address.toNat_lt
  have r := (f limb).rowStep.toNat_lt
  have c := (f limb).colStep.toNat_lt
  have s := (f limb).stride.toNat_lt
  have m := (p limb).toNat_lt
  refine (pack_field f p hl 40 8 (by decide)).trans ?_
  show (f limb).word (p limb) / 2^320 % 2^64 = _
  unfold Parameters.word
  omega

/-- Any sixteen views and moduli are the limbs of some 768-byte argument. -/
theorem packed_exists (f : ℕ → Parameters) (p : ℕ → UInt64) :
    ∃ x, x < 2^(8*768) ∧ ∀ limb < 16, Packed x limb (f limb) ∧
      bits x (8*(48*limb+40)) 64 = (p limb).toNat :=
  ⟨pack f p,pack_lt f p,fun _ hl => ⟨pack_packed f p hl,pack_modulus f p hl⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
