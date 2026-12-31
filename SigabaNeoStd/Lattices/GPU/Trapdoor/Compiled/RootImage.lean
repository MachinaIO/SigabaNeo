import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootHeader
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttBuffers

/-!
# The memory image of the roots kernel

`roots_kernel` fills four tables of 16400 bytes in the key. A table holds 1024
powers of the root, their 1024 Shoup quotients, the inverse of the degree and
its Shoup quotient, all as 8-byte words.

| bytes | words |
| --- | --- |
| 0..8191 | powers |
| 8192..16383 | Shoup quotients of the powers |
| 16384..16391 | inverse of the degree |
| 16392..16399 | Shoup quotient of the inverse |

Every thread writes one power and its quotient. The thread of entry zero also
writes the two scale words of its table. The threads own disjoint bytes, and
the tables that they leave are the roots that the transform kernels read.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled

/-- The buffer that starts `n` bytes after `p` in the same allocation. -/
def Buffer.shift (p : Buffer) (n : ℕ) : Buffer := ⟨p.slot,p.offset+n,p.addr+n⟩

namespace Roots
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

open Transform

/-! ## The words of the key -/

/-- The inverse of the degree modulo the selected prime. -/
def inverse (a : Bool) : ℕ := if a then auxTable.scale else mainTable.scale

/-- The inverse of the degree that a thread stores. -/
def scale (t : Id) : ℕ := inverse (aux t)

/-- Word `r` of the table of a prime and a direction. -/
def cell (a b : Bool) (r : ℕ) : ℕ :=
  if r < 1024 then power a b r
  else if r < 2048 then shoup64 (power a b (r-1024)) (modulus a)
  else if r = 2048 then inverse a
  else shoup64 (inverse a) (modulus a)

/-- The 8-byte word `k` of the key. A table has 2050 words. -/
def word (k : ℕ) : ℕ := cell (decide (k/4100%2 = 1)) (decide (k/2050%2 = 1)) (k%2050)

/-- The first word of the table that a thread fills. -/
def home (t : Id) : ℕ := 2050*(2*(aux t).toNat + (inv t).toNat)

/-- The memory that the kernel leaves in its write set. -/
def image (key : Buffer) : Mem := key.image 8 word

variable {key : Buffer} {t : Id} {l : Loc}

theorem inverse_lt (a : Bool) : inverse a < modulus a := by
  cases a
  · exact mainTable.scale_lt
  · exact auxTable.scale_lt

theorem shoup64_lt (w p : ℕ) : shoup64 w p < 2^64 := Nat.mod_lt _ (by decide)

theorem cell_lt (a b : Bool) (r : ℕ) : cell a b r < 2^64 := by
  have hm := modulus_lt a
  unfold cell
  split_ifs with h
  · exact (power_lt a b h).trans (by omega)
  · exact shoup64_lt _ _
  · exact (inverse_lt a).trans (by omega)
  · exact shoup64_lt _ _

theorem word_table (a b : Bool) {r : ℕ} (hr : r < 2050) :
    word (2050*(2*a.toNat + b.toNat) + r) = cell a b r := by
  have ha : (2050*(2*a.toNat + b.toNat) + r)/4100%2 = a.toNat := by
    have := Bool.toNat_le a
    have := Bool.toNat_le b
    omega
  have hb : (2050*(2*a.toNat + b.toNat) + r)/2050%2 = b.toNat := by
    have := Bool.toNat_le a
    have := Bool.toNat_le b
    omega
  have hm : (2050*(2*a.toNat + b.toNat) + r)%2050 = r := by omega
  rw [word,ha,hb,hm]
  cases a <;> cases b <;> rfl

theorem word_power (t : Id) : word (home t + index t) = «entry» t := by
  have hi := index_lt t
  rw [home,word_table _ _ (by omega),cell,ite_eq_left hi]
  rfl

theorem word_shoup (t : Id) :
    word (home t + (1024 + index t)) = shoup64 («entry» t) (modulus (aux t)) := by
  have hi := index_lt t
  rw [home,word_table _ _ (by omega),cell,ite_eq_right (by omega),ite_eq_left (by omega),
    Nat.add_sub_cancel_left]
  rfl

theorem word_scale (t : Id) : word (home t + 2048) = scale t := by
  rw [home,word_table _ _ (by omega),cell,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left rfl]
  rfl

theorem word_scaleShoup (t : Id) :
    word (home t + 2049) = shoup64 (scale t) (modulus (aux t)) := by
  rw [home,word_table _ _ (by omega),cell,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega)]
  rfl

/-! ## The bytes of a thread -/

/-- The power that a thread stores. -/
def powerField (key : Buffer) (t : Id) : WriteSet := key.field 8 (home t + index t)

/-- The Shoup quotient of the power. -/
def shoupField (key : Buffer) (t : Id) : WriteSet := key.field 8 (home t + (1024 + index t))

/-- The inverse of the degree in the table of a thread. -/
def scaleField (key : Buffer) (t : Id) : WriteSet := key.field 8 (home t + 2048)

/-- The Shoup quotient of the inverse of the degree. -/
def scaleShoupField (key : Buffer) (t : Id) : WriteSet := key.field 8 (home t + 2049)

/-- The bytes that a thread writes. -/
def writes (key : Buffer) (t : Id) (l : Loc) :=
  powerField key t l ∨ shoupField key t l ∨
    (index t = 0 ∧ (scaleField key t l ∨ scaleShoupField key t l))

theorem aux_toNat (t : Id) : (aux t).toNat = t.1.val/4%2 := by
  have := t.1.isLt
  unfold aux
  by_cases h : t.1.val/4%2 = 1
  · simp [h]
  · simp only [h,decide_false,Bool.toNat_false]
    omega

theorem inv_toNat (t : Id) : (inv t).toNat = t.1.val/8 := by
  have := t.1.isLt
  unfold inv
  by_cases h : t.1.val/8 = 1
  · simp [h]
  · simp only [h,decide_false,Bool.toNat_false]
    omega

/-- The words of a thread inside its table. -/
theorem writes_word (h : writes key t l) :
    ∃ k, key.field 8 (home t + k) l ∧
      (k = index t ∨ k = 1024 + index t ∨ (index t = 0 ∧ (k = 2048 ∨ k = 2049))) := by
  rcases h with h|h|⟨z,h|h⟩
  · exact ⟨_,h,.inl rfl⟩
  · exact ⟨_,h,.inr (.inl rfl)⟩
  · exact ⟨_,h,.inr (.inr ⟨z,.inl rfl⟩)⟩
  · exact ⟨_,h,.inr (.inr ⟨z,.inr rfl⟩)⟩

theorem writes_heap (h : writes key t l) : ¬Sum.argsOnly l := by
  obtain ⟨_,⟨_,_,rfl⟩,_⟩ := writes_word h
  exact id

/-- Two threads never write the same byte. -/
theorem writes_unique {i j : Id} (a : writes key i l) (b : writes key j l) : i = j := by
  obtain ⟨m,x,hm⟩ := writes_word a
  obtain ⟨n,y,hn⟩ := writes_word b
  have e := Buffer.unique x y
  have := index_lt i
  have := index_lt j
  have := Bool.toNat_le (aux i)
  have := Bool.toNat_le (aux j)
  have := Bool.toNat_le (inv i)
  have := Bool.toNat_le (inv j)
  have hm' : m < 2050 := by omega
  have hn' : n < 2050 := by omega
  unfold home at e
  have same : 2*(aux i).toNat + (inv i).toNat = 2*(aux j).toNat + (inv j).toNat := by omega
  have ea : i.1.val/4%2 = j.1.val/4%2 := by
    rw [← aux_toNat,← aux_toNat]
    omega
  have eb : i.1.val/8 = j.1.val/8 := by
    rw [← inv_toNat,← inv_toNat]
    omega
  have ei : index i = index j := by omega
  have := i.1.isLt
  have := j.1.isLt
  have := i.2.isLt
  have := j.2.isLt
  unfold index at ei
  have first : i.1.val = j.1.val := by omega
  exact Prod.ext (Fin.ext first) (Fin.ext (by omega))

/-- The bytes of a thread are neither arguments nor bytes of another thread. -/
theorem conflicts (key : Buffer) (i j : Id) (l : Loc) (a : writes key i l)
    (b : Sum.argsOnly l ∨ writes key j l) : i = j :=
  b.elim (fun r => (writes_heap a r).elim) (writes_unique a)

/-! ## The four stores -/

variable {heap : List Alloc}

private theorem certificate (fit : key.Fits heap 65600)
    (admit : (launch key.addr heap).Admits roots_kernel) (t : Id) {k : ℕ} (hk : k < 2050) :
    Store ((machine key.addr heap).env t) (image key) (.sp .global) 8
      (base key.addr t + 8*k) (word (home t + k)) (key.field 8 (home t + k)) := by
  have ha := Bool.toNat_le (aux t)
  have hb := Bool.toNat_le (inv t)
  have hp := fit.ptr admit (by decide)
  obtain ⟨_,c,hc,e,room⟩ := fit
  have top := admit.2.2.2.2.1 c (List.mem_of_getElem? hc)
  have s := Buffer.store (i := home t + k) ⟨‹_›,c,hc,e,room⟩ admit rfl (.inr rfl)
    (by unfold home; omega) t word
  rw [Native.add_val (by unfold home; omega),
    show key.addr + 8*(home t + k) = base key.addr t + 8*k by unfold home base; omega] at s
  exact s

/-- The store of line 86. -/
theorem power_store (fit : key.Fits heap 65600)
    (admit : (launch key.addr heap).Admits roots_kernel) (t : Id) :
    Store ((machine key.addr heap).env t) (image key) (.sp .global) 8
      (base key.addr t + 8*index t) («entry» t) (powerField key t) := by
  have s := certificate fit admit t (k := index t) (by have := index_lt t; omega)
  rwa [word_power] at s

/-- The store of the Shoup quotient of the power. -/
theorem shoup_store (fit : key.Fits heap 65600)
    (admit : (launch key.addr heap).Admits roots_kernel) (t : Id) :
    Store ((machine key.addr heap).env t) (image key) (.sp .global) 8
      (base key.addr t + 8*index t + 8192) (shoup64 («entry» t) (modulus (aux t)))
      (shoupField key t) := by
  have s := certificate fit admit t (k := 1024 + index t) (by have := index_lt t; omega)
  rwa [word_shoup,show base key.addr t + 8*(1024 + index t) =
    base key.addr t + 8*index t + 8192 by omega] at s

/-- The store of the inverse of the degree. -/
theorem scale_store (fit : key.Fits heap 65600)
    (admit : (launch key.addr heap).Admits roots_kernel) (t : Id) :
    Store ((machine key.addr heap).env t) (image key) (.sp .global) 8
      (base key.addr t + 16384) (scale t) (scaleField key t) := by
  have s := certificate fit admit t (k := 2048) (by omega)
  rwa [word_scale] at s

/-- The store of the Shoup quotient of the inverse of the degree. -/
theorem scaleShoup_store (fit : key.Fits heap 65600)
    (admit : (launch key.addr heap).Admits roots_kernel) (t : Id) :
    Store ((machine key.addr heap).env t) (image key) (.sp .global) 8
      (base key.addr t + 16392) (shoup64 (scale t) (modulus (aux t)))
      (scaleShoupField key t) := by
  have s := certificate fit admit t (k := 2049) (by omega)
  rwa [word_scaleShoup] at s

/-! ## The tables that the transforms read -/

/-- The thread that fills entry `i` of a table. -/
def owner (a b : Bool) (i : ℕ) (hi : i < 1024) : Id :=
  (⟨8*b.toNat + 4*a.toNat + i/256,by
      have := Bool.toNat_le a
      have := Bool.toNat_le b
      omega⟩,
    ⟨i%256,by omega⟩)

theorem owner_aux (a b : Bool) {i : ℕ} (hi : i < 1024) : aux (owner a b i hi) = a := by
  cases a <;> cases b <;>
    first
      | (refine decide_eq_true ?_
         simp only [owner,Bool.toNat_true,Bool.toNat_false]
         omega)
      | (refine decide_eq_false ?_
         simp only [owner,Bool.toNat_true,Bool.toNat_false]
         omega)

theorem owner_inv (a b : Bool) {i : ℕ} (hi : i < 1024) : inv (owner a b i hi) = b := by
  cases a <;> cases b <;>
    first
      | (refine decide_eq_true ?_
         simp only [owner,Bool.toNat_true,Bool.toNat_false]
         omega)
      | (refine decide_eq_false ?_
         simp only [owner,Bool.toNat_true,Bool.toNat_false]
         omega)

theorem owner_index (a b : Bool) {i : ℕ} (hi : i < 1024) : index (owner a b i hi) = i := by
  have := Bool.toNat_le a
  have := Bool.toNat_le b
  simp only [index,owner]
  omega

theorem owner_home (a b : Bool) {i : ℕ} (hi : i < 1024) :
    home (owner a b i hi) = 2050*(2*a.toNat + b.toNat) := by
  rw [home,owner_aux,owner_inv]

variable {M : Mem}

/-- A written word of the key, read through the buffer of its array. -/
private theorem settled (h : ∀ t l, writes key t l → M l = image key l) (t : Id) {n w i : ℕ}
    (e : 8*w = n + 8*i) (own : ∀ l, key.field 8 w l → writes key t l) :
    (key.shift n).initialized M 8 i (word w) := by
  refine ⟨cell_lt _ _ _,fun j hj => ?_⟩
  change M (.heap key.slot (key.offset + n + 8*i + j)) = _
  rw [show key.offset + n + 8*i + j = key.offset + 8*w + j by omega,
    h t _ (own _ ⟨j,hj,rfl⟩),image,Buffer.image,Nat.add_assoc,Nat.add_sub_cancel_left,
    Nat.mul_add_div (by omega),Nat.div_eq_of_lt hj,Nat.add_zero,Nat.mul_add_mod,
    Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt (show word w < 2^(8*8) from cell_lt _ _ _)]

/-- The four arrays of the table of a prime and a direction. -/
theorem table (h : ∀ t l, writes key t l → M l = image key l) (a b : Bool) (n : ℕ)
    (e : n = 16400*(2*a.toNat + b.toNat)) :
    (∀ i < 1024, (key.shift n).initialized M 8 i (power a b i)) ∧
    (∀ i < 1024, (key.shift (n+8192)).initialized M 8 i (shoup64 (power a b i) (modulus a))) ∧
    (key.shift (n+16384)).initialized M 8 0 (inverse a) ∧
    (key.shift (n+16392)).initialized M 8 0 (shoup64 (inverse a) (modulus a)) := by
  have zero : (0 : ℕ) < 1024 := by decide
  have hz := owner_home a b zero
  have iz := owner_index a b zero
  refine ⟨fun i hi => ?_,fun i hi => ?_,?_,?_⟩
  · have x := settled h (owner a b i hi) (n := n) (i := i)
      (by rw [owner_home,owner_index]; omega) (fun l f => .inl f)
    rwa [word_power,«entry»,owner_aux,owner_inv,owner_index] at x
  · have x := settled h (owner a b i hi) (n := n+8192) (i := i)
      (by rw [owner_home,owner_index]; omega) (fun l f => .inr (.inl f))
    rwa [word_shoup,«entry»,owner_aux,owner_inv,owner_index] at x
  · have x := settled h (owner a b 0 zero) (n := n+16384) (i := 0)
      (by rw [hz]; omega) (fun l f => .inr (.inr ⟨iz,.inl f⟩))
    rwa [word_scale,scale,owner_aux] at x
  · have x := settled h (owner a b 0 zero) (n := n+16392) (i := 0)
      (by rw [hz]; omega) (fun l f => .inr (.inr ⟨iz,.inr f⟩))
    rwa [word_scaleShoup,scale,owner_aux] at x

/-- The table passed to the NTT for each of the two residues. -/
def selected : (a : Bool) → Table (modulus a)
  | false => mainTable
  | true => auxTable

/-- The four pointers of the selected table point into the key. -/
def placed (key : Buffer) (a f : Bool) (b : Ntt.Ports) : Prop :=
  let n := 16400*(2*a.toNat + (!f).toNat)
  b.powers = key.shift n ∧ b.shoup = key.shift (n+8192) ∧
    b.inv = key.shift (n+16384) ∧ b.invShoup = key.shift (n+16392)

theorem ready (h : ∀ t l, writes key t l → M l = image key l)
    (a f : Bool) (b : Ntt.Ports) (hp : placed key a f b) :
    Ntt.Roots b f (selected a) M := by
  obtain ⟨p,s,i,j⟩ := table h a (!f) _ rfl
  obtain ⟨powers,shoup,inv,invShoup⟩ := hp
  rw [← powers] at p
  rw [← shoup] at s
  rw [← inv] at i
  rw [← invShoup] at j
  cases a <;>
    simp only [power,Bool.not_not,Bool.false_eq_true,ite_false,ite_true] at p s <;>
    exact ⟨p,s,fun _ => i,fun _ => j⟩

end Roots
end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
