import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixHeaderLaunch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttHeader

/-!
# The header of the matrix product kernel

Every thread of `raw_matrix_mul_kernel` first loads the scalar arguments, derives
the word, the row and the column of its output cell, tests that the cell and the
word lie inside the output and loads the modulus of its limb from the output view.

| lines | instructions |
| --- | --- |
| 0..10 | transpose flag, view addresses and scalar arguments |
| 11..21 | limb, word and flat cell index |
| 22..33 | row and column of the cell by the 32-bit division |
| 34..36 | bounds test of the cell and the word |
| 37..39 | modulus of the limb |

The host never sets `transpose_rhs`, so register 6 holds zero.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The registers that the kernel holds on entry to line 40. -/
def header (inner cols p i row col limb lane k : ℕ) : SymRegs :=
  [(41,u p),(38,1),(5,u i),(6,0),(7,262144),(8,524288),(10,u inner),(11,u cols),
    (30,u row),(35,u col),(39,u (48*limb)),(0,u limb),(3,u lane),(23,u k)]

/-! ## Words of the header -/

theorem word_sum {x g : ℕ} (hx : x < 16) (hg : g < 64) :
    wide (u x) 64 + low32 (u g) = u (x*64+g) := by
  change wide (u x) (u 64) + _ = _
  rw [stride (by omega) (by decide),low32_ofNat (by omega),← UInt64.ofNat_add,Nat.mul_comm]

theorem narrow {y c : ℕ} (hy : y < 65535) (hc : c < 2^32) :
    (if (low32 (u y) + 0 ||| u c) &&& u 18446744069414584320 = 0 then (1 : UInt64) else 0) =
      1 := by
  rw [Ntt.row_word hy]
  exact ite_eq_left ((wide_flag (by omega) hc).mpr (by omega))

theorem quotient {y c : ℕ} (hy : y < 65535) (hc : c < 2^32) :
    (u y).toNat % 2^32 / ((u c).toNat % 2^32) = (u (y/c)).toNat := by
  have := Nat.div_le_self y c
  rw [toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt hc]

theorem remainder {y c : ℕ} (hy : y < 65535) :
    u y - low32 (u (y/c)) * u c = u (y%c) := by
  have := Nat.div_le_self y c
  rw [low32_ofNat (by omega),← UInt64.ofNat_mul]
  calc u y - u (y/c*c) = u (y%c) + u (y/c*c) - u (y/c*c) := by
        rw [← UInt64.ofNat_add,Nat.add_comm,Nat.div_add_mod']
    _ = u (y%c) := UInt64.add_sub_cancel _ _

theorem inside {k r n : ℕ} (hk : k < 1024) (hr : r < n) (hn : n < 2^32) :
    ((if (u k).toNat < (1024 : UInt64).toNat then (1 : UInt64) else 0) &&&
      (if (low32 (u r)).toNat < (u n).toNat then 1 else 0)) &&& 1 = 1 := by
  rw [low32_ofNat (by omega),toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),
    toNat_ofNat_lt (by omega),ite_eq_left (show k < (1024 : UInt64).toNat from hk),ite_eq_left hr]
  rfl

theorem limb_offset (z : ℕ) : u z * u 48 = u (48*z) := by
  rw [← UInt64.ofNat_mul,Nat.mul_comm]

theorem limb_view (z : ℕ) : u 786432 + u z * u 48 = u (786432+48*z) := by
  rw [limb_offset,← UInt64.ofNat_add]

theorem modulus_address {z : ℕ} (hz : z < 16) :
    (off (u (786432+48*z)) 40).toNat = 262144*(2+1)+(48*z+40) := by
  interval_cases z <;> rfl

/-! ## The header -/

variable {rows inner cols count : ℕ} {acc : Bool} {left right dst add : ℕ}
  {heap : List Alloc}

/-- From the launch to line 40: the thread holds its coordinates, the scalar
arguments and the modulus of its limb. -/
theorem header_run
    (h : (launch rows inner cols count acc left right dst add heap).Admits raw_matrix_mul_kernel)
    (t : Id rows cols count) (hc : 0 < cols) (hinner : inner < 2^64) (hwide : cols < 2^32)
    (hcount : count ≤ 16) {p : ℕ} (field : bits dst (8*(48*limb t+40)) 64 = p) {N : Mem} :
    let P := machine rows inner cols count acc left right dst add heap
    ∃ z, Lane P t Sum.argsOnly P.init N (P.env t).start z blank ∧
      Abs z 40 (header inner cols p (term t) (row t) (col t) (limb t) (lane t) (word t)) := by
  intro P
  have cells : rows*cols ≤ 65535 := h.1.2.1
  have hy : poly t < 65535 := (poly_lt t).trans_le cells
  have hz : limb t < 16 := (limb_lt t).trans_le hcount
  have hl := lane_lt t
  have hk := word_lt t
  have hrow := row_lt t hc
  have small : rows ≤ 65535 := (Nat.le_mul_of_pos_right rows hc).trans cells
  have hrows : rows < 2^64 := by omega
  have hx : t.1.val % 16 < 16 := Nat.mod_lt _ (by decide)
  have hp : p < 2^64 := Ntt.field_lt field (by decide)
  have code : (P.env t).code = raw_matrix_mul_kernel.body := rfl
  have hw : (P.env t).window = 0 := window t
  have ro : ∀ n j, Sum.argsOnly (.byte n none j) := fun _ _ => trivial
  have l₄ : Load (P.env t) Sum.argsOnly P.init (.sp .param) 8 1310720 (u inner).toNat := by
    rw [toNat_ofNat_lt hinner]
    exact scalar ro t (k := 4) (by decide) rfl hinner
  have l₅ : Load (P.env t) Sum.argsOnly P.init (.sp .param) 8 1572864 (u cols).toNat := by
    rw [toNat_ofNat_lt (hwide.trans (by decide))]
    exact scalar ro t (k := 5) (by decide) rfl (hwide.trans (by decide))
  have l₆ : Load (P.env t) Sum.argsOnly P.init (.sp .param) 8 1835008 (u cols).toNat := by
    rw [toNat_ofNat_lt (hwide.trans (by decide))]
    exact scalar ro t (k := 6) (by decide) rfl (hwide.trans (by decide))
  have l₇ : Load (P.env t) Sum.argsOnly P.init (.sp .param) 8 2097152 (u rows).toNat := by
    rw [toNat_ofNat_lt hrows]
    exact scalar ro t (k := 7) (by decide) rfl hrows
  have l₈ : Load (P.env t) Sum.argsOnly P.init (.sp .param) 8 2359296 1024 :=
    scalar ro t (k := 8) (by decide) rfl (by decide)
  have l₉ : Load (P.env t) Sum.argsOnly P.init (.sp .param) 8 2621440 0 :=
    scalar ro t (k := 9) (by decide) rfl (by decide)
  have l₁₁ : Load (P.env t) Sum.argsOnly P.init (.sp .param) 1 3145728 0 :=
    flag ro t (k := 11) (.inr rfl) rfl (by decide)
  -- line 0: the transpose flag
  obtain ⟨a,la,ha⟩ := straight (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    (launched h t) code hw 1 [0] ((6,0)::boot t) rfl
    ⟨l₁₁,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  -- line 1: its sign extension
  obtain ⟨b,lb,hb⟩ := aluStep (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    (o := .cvt 16 8 true) (dst := 6) (args := [.reg 6]) ha code rfl rfl [0]
    (by simp [TState.val,ha.2.2 6 0 rfl]) rfl 0 rfl
  -- lines 2 to 24: scalar arguments, word and flat cell index
  obtain ⟨c,lc,hc'⟩ := straight (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    hb code hw 23 [u inner,u cols,u cols,u rows,1024,0]
    [(29,1),(26,u (poly t)),(17,u (limb t)),(23,u (word t)),(5,u (term t)),(6,0),(7,262144),
     (8,524288),(9,786432),(10,u inner),(11,u cols),(12,u cols),(13,u rows),(14,1024),
     (0,u (limb t)),(3,u (lane t))] rfl
    ⟨l₄,l₅,l₆,l₇,l₈,l₉,
     congrArg some (narrow hy hwide),congrArg some (Ntt.row_word hy),
     congrArg some (low32_ofNat (by omega)),congrArg some (word_sum hx hl),
     rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  -- line 25: the cell index and the column count are 32-bit words
  obtain ⟨d,ld,hd⟩ := taken (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    (dest := 28) (p := 29) (v := 1) hc' code rfl rfl (by decide)
  -- lines 28 and 29: the two operands of the division
  obtain ⟨e,le,he⟩ := straight (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    hd code hw 2 []
    [(32,u (poly t)),(31,u cols),(26,u (poly t)),(17,u (limb t)),(23,u (word t)),
     (5,u (term t)),(6,0),(7,262144),(8,524288),(9,786432),(10,u inner),(11,u cols),
     (12,u cols),(13,u rows),(14,1024),(0,u (limb t)),(3,u (lane t))] rfl
    ⟨congrArg some (low32_ofNat (by omega)),congrArg some (low32_ofNat hwide),
     rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  -- line 30: the row
  have nonzero : ¬(u cols).toNat % 2^32 = 0 := by
    rw [toNat_ofNat_lt (hwide.trans (by decide)),Nat.mod_eq_of_lt hwide]
    omega
  obtain ⟨f,lf,hf⟩ := aluStep (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    (o := .div 32 false) (dst := 33) (args := [.reg 32,.reg 31]) he code rfl rfl _
    (sources_ok he hw (xs := [u (poly t),u cols]) rfl).1
    (show (if (u cols).toNat % 2^32 = 0 then _ else none) = none from ite_eq_right nonzero)
    (u (row t)) (quotient hy hwide)
  -- lines 31 to 38: column, bounds test and the address of the limb
  obtain ⟨g,lg,hg⟩ := straight (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    hf code hw 8 []
    [(40,u (786432+48*limb t)),(38,1),(5,u (term t)),(6,0),(7,262144),(8,524288),
     (10,u inner),(11,u cols),(30,u (row t)),(35,u (col t)),(39,u (48*limb t)),
     (0,u (limb t)),(3,u (lane t)),(23,u (word t))] rfl
    ⟨congrArg some (limb_view _),congrArg some (inside hk hrow (by omega)),
     rfl,rfl,rfl,rfl,rfl,rfl,congrArg some (low32_ofNat (by omega)),
     congrArg some (remainder hy),congrArg some (limb_offset _),rfl,rfl,rfl,trivial⟩
  -- line 39: the modulus of the limb
  have modulus : Load (P.env t) Sum.argsOnly P.init (.sp .param) 8
      (off (u (786432+48*limb t)) 40).toNat (u p).toNat := by
    rw [modulus_address hz,toNat_ofNat_lt hp]
    exact view_load ro t (k := 2) (by decide) (.inr rfl) (by omega) (by omega) field
  obtain ⟨z,lz,hz'⟩ := straight (P := P) (t := t) (R := Sum.argsOnly) (M := P.init) (N := N)
    hg code hw 1 [u p]
    (header inner cols p (term t) (row t) (col t) (limb t) (lane t) (word t)) rfl
    ⟨modulus,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact ⟨z,la.before (lb.before (lc.before (ld.before (le.before (lf.before
    (lg.before lz)))))),hz'⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
