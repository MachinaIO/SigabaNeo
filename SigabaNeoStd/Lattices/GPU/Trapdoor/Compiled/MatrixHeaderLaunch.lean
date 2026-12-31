import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixLoads
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttParams

/-!
# The launch of the matrix product kernel

`raw_matrix_mul_kernel` runs on a grid of 16 by `rows*cols` by `count` blocks of
64 by 4 threads. The x axis and the lane give the word of a polynomial, the y
axis its cell, the z axis its limb, and the second thread axis the term of the
inner product that the thread starts from. The four views are 768-byte structures
passed by value. The remaining arguments are scalars fixed by the launch.

The shared array of the kernel has 2048 bytes at address 1024 with alignment 8.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def launch (rows inner cols count : ℕ) (acc : Bool) (left right dst add : ℕ)
    (heap : List Alloc) : KLaunch :=
  {grid := (16,rows*cols,count), block := (64,4,1), dyn := 0,
   args := [left,right,dst,add,inner,cols,cols,rows,1024,0,acc.toNat,0], allocs := heap}

abbrev Id (rows cols count : ℕ) := Block.Threads (16*(rows*cols)*count)

abbrev machine (rows inner cols count : ℕ) (acc : Bool) (left right dst add : ℕ)
    (heap : List Alloc) :=
  (launch rows inner cols count acc left right dst add heap).prog raw_matrix_mul_kernel

variable {rows inner cols count : ℕ} {acc : Bool} {left right dst add : ℕ}
  {heap : List Alloc} {R : WriteSet}

/-! ## Coordinates of a thread -/

/-- The lane of a thread in its row of 64. -/
def lane (t : Id rows cols count) : ℕ := t.2.val % 64

/-- The term of the inner product that a thread starts from. -/
def term (t : Id rows cols count) : ℕ := t.2.val / 64

/-- The word of the polynomial that a thread computes. -/
def word (t : Id rows cols count) : ℕ := t.1.val % 16 * 64 + lane t

/-- The limb of a thread. -/
def limb (t : Id rows cols count) : ℕ := t.1.val / (16*(rows*cols))

/-- The flat index of the output cell of a thread. -/
def poly (t : Id rows cols count) : ℕ := t.1.val / 16 % (rows*cols)

/-- The row of the output cell of a thread. -/
def row (t : Id rows cols count) : ℕ := poly t / cols

/-- The column of the output cell of a thread. -/
def col (t : Id rows cols count) : ℕ := poly t % cols

theorem cells_pos (t : Id rows cols count) : 0 < rows*cols := by
  by_contra! h
  have b := t.1.isLt
  simp [show rows*cols = 0 by omega] at b

theorem lane_lt (t : Id rows cols count) : lane t < 64 := Nat.mod_lt _ (by decide)

theorem term_lt (t : Id rows cols count) : term t < 4 := by
  have := t.2.isLt
  unfold term
  omega

theorem word_lt (t : Id rows cols count) : word t < 1024 := by
  have := lane_lt t
  unfold word
  omega

theorem poly_lt (t : Id rows cols count) : poly t < rows*cols := Nat.mod_lt _ (cells_pos t)

theorem limb_lt (t : Id rows cols count) : limb t < count := by
  rw [limb,Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide) (cells_pos t)),Nat.mul_comm count]
  exact t.1.isLt

theorem col_lt (t : Id rows cols count) (hc : 0 < cols) : col t < cols := Nat.mod_lt _ hc

theorem row_lt (t : Id rows cols count) (hc : 0 < cols) : row t < rows := by
  rw [row,Nat.div_lt_iff_lt_mul hc]
  exact poly_lt t

theorem cell_eq (t : Id rows cols count) : row t * cols + col t = poly t :=
  Nat.div_add_mod' _ _

/-! ## The first state -/

/-- The special registers at the launch. -/
def boot (t : Id rows cols count) : SymRegs :=
  [(0,u (limb t)),(1,u (t.1.val % 16)),(2,64),(3,u (lane t)),(4,u (poly t)),(5,u (term t))]

theorem special : raw_matrix_mul_kernel.sregs =
    [.ctaid .z,.ctaid .x,.ntid .x,.tid .x,.ctaid .y,.tid .y] := rfl

theorem launched
    (h : (launch rows inner cols count acc left right dst add heap).Admits raw_matrix_mul_kernel)
    (t : Id rows cols count) :
    Abs ((machine rows inner cols count acc left right dst add heap).env t).start 0 (boot t) := by
  have hy : poly t < 65535 := (poly_lt t).trans_le h.1.2.1
  have hz : limb t < 65535 := (limb_lt t).trans_le h.1.2.2
  have hl := lane_lt t
  have hi := term_lt t
  have spec := special
  unfold machine
  generalize raw_matrix_mul_kernel = d at spec ⊢
  rcases d with ⟨body,regs,vars,e,dirs,p,q,g⟩
  change regs = _ at spec
  subst regs
  refine ⟨rfl,rfl,?_⟩
  intro r v a
  match r with
  | 0 =>
    have eq : u (limb t) = v := Option.some.inj a
    rw [← eq,toNat_ofNat_lt (by omega)]
    rfl
  | 1 =>
    have eq : u (t.1.val % 16) = v := Option.some.inj a
    rw [← eq,toNat_ofNat_lt (by omega)]
    rfl
  | 2 =>
    have eq : (64 : UInt64) = v := Option.some.inj a
    rw [← eq]
    rfl
  | 3 =>
    have eq : u (lane t) = v := Option.some.inj a
    rw [← eq,toNat_ofNat_lt (by omega)]
    rfl
  | 4 =>
    have eq : u (poly t) = v := Option.some.inj a
    rw [← eq,toNat_ofNat_lt (by omega)]
    rfl
  | 5 =>
    have eq : u (term t) = v := Option.some.inj a
    rw [← eq,toNat_ofNat_lt (by omega)]
    have hi' : t.2.val / 64 < 4 := hi
    conv_rhs => rw [term,← Nat.mod_eq_of_lt hi']
    rfl
  | _+6 => cases a

/-! ## Geometry of the launch -/

theorem geometry : Geometry (machine rows inner cols count acc left right dst add heap) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

theorem code (t : Id rows cols count) :
    ((machine rows inner cols count acc left right dst add heap).env t).code =
      raw_matrix_mul_kernel.body := rfl

theorem window (t : Id rows cols count) :
    ((machine rows inner cols count acc left right dst add heap).env t).window = 0 := by
  change (launch rows inner cols count acc left right dst add heap).clusters.rank t.1.val * _ = 0
  rw [rank_zero _ rfl,Nat.zero_mul]

/-! ## Parameter loads -/

def argName (i : ℕ) : String :=
  "_ZN6sigaba4mp1221raw_matrix_mul_kernelENS0_10RawLimbSetES1_S1_S1_mmmmmmbb_param_" ++
    toString i

theorem param_vars :
    (raw_matrix_mul_kernel.vars 0).vars.filter (·.space == .param) =
      [⟨argName 0,.param,262144,768,8,[]⟩,⟨argName 1,.param,524288,768,8,[]⟩,
       ⟨argName 2,.param,786432,768,8,[]⟩,⟨argName 3,.param,1048576,768,8,[]⟩,
       ⟨argName 4,.param,1310720,8,8,[]⟩,⟨argName 5,.param,1572864,8,8,[]⟩,
       ⟨argName 6,.param,1835008,8,8,[]⟩,⟨argName 7,.param,2097152,8,8,[]⟩,
       ⟨argName 8,.param,2359296,8,8,[]⟩,⟨argName 9,.param,2621440,8,8,[]⟩,
       ⟨argName 10,.param,2883584,1,1,[]⟩,⟨argName 11,.param,3145728,1,1,[]⟩] := by
  rfl

/-- The arguments of the launch in the order of the parameters. -/
def arguments (rows inner cols : ℕ) (acc : Bool) (left right dst add : ℕ) : List ℕ :=
  [left,right,dst,add,inner,cols,cols,rows,1024,0,acc.toNat,0]

theorem param_find {i : ℕ} (hi : i < 12) :
    ((raw_matrix_mul_kernel.params.zip
      (launch rows inner cols count acc left right dst add heap).args).find?
        (·.1.name == argName i)).map Prod.snd =
      (arguments rows inner cols acc left right dst add)[i]? := by
  interval_cases i <;> rfl

/-- A four- or eight-byte field of one of the four views. -/
theorem view_load (ro : ∀ n j, R (.byte n none j)) (t : Id rows cols count) {k b w v : ℕ}
    (hk : k < 4) (hw : w = 4 ∨ w = 8) (al : b % w = 0) (hb : b+w ≤ 768)
    (hv : bits ([left,right,dst,add][k]?.getD 0) (8*b) (8*w) = v) :
    Load ((machine rows inner cols count acc left right dst add heap).env t) R
      ((launch rows inner cols count acc left right dst add heap).init raw_matrix_mul_kernel)
      (.sp .param) w (262144*(k+1)+b) v := by
  subst hv
  refine Ntt.argument (ℓ := launch rows inner cols count acc left right dst add heap)
    (d := raw_matrix_mul_kernel) (name := argName k) (c := t.1.val) (t := t.2.val)
    (value := [left,right,dst,add][k]?.getD 0) (by omega) ro
    ((param_find (by omega)).trans (by interval_cases k <;> rfl))
    ?_ (Nat.mod_lt _ (by positivity)) (fun j hj => Ntt.slice_byte hj)
  intro j a hj ha
  change (raw_matrix_mul_kernel.vars 0).locate _ _ _ _ _ = _
  unfold Vars.locate
  rw [param_vars]
  have h₃ : 8 % a = 0 ∧ (b+j) % a = 0 := by
    rcases ha with ⟨rfl,rfl⟩|rfl
    · rcases hw with rfl|rfl <;> omega
    · omega
  interval_cases k
  · simp [Nat.add_assoc,h₃.1,h₃.2,show 262144+(b+j) < 262144+768 by omega]
  · simp [Nat.add_assoc,h₃.1,h₃.2,show ¬524288+(b+j) < 262144+768 by omega,
      show 524288+(b+j) < 524288+768 by omega]
  · simp [Nat.add_assoc,h₃.1,h₃.2,show ¬786432+(b+j) < 262144+768 by omega,
      show ¬786432+(b+j) < 524288+768 by omega,show 786432+(b+j) < 786432+768 by omega]
  · simp [Nat.add_assoc,h₃.1,h₃.2,show ¬1048576+(b+j) < 262144+768 by omega,
      show ¬1048576+(b+j) < 524288+768 by omega,show ¬1048576+(b+j) < 786432+768 by omega,
      show 1048576+(b+j) < 1048576+768 by omega]

/-- An eight-byte scalar argument read at its whole width. -/
theorem scalar (ro : ∀ n j, R (.byte n none j)) (t : Id rows cols count) {k v : ℕ}
    (hk : 4 ≤ k ∧ k < 10)
    (hv : (arguments rows inner cols acc left right dst add)[k]? = some v) (lt : v < 2^64) :
    Load ((machine rows inner cols count acc left right dst add heap).env t) R
      ((launch rows inner cols count acc left right dst add heap).init raw_matrix_mul_kernel)
      (.sp .param) 8 (262144*(k+1)+0) v := by
  refine Ntt.argument (ℓ := launch rows inner cols count acc left right dst add heap)
    (d := raw_matrix_mul_kernel) (name := argName k) (c := t.1.val) (t := t.2.val) (i := 0)
    (by decide) ro ((param_find (by omega)).trans hv) ?_ lt (fun j _ => by simp)
  intro j a hj ha
  change (raw_matrix_mul_kernel.vars 0).locate _ _ _ _ _ = _
  unfold Vars.locate
  rw [param_vars]
  have ha' : 8 % a = 0 ∧ j % a = 0 := by
    rcases ha with ⟨rfl,rfl⟩|rfl
    · exact ⟨rfl,rfl⟩
    · exact ⟨Nat.mod_one _,Nat.mod_one _⟩
  obtain ⟨wa,ja⟩ := ha'
  obtain ⟨lo,hi⟩ := hk
  interval_cases k
  · simp [wa,ja,show ¬1310720+j < 262144+768 by omega,show ¬1310720+j < 524288+768 by omega,
      show ¬1310720+j < 786432+768 by omega,show ¬1310720+j < 1048576+768 by omega,
      show 1310720+j < 1310720+8 by omega]
  · simp [wa,ja,show ¬1572864+j < 262144+768 by omega,show ¬1572864+j < 524288+768 by omega,
      show ¬1572864+j < 786432+768 by omega,show ¬1572864+j < 1048576+768 by omega,
      show ¬1572864+j < 1310720+8 by omega,show 1572864+j < 1572864+8 by omega]
  · simp [wa,ja,show ¬1835008+j < 262144+768 by omega,show ¬1835008+j < 524288+768 by omega,
      show ¬1835008+j < 786432+768 by omega,show ¬1835008+j < 1048576+768 by omega,
      show ¬1835008+j < 1310720+8 by omega,show ¬1835008+j < 1572864+8 by omega,
      show 1835008+j < 1835008+8 by omega]
  · simp [wa,ja,show ¬2097152+j < 262144+768 by omega,show ¬2097152+j < 524288+768 by omega,
      show ¬2097152+j < 786432+768 by omega,show ¬2097152+j < 1048576+768 by omega,
      show ¬2097152+j < 1310720+8 by omega,show ¬2097152+j < 1572864+8 by omega,
      show ¬2097152+j < 1835008+8 by omega,show 2097152+j < 2097152+8 by omega]
  · simp [wa,ja,show ¬2359296+j < 262144+768 by omega,show ¬2359296+j < 524288+768 by omega,
      show ¬2359296+j < 786432+768 by omega,show ¬2359296+j < 1048576+768 by omega,
      show ¬2359296+j < 1310720+8 by omega,show ¬2359296+j < 1572864+8 by omega,
      show ¬2359296+j < 1835008+8 by omega,show ¬2359296+j < 2097152+8 by omega,
      show 2359296+j < 2359296+8 by omega]
  · simp [wa,ja,show ¬2621440+j < 262144+768 by omega,show ¬2621440+j < 524288+768 by omega,
      show ¬2621440+j < 786432+768 by omega,show ¬2621440+j < 1048576+768 by omega,
      show ¬2621440+j < 1310720+8 by omega,show ¬2621440+j < 1572864+8 by omega,
      show ¬2621440+j < 1835008+8 by omega,show ¬2621440+j < 2097152+8 by omega,
      show ¬2621440+j < 2359296+8 by omega,show 2621440+j < 2621440+8 by omega]

/-- A one-byte flag argument. -/
theorem flag (ro : ∀ n j, R (.byte n none j)) (t : Id rows cols count) {k v : ℕ}
    (hk : k = 10 ∨ k = 11)
    (hv : (arguments rows inner cols acc left right dst add)[k]? = some v) (lt : v < 2^8) :
    Load ((machine rows inner cols count acc left right dst add heap).env t) R
      ((launch rows inner cols count acc left right dst add heap).init raw_matrix_mul_kernel)
      (.sp .param) 1 (262144*(k+1)+0) v := by
  refine Ntt.argument (ℓ := launch rows inner cols count acc left right dst add heap)
    (d := raw_matrix_mul_kernel) (name := argName k) (c := t.1.val) (t := t.2.val) (i := 0)
    (by decide) ro ((param_find (by omega)).trans hv) ?_ lt (fun j _ => by simp)
  intro j a hj ha
  change (raw_matrix_mul_kernel.vars 0).locate _ _ _ _ _ = _
  unfold Vars.locate
  rw [param_vars]
  obtain rfl : j = 0 := by omega
  obtain rfl : a = 1 := by
    rcases ha with ⟨rfl,_⟩|rfl <;> rfl
  rcases hk with rfl|rfl <;> simp

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
