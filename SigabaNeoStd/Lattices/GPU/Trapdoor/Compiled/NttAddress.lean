import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttStart

/-! # Integer address and loop tests for all three transform phases -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


namespace Setup

theorem srcField (u : Setup b d heap c) (i : ℕ) (hi : i ≤ 48) :
    ofInt 64 ((↑(b.recBase c+768:ℕ):ℤ) + ((i:ℤ)-768)) = b.recBase c+i := by
  have := u.valid.z16 c
  exact paramShift (by omega) (by unfold Plan.recBase; omega)

theorem idx32 (u : Setup b d heap c) (hi : i < b.n) : i < 2^32 := hi.trans u.valid.n32

theorem sourceAddress (u : Setup b d heap c) (hi : i < b.n) :
    IntOp.disp (((b.stride*b.number c%2^64+(b.limb c).src)%2^64+
      b.w*extend i%2^64)%2^64) = b.src c+b.w*i := by
  simp only [Nat.mod_add_mod,Nat.add_mod_mod,extend_eq (u.idx32 hi)]
  change IntOp.disp ((b.src c+b.w*i)%2^64) = _
  rw [Nat.mod_eq_of_lt (u.src_lt hi),disp_eq (u.src_lt hi)]

theorem address (u : Setup b d heap c) (hi : i < b.n) :
    (b.dst c+b.w*i%2^64)%2^64 = b.dst c+b.w*i := by
  rw [Nat.add_mod_mod,Nat.mod_eq_of_lt (u.dst_lt hi)]

theorem addressRev (u : Setup b d heap c) (hi : i < b.n) :
    (b.w*extend i%2^64+b.dst c)%2^64 = b.dst c+b.w*i := by
  rw [Nat.add_comm,extend_eq (u.idx32 hi),u.address hi]

theorem roots (u : Setup b d heap t.1) (hi : i < b.n)
    (same : ∀ l, d.tables b l → (b.prog heap).init l = M l) (ok : ∀ l, d.tables b l → R l) :
    let e := (b.prog heap).env t
    Load e R M (.sp .global) 8 (ptr (b.table t.1) i 3) (d.roots i) ∧
    Load e R M (.sp .global) 8 (ptr (b.table t.1+8*b.n) i 3) (d.roots (b.n+i)) := by
  have h1 := show i < 2*b.n+2 by omega
  have h2 := show b.n+i < 2*b.n+2 by omega
  have := u.table_lt h2
  rw [ptr_eq (u.table_lt h1),ptr_eq (by omega),
    show b.table t.1+8*b.n+2^3*i = b.table t.1+8*(b.n+i) by omega]
  exact ⟨u.root h1 same ok,u.root h2 same ok⟩

end Setup

def incr (i : ℕ) := (narrow i+256)%2^32

theorem nextIndex (h : b.Valid) (hi : i < b.n) : incr i = i+256 := by
  have := h.size
  rw [incr,narrow_eq (hi.trans h.n32),Nat.mod_eq_of_lt (by omega)]

theorem strideGuard (h : b.Valid) (hi : i < b.n) (hj : j ≤ b.n) :
    taken (ltU 32 (incr i) j) = decide (i+256 < j) := by
  have := h.size
  rw [nextIndex h hi,lt_branch (by omega) (hj.trans_lt h.n32)]

theorem takesFour (h : b.Valid) (eq : b.w = 4) : taken (test b.w) = true :=
  (taken_test h).trans (decide_eq_true eq)
theorem takesEight (h : b.Valid) (ne : ¬b.w = 4) : taken (test b.w) = false :=
  (taken_test h).trans (decide_eq_false ne)

def sourceRead (b : Plan) (d : Job) (i : ℕ) :=
  Stride.access (d.readOnly b) (d.input.cell b.w) i

theorem allowSource (l : Loc) (h : Word.Param l) : sourceRead b d i l := .inl (.inl h)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
