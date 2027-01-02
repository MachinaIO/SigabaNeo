import SigabaNeoStd.Lattices.GPU.Runtime.GaussianSpec

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4600000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

/-! Bounds and termination measures for rejection loops. The fuel in
the specification can only run out after a physical tape read failed. -/

structure Spent (v : Input) (c : Cursor) (r : Draw) : Prop where
  valid : r.cur.Valid v.words
  le : v.budget r.cur ≤ v.budget c
  strict : r.ok = true → v.budget r.cur < v.budget c
  failed : r.ok = false → r.value = 0

theorem length_width (b : 2 ≤ n) (l : n < B) :
    0 < length (n-1) ∧ length (n-1) ≤ 64 :=
  ⟨length_pos (by omega),length_lt (by omega)⟩

theorem read_ok (v : Input) (i : ℕ) (ok : c.Valid v.words) (l : n ≤ 64) :
    let r := v.read i c n
    r.cur.Valid v.words ∧ v.budget r.cur ≤ v.budget c ∧
      (r.ok = true → v.budget r.cur = v.budget c-n ∧ n ≤ v.budget c) ∧
      (r.ok = false → r.value = 0) ∧ r.value < 2^n := by
  rw [Input.read]
  split
  · rename_i b
    obtain ⟨a,m⟩ := Cursor.next ok (coin_lt v.x v.words i) l b
    exact ⟨a,m.trans_le (Nat.sub_le ..),fun _ => ⟨m,b⟩,by simp,
      Nat.mod_lt _ (by positivity : 0 < 2^n)⟩
  · exact ⟨ok,le_rfl,by simp,fun _ => rfl,by dsimp;positivity⟩

theorem read_spent (v : Input) (i : ℕ) (ok : c.Valid v.words) (pos : 0 < n) (l : n ≤ 64) :
    Spent v c (v.read i c n) := by
  obtain ⟨a,b,k,e,_⟩ := read_ok v i ok l
  exact ⟨a,b,fun r => by have := k r;omega,e⟩

theorem retry_ok (i : ℕ) (ok : c.Valid v.words) (b : 2 ≤ n) (l : n < B) (f : ℕ) :
    Spent v c (v.retry i n c f) ∧ (v.retry i n c f).value < n := by
  induction f generalizing c with
  | zero => exact ⟨⟨ok,le_rfl,by simp [Input.retry],fun _ => rfl⟩,by simp [Input.retry];omega⟩
  | succ f ih =>
    obtain ⟨p,t⟩ := length_width b l
    have r := read_spent v i ok p t
    rw [Input.retry];split
    · rename_i e
      have a := r.strict (Bool.and_eq_true _ _ |>.mp e).1
      obtain ⟨u,z⟩ := ih r.valid
      exact ⟨⟨u.valid,u.le.trans r.le,fun _ => u.le.trans_lt a,u.failed⟩,z⟩
    · rename_i e
      refine ⟨r,?_⟩
      simp only [Bool.and_eq_true,decide_eq_true_eq] at e
      by_cases h : (v.read i c (length (n-1))).ok = true
      · exact Nat.lt_of_not_ge (fun q => e ⟨h,q⟩)
      rw [r.failed (Bool.eq_false_iff.mpr h)];omega

theorem below_ok (i : ℕ) (ok : c.Valid v.words) (b : 2 ≤ n) (l : n < B) :
    Spent v c (v.below i n c) ∧ (v.below i n c).value < n := by
  rw [Input.below,ite_eq_right (by omega)]
  exact retry_ok i ok b l _

theorem unitFrom_ok (i : ℕ) (ok : c.Valid v.words) (b : 2 ≤ n)
    (l : n+v.budget c < B) (f : ℕ) :
    Spent v c (v.unitFrom i n c f) ∧ (v.unitFrom i n c f).value < 2 := by
  induction f generalizing n c with
  | zero => exact ⟨⟨ok,le_rfl,by simp [Input.unitFrom],fun _ => rfl⟩,Nat.zero_lt_succ _⟩
  | succ f ih =>
    have m := (below_ok i ok b (by omega)).1
    rw [Input.unitFrom];split
    · rename_i nz
      exact ⟨⟨m.valid,m.le,m.strict,fun dead => (nz (m.failed dead)).elim⟩,Nat.mod_lt _ (by decide)⟩
    split
    · rename_i alive
      have lt := m.strict alive
      obtain ⟨a,d⟩ := ih m.valid (by omega : 2 ≤ n+1) (by omega)
      exact ⟨⟨a.valid,a.le.trans m.le,fun _ => a.le.trans_lt lt,a.failed⟩,d⟩
    · exact ⟨⟨m.valid,m.le,by simp,fun _ => rfl⟩,by dsimp;decide⟩

theorem unit_ok (h : Valid v) (i : ℕ) (ok : c.Valid v.words) :
    Spent v c (v.unit i c) ∧ (v.unit i c).value < 2 :=
  unitFrom_ok i ok le_rfl (by have := h.budget ok;omega) _

theorem geometric_ok (h : Valid v) (i : ℕ) (ok : c.Valid v.words) (k f : ℕ) :
    (v.geometric i k c f).cur.Valid v.words ∧ (v.geometric i k c f).value ≤ k+v.budget c := by
  induction f generalizing c k with
  | zero => exact ⟨ok,Nat.le_add_right ..⟩
  | succ f ih =>
    have u := (unit_ok h i ok).1
    rw [Input.geometric];split
    · exact ⟨u.valid,Nat.le_add_right ..⟩
    · rename_i nz
      have a := u.strict (Bool.eq_true_of_not_eq_false (fun dead => nz (u.failed dead)))
      obtain ⟨b,d⟩ := ih u.valid (k+1)
      exact ⟨b,d.trans (by omega)⟩

theorem length_ok (h : Valid v) (i : ℕ) (ok : c.Valid v.words) :
    (v.lengthDraw i c).cur.Valid v.words ∧ (v.lengthDraw i c).value < B := by
  rw [Input.lengthDraw];split
  · exact ⟨ok,by dsimp;decide⟩
  obtain ⟨a,b⟩ := geometric_ok h i ok 0 (v.budget c+1)
  exact ⟨a,b.trans_lt (by have := h.budget ok;omega)⟩

theorem magnitude_ok (h : Valid v) (i : ℕ) (ok : r.cur.Valid v.words)
    (k : r.value ≤ 2^(63-v.scale)) :
    (v.magnitude i r).cur.Valid v.words ∧ (v.magnitude i r).value < B := by
  rw [Input.magnitude]
  split
  · by_cases z : v.bound = 0
    · rw [z,Input.below,ite_eq_left rfl];exact ⟨ok,by dsimp;decide⟩
    have b : v.bound+1 < B := by have := h.bound;omega
    have m := below_ok i ok (by omega : 2 ≤ v.bound+1) b
    exact ⟨m.1.valid,m.2.trans b⟩
  have l := h.scale
  have b := read_ok v i ok (by omega : v.scale ≤ 64)
  have a := Nat.mul_le_mul_right (2^v.scale) k
  rw [← pow_add,Nat.sub_add_cancel l] at a
  have u := Nat.pow_le_pow_right (by decide : 0 < 2) l
  exact ⟨b.1,by have := b.2.2.2.2;dsimp only;omega⟩

theorem proposed_lt (h : Valid v) (i : ℕ) (ok : c.Valid v.words)
    (k : (v.lengthDraw i c).value ≤ 2^(63-v.scale)) : v.proposed i c < B := by
  have m := (magnitude_ok h i (length_ok h i ok).1 k).2
  rw [Input.proposed,Input.signed];split
  · exact Nat.mod_lt _ (by decide)
  · exact m

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
