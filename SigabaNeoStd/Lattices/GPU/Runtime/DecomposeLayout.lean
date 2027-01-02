import SigabaNeoStd.Lattices.GPU.Runtime.DecomposeArgs

namespace SigabaNeo.Lattices.GPU.Runtime.Decompose
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {d k j z : ℕ}

open Coord

namespace Valid

theorem limb (h : Valid v) (x : ℕ) : v.limb x < v.limbs := Nat.mod_lt _ h.limbs
theorem digit (h : Valid v) (x : ℕ) : v.digit x < v.digits := Nat.mod_lt _ h.digits
theorem column (h : Valid v) (x : ℕ) : v.column x < v.s.cols := Nat.mod_lt _ h.shape.cols
theorem block (h : Valid v) (hx : x < v.count) : v.block x < v.rows :=
  unpack (unpack (unpack (unpack hx h.shape.degree) h.limbs) h.shape.cols) h.digits

theorem owner (h : Valid v) (x : ℕ) (hx : x < v.count) : v.owner x < v.work := by
  have b := h.block hx
  cases sm : v.small
  · simp only [Input.rows,sm,Bool.false_eq_true,ite_false] at b
    simp only [Input.owner,sm,Bool.false_eq_true,ite_false]
    exact pack (pack (pack (unpack b h.retained) (h.column x))
      (Nat.mod_lt _ h.retained)) (h.shape.j x)
  · simp only [Input.rows,sm,ite_true] at b
    simp only [Input.owner,sm,ite_true]
    exact pack (pack (pack b (h.column x)) ((h.limb x).trans_eq (h.small sm))) (h.shape.j x)

theorem unpackOut (h : Valid v) (i : ℕ) (hd : d < v.digits) (hk : k < v.limbs) :
    v.block (v.dst i d k) = v.group i ∧ v.digit (v.dst i d k) = d ∧
      v.column (v.dst i d k) = v.col i ∧ v.limb (v.dst i d k) = k ∧
      v.s.j (v.dst i d k) = v.s.j i := by
  simp only [Input.block,Input.digit,Input.column,Input.limb,Input.dst,Input.offset,
    Shape.j,packedDiv _ (Nat.mod_lt i h.shape.degree),packedMod _ (Nat.mod_lt i h.shape.degree),
    packedDiv _ hk,packedMod _ hk,packedDiv _ (h.col i),packedMod _ (h.col i),
    packedDiv _ hd,packedMod _ hd,true_and]

theorem recover (h : Valid v) (i : ℕ) (hd : d < v.digits) (lo : v.first i ≤ k)
    (hi : k < v.stop i) : v.owner (v.dst i d k) = i := by
  obtain ⟨a,_,c,l,j⟩ := h.unpackOut i hd (hi.trans_le (h.range i).2)
  rw [Input.owner,a,c,l,j]
  have eq : (v.row i*v.s.cols+v.col i)*v.retained+v.r i = i/v.s.degree := by
    rw [Input.row,Input.col,Nat.div_add_mod',Input.poly,Input.r,Nat.div_add_mod']
  cases sm : v.small
  · simp only [Input.group,sm,Bool.false_eq_true,ite_false,packedDiv _ (h.r i),
      packedMod _ (h.r i),eq,Shape.j,Nat.div_add_mod']
  · simp only [Input.first,Input.stop,sm,ite_true] at lo hi
    simp only [Input.group,sm,ite_true,show k = v.r i by omega,eq,Shape.j,Nat.div_add_mod']

theorem coverage (h : Valid v) (x : ℕ) :
    v.first (v.owner x) ≤ v.limb x ∧ v.limb x < v.stop (v.owner x) ∧
      v.dst (v.owner x) (v.digit x) (v.limb x) = x := by
  have identity : (((v.block x*v.digits+v.digit x)*v.s.cols+v.column x)*v.limbs+v.limb x)*
      v.s.degree+v.s.j x = x := by
    simp only [Input.block,Input.digit,Input.column,Input.limb,Shape.j,Nat.div_add_mod']
  cases sm : v.small
  · refine ⟨by simp [Input.first,sm],by simpa [Input.stop,sm] using h.limb x,?_⟩
    have r := Nat.mod_lt (v.block x) h.retained
    simp only [Input.dst,Input.offset,Input.group,Input.row,Input.r,Input.poly,Input.col,
      Input.owner,sm,Bool.false_eq_true,ite_false,Shape.j,
      packedDiv _ (Nat.mod_lt x h.shape.degree),packedMod _ (Nat.mod_lt x h.shape.degree),
      packedDiv _ r,packedMod _ r,packedDiv _ (h.column x),packedMod _ (h.column x),
      Nat.div_add_mod']
    exact identity
  · have r := (h.limb x).trans_eq (h.small sm)
    simp only [Input.first,Input.stop,Input.dst,Input.offset,Input.group,Input.row,Input.r,
      Input.poly,Input.col,Input.owner,sm,ite_true,Shape.j,
      packedDiv _ (Nat.mod_lt x h.shape.degree),packedMod _ (Nat.mod_lt x h.shape.degree),
      packedDiv _ r,packedMod _ r,packedDiv _ (h.column x),packedMod _ (h.column x),
      le_refl,Nat.lt_succ_self,true_and]
    exact identity

end Valid

/-- Lexicographic prefix of the output words belonging to job i. -/
def written (v : Input) (i d k x : ℕ) :=
  x < v.count ∧ v.owner x = i ∧ (v.digit x < d ∨ v.digit x = d ∧ v.limb x < k)

theorem first (h : Valid v) (i d x : ℕ) :
    written v i d (v.first i) x → written v i d 0 x := by
  rintro ⟨b,e,z⟩
  have a := (h.coverage x).1
  rw [e] at a
  exact ⟨b,e,by omega⟩

theorem step (h : Valid v) (i d k x : ℕ) :
    written v i d (k+1) x → x = v.dst i d k ∨ written v i d k x := by
  rintro ⟨b,e,z⟩
  by_cases q : v.digit x = d ∧ v.limb x = k
  · left
    have a := (h.coverage x).2.2
    rw [e,q.1,q.2] at a
    exact a.symm
  exact .inr ⟨b,e,by omega⟩

theorem next (h : Valid v) (i d x : ℕ) :
    written v i (d+1) 0 x → written v i d (v.stop i) x := by
  rintro ⟨b,e,z⟩
  have a := (h.coverage x).2.1
  rw [e] at a
  exact ⟨b,e,by omega⟩

end SigabaNeo.Lattices.GPU.Runtime.Decompose
