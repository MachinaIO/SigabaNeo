import PE.ExpLUT.Practical.CircuitUniformPriority

/-! Apply the scheduler to the indexed extension layout. Each independent
slot uses the actual 128-triple acceptance and cutoff network. The reserved
anchor region stays at the original physical offset. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

open Cslib.Probability FinitePE BlockSampler PreimageSampling
open ExpLUTSaved.EncNet (Frame)
open ExpLUTSaved.KeyNet (input stage work)
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet

namespace Indexed
variable {p : Params}

def front (p : Params) := Extension.slots p * Extension.width
def size (p : Params) := Extension.allocated p 0
def loc (p : Params) (j : ℕ) : Location (size p) := fun i =>
  if i.val < front p then j*front p+i.val+(if j = 0 then 0 else Extension.gap p) else i.val

theorem size_eq : size p = front p + Extension.gap p := by
  simp [size,front,Extension.allocated,Extension.tapeBits]

theorem loc_lt (r j : ℕ) (e : j ≤ r) : At (Extension.allocated p r) (loc p j) := by
  intro i
  have b := i.isLt.trans_le size_eq.le
  have l := Nat.mul_le_mul_right (front p) e
  change _ < (r+1)*front p+Extension.gap p
  rw [Nat.succ_mul]
  unfold loc
  split_ifs <;> omega

def offset (i : Fin (Extension.slots p)) := i.val*Extension.width

theorem bound (i : Fin (Extension.slots p)) : offset i + Extension.width ≤ front p := by
  rw [offset,front,←Nat.succ_mul]
  exact Nat.mul_le_mul_right _ i.isLt

def pos (i : Fin (Extension.slots p)) (j : Fin Extension.width) : Fin (size p) :=
  ⟨offset i+j.val,by rw [size_eq]; have := bound i; omega⟩

def candidate (p : Params) (a : Extension.Profile) :=
  Extension.readCandidate a (Extension.encode p)

def flags (p : Params) (a : Extension.Profile) : Flags (size p) :=
  fun _ w i => if i.val < front p then
    (candidate p a (Extension.slice w (i.val / Extension.width * Extension.width) Extension.width)).isSome
    else false

theorem flag_pos (a : Extension.Profile) (x : List Bool) (v : Word (size p))
    (i : Fin (Extension.slots p)) (j : Fin Extension.width) :
    flags p a x (List.ofFn v) (pos i j) = (candidate p a (block (pos i) v)).isSome := by
  have l : (pos i j).val < front p := by
    change offset i+j.val < _
    have := bound i
    omega
  rw [flags,ite_eq_left l,show (pos i j).val / Extension.width = i.val from
    off_add _ _ _ j.isLt,slice_block (start := i.val*Extension.width) (pos i) (fun _ => rfl)]

theorem pos_pick (i : Fin (Extension.slots p)) (j : ℕ) (w : List Bool) :
    block (pos i) (pick w (loc p j)) =
      Extension.slice w (Extension.offset (Extension.slots p) (Extension.gap p) i.val j)
        Extension.width := by
  funext l
  have e : (pos i l).val < front p := by
    change offset i+l.val < _
    have := bound i
    omega
  rw [block,pick,loc,ite_eq_left e]
  simp only [Extension.slice,List.getD_eq_getElem?_getD,Extension.offset,pos,offset,front]
  congr 2
  omega

theorem first_one {α : Type} (x : Fin 1 → Option α) : Extension.first 1 x = x 0 := by
  rw [Extension.first]; cases x 0 <;> rfl

theorem selected (a : Extension.Profile) (r : ℕ) (x w : List Bool) :
    Extension.indexed a (Extension.encode p) (Extension.slots p) (Extension.gap p) 0
      (List.ofFn (best (flags p a) x w (loc p) r)) =
    Extension.indexed a (Extension.encode p) (Extension.slots p) (Extension.gap p) r w := by
  unfold Extension.indexed
  apply Prod.ext
  · dsimp only
    apply congrArg gather
    funext i
    have k := best_block (f := flags p a) (a := x) (w := w) (d := loc p)
      (pos i) (candidate p a) (fun j => flag_pos a x _ i) r
    have e : Extension.offset (Extension.slots p) (Extension.gap p) i.val 0 = offset i := by
      simp [Extension.offset,offset]
    rw [first_one,Fin.val_zero,e,slice_block (pos i) (fun _ => rfl)]
    simp only [pos_pick,candidate] at k
    exact k
  · dsimp only
    apply congrArg List.ofFn
    funext i
    have l : front p + i.val < size p := by rw [size_eq]; omega
    let j : Fin (size p) := ⟨front p+i.val,l⟩
    have b : ∀ c, pick w (loc p c) j = w[j.val]?.getD false := by
      intro c; simp [pick,loc,j]
    have g := best_fixed (f := flags p a) (a := x) j _ b r
    have u : (List.ofFn (best (flags p a) x w (loc p) r)).getD j.val false = w.getD j.val false := by
      simpa [List.getD,j.isLt] using g
    exact u

end Indexed
end ExpLUTSaved.Uniform.Batch
