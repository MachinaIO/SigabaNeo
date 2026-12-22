import PE.ExpLUT.Practical.CircuitUniformSwitchLoad

/-! A forward jump is unary in the loader format. Within each of the
six levels, the skipped subblocks are disjoint. This gives a linear
serialized length even for a chain of unary tests. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Switch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

open Turing.MultiTapeTM
open Wiring (Tick Script Field get getCode send right left mark mark_read)
variable {i j n r m t k u : ℕ} {x y z o : List Bool}

open Batch (Query Mode encMode)
open Portable (Shape encShape)
open Wiring (script count pins)
open FinitePE BlockSampler

variable {p q : Code}
abbrev size (p : Code) := (encCode p).length

theorem join (p q : Code) : size (p++q) = size p + size q := by
  simp only [size,encCode,length_encList,List.map_append,List.sum_append]

theorem size_op (a : Op) (p : Code) : size (a :: p) = (4*a.1+11) + size p := by
  have h : (Wiring.encTick a.2).length = 4 := by
    rcases a with ⟨_,⟨_|_|_,_|(_|_)⟩⟩ <;> rfl
  simp only [size,encCode,length_encList,List.map_cons,List.sum_cons,encOp,length_encPair,
    encUnary_apply,List.length_replicate,h]
  omega

def Short (d : ℕ) (p : Code) := size p ≤ d*p.length
variable {d : ℕ}

theorem short_leaf (s : Script) : Short 19 (leaf s) := by
  induction s with
  | nil => change 15 ≤ 19*1; decide
  | cons a s ih =>
    change size (tick a :: leaf s) ≤ 19*(tick a :: leaf s).length
    rw [size_op,List.length_cons]
    change 4*0+11+size (leaf s) ≤ _
    unfold Short at ih
    omega

theorem short_join (v : Short d p) (w : Short d q) : Short d (p++q) := by
  unfold Short
  rw [join,List.length_append,Nat.mul_add]
  exact Nat.add_le_add v w

theorem raise (v : Short d p) : Short (d+4) p :=
  Nat.le_trans v (Nat.mul_le_mul_right _ (by omega))

theorem head (hd : 19 ≤ d) (v : Short d p) :
    Short (d+4) (branch p.length :: p) := by
  unfold Short at *
  rw [size_op,List.length_cons,Nat.mul_add,Nat.add_mul]
  show 4*(p.length+2)+11+_ ≤ _
  omega

theorem short_fork (hd : 19 ≤ d) (v : Short d p) (w : Short d q) :
    Short (d+4) (fork p q) := short_join (head hd v) (raise w)

theorem short_pair (hd : 19 ≤ d) {F : Mode → Code} (v : ∀ i, Short d (F i)) :
    Short (d+4+4) (pairRead F) :=
  short_fork (by omega) (short_fork hd (v _) (v _)) (short_fork hd (v _) (v _))

theorem short_choose (hd : 19 ≤ d) {F : ℕ → Code} (v : ∀ i, Short d (F i)) :
    Short (d+4) (choose n F) := by
  unfold choose
  generalize List.range (n+1) = l
  induction l with
  | nil =>
    change 15 ≤ (d+4)*1
    omega
  | cons i l ih =>
    rw [List.flatMap_cons,List.append_assoc]
    exact short_join (head hd (v i)) ih

theorem short (b : Board) (n : ℕ) : size (program b n) ≤ 43*(program b n).length := by
  unfold program
  exact short_pair (d := 35) (by decide) fun _ => short_pair (d := 27) (by decide) fun _ =>
    short_choose (d := 23) (by decide) fun _ => short_choose (d := 19) (by decide) fun _ =>
      short_leaf _

end ExpLUTSaved.Uniform.Switch
