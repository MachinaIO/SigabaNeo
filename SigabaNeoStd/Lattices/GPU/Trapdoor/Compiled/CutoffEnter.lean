import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffSteps

/-!
# Argument bytes and the high-distance exit of the cutoff
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

open PtxSym.Block.Straight
open Mac (Site)

set_option exponentiation.threshold 1024

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet}
  {M N : Mem} {c : Site} {C : List PInstr} {s : Thread}

def bytes (offset x : ℕ) : Straight.File ℕ :=
  cells 4 (fun i => offset+i) (fun i => bits x (8*i) 8)

def arguments (r : ℕ) : Straight.File ℕ :=
  cells 32 id fun i => bits (Fixed.word r (i/4)) (8*(i%4)) 8

def join (x : ℕ) :=
  (AluOp.pack 24).apply [(AluOp.pack 16).apply [
    (AluOp.pack 8).apply [bits x 0 8,bits x 8 8],bits x 16 8],bits x 24 8]

theorem join_eq {x : ℕ} (h : x < 2^32) : join x = x := by
  change cat 24 (bits x 24 8) (cat 16 (bits x 16 8)
    (cat 8 (bits x 8 8) (bits x 0 8))) = x
  unfold cat bits
  omega

def inputReg (i : ℕ) : Reg := 91-i

def unpacked (w : ℕ → ℕ) := cells 8 inputReg w

def returned (w : ℕ → ℕ) := cells 6 (fun i => 93+i) w

private theorem enter_steps (r : ℕ) :
    let w := fun i => join (Fixed.word r i)
    Segment 0 39 (arguments r)
      ((92,(AluOp.setp .gt 32 false).apply [w 7,63])::(unpacked w ++ returned (fun _ => 0))) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

private theorem large (r : ℕ) :
    (AluOp.setp .gt 32 false).apply [Fixed.word r 7,63] =
      if 64 ≤ Fixed.word r 7 then 1 else 0 := by
  change (if Cmp.gt.on 32 false (Fixed.word r 7) 63 then 1 else 0) = _
  have hr := Fixed.word_lt r 7
  simp [Cmp.on,Cmp.test]
  split <;> split <;> omega

theorem enter (r : ℕ) (code : Regions c C) (hc : (P.env t).code = C)
    (h : Ready c s 0 (arguments r)) :
    ∃ z, Lane P t R M N s z blank ∧ Keep c s z ∧
      if 64 ≤ Fixed.word r 7 then Ready c z 1383 (returned fun _ => 0)
      else Ready c z 40 (unpacked (Fixed.word r)) := by
  have ev := enter_steps r
  have j : (fun i => join (Fixed.word r i)) = Fixed.word r :=
    funext fun i => join_eq (Fixed.word_lt _ _)
  dsimp only at ev
  rw [j,join_eq (Fixed.word_lt _ _),large] at ev
  obtain ⟨z,path,⟨safe,line,out⟩,keep⟩ :=
    code.input.run (R := R) (M := M) (N := N) hc ev h
  rw [known_append] at out
  refine ⟨z,path,keep,?_⟩
  split
  next hi =>
    rw [ite_eq_left hi] at line
    exact ⟨safe,line,out.2⟩
  next hi =>
    rw [ite_eq_right hi] at line
    exact ⟨safe,line,out.1⟩

theorem Keep.bucket {z : Thread} {bucket : ℕ} (g : Keep c s z)
    (h : Known s c.base (bytes 32 bucket)) : Known z c.base (bytes 32 bucket) := by
  rw [bytes,known_cells] at h ⊢
  intro i hi
  rw [g _ (Nat.add_lt_add_left (by omega : 32+i < 36) _)]
  exact h _ hi

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
