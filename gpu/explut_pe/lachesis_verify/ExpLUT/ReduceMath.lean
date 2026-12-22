import ExpLUT.ReduceCode

/-! Certified quotient and remainder by twelve and the two absolute compact source formulas. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Projection
open MulStage (MulUpdate)
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


def narrow (k : Nat) := AluOp.apply (.cvt 16 32 false) [k]
def quot12 (k : Nat) := AluOp.apply (.shr 32 false)
  [AluOp.apply (.mulWide 16 false) [AluOp.apply (.and 16) [narrow k,255],43691],19]
def mod12 (k : Nat) := AluOp.apply (.and 64) [AluOp.apply (.cvt 64 16 false)
  [AluOp.apply (.sub 16) [narrow k,AluOp.apply (.mulLo 16) [narrow (quot12 k),12]]],255]
def offsetPTX (p : Column) := AluOp.apply (.mulWide 32 true)
  [AluOp.apply (.add 32) [p.work.index,quot12 p.k],1024]
def sourcePTX (p : Column) := AluOp.apply .selp [
  add (add (add p.pk (lo p.row 2359296)) (offsetPTX p)) 370688,
  add (add p.ct (offsetPTX p)) 185344,AluOp.apply (.setp .eq 64 true) [p.ct,0]]

end Projection
open Projection

theorem reduction_index (k : Nat) (hk : k < 24) : quot12 k=k/12 ∧ mod12 k=k%12 := by
  interval_cases k <;> exact ⟨rfl,rfl⟩

private theorem reduction_flag {x : Nat} (hx : x < B) :
    AluOp.apply (.setp .eq 64 true) [x,0] = if x=0 then 1 else 0 := by
  unfold B at hx
  simp [AluOp.apply,Cmp.on,Cmp.test,toInt]
  split_ifs <;> omega

private theorem addressWord {a b c d : Nat} (h : a+b*c+d+370688 < B) :
    add (add (add a (lo b c)) d) 370688 = a+b*c+d+370688 := by
  unfold add lo
  simp only [AluOp.apply,Nat.add_mod_mod,Nat.mod_add_mod]
  exact Nat.mod_eq_of_lt h

private theorem addressCT {a b : Nat} (h : a+b+185344 < B) :
    add (add a b) 185344 = a+b+185344 := by
  unfold add
  simp only [AluOp.apply,Nat.mod_add_mod]
  exact Nat.mod_eq_of_lt h

private theorem offset_ok (x y : Nat) (hx : x < 2^30) (hy : y < 2) :
    AluOp.apply (.mulWide 32 true) [AluOp.apply (.add 32) [x,y],1024] = (x+y)*1024 := by
  change ofInt 64 (toInt 32 ((x+y)%2^32) * 1024) = _
  unfold ofInt toInt
  split <;> omega

private theorem pickLeft (x y : Nat) : AluOp.apply .selp [x,y,1] = x := rfl
private theorem pickRight (x y : Nat) : AluOp.apply .selp [x,y,0] = y := rfl

theorem reduction_source {p : Column} (valid : p.Valid) : sourcePTX p = p.poly := by
  obtain ⟨ok,eq,small,limit⟩ := valid
  have hk := ok.k
  have off : offsetPTX p = p.offset4 := by
    rw [offsetPTX,(reduction_index _ hk).1]
    exact offset_ok _ _ limit (by omega)
  have flag := reduction_flag small
  have room := ok.src
  rw [eq,Column.source] at room
  rw [sourcePTX,off,flag,eq,Column.source]
  split
  · rename_i h; rw [ite_eq_left h] at room
    rw [pickLeft]
    exact addressWord (by omega)
  · rename_i h; rw [ite_eq_right h] at room
    rw [pickRight]
    exact addressCT (by omega)

#print axioms reduction_index
#print axioms reduction_source
end ExpLUT
