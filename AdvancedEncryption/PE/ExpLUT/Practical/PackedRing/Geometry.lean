import PE.ExpLUT.Practical.PackedRing.Layers

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
/-- Block, shared-memory and logical thread indices inside one tower. -/
def address (high : Bool) (b k : ℕ) :=
  if high then b*16+(k>>>4)*256+(k &&& 15) else b*2048+k

def owner (high : Bool) (i : ℕ) :=
  if high then (i%256/16,i/256*16+i%16) else (i/2048,i%2048)

theorem owner_addr (high : Bool) (hb : b < 16) (hk : k < 2048) :
    address high b k < N ∧ owner high (address high b k) = (b,k) := by
  cases high <;> simp only [address,owner,N,Bool.false_eq_true,ite_false,ite_true,
    Nat.shiftRight_eq_div_pow,show 15=2^4-1 by rfl,Nat.and_two_pow_sub_one_eq_mod,Prod.mk.injEq] <;> omega

theorem addr_owner (high : Bool) (hi : i < N) :
    (owner high i).1 < 16 ∧ (owner high i).2 < 2048 ∧
      address high (owner high i).1 (owner high i).2 = i := by
  unfold N at hi
  cases high <;> simp only [owner,address,Bool.false_eq_true,ite_false,ite_true,
    Nat.shiftRight_eq_div_pow,show 15=2^4-1 by rfl,Nat.and_two_pow_sub_one_eq_mod] <;> omega

def levels (high : Bool) := if high then 7 else 8
def localLog (high : Bool) (l : ℕ) := l+if high then 4 else 0
def globalLog (high : Bool) (l : ℕ) := l+if high then 8 else 0
def depth (high : Bool) (l : ℕ) := levels high-1-l+if high then 0 else 7
def lowIndex (h j : ℕ) := 2*j-(j &&& (2^h-1))
def group (high : Bool) (b l k : ℕ) :=
  (if high then k else b*2048+k)/(2*2^localLog high l)

theorem logs {high : Bool} {l : ℕ} (hl : l < levels high) :
    localLog high l ≤ 10 ∧ globalLog high l < 15 ∧
    depth high l = 14-globalLog high l := by
  cases high <;> simp [levels,localLog,globalLog,depth] at * <;> omega

theorem pair_index (hh : k ≤ 10) (hj : j < 1024) :
    lowIndex k j < 2048 ∧ lowIndex k j + 2^k < 2048 ∧
    lowIndex k j % 2^(k+1) < 2^k ∧ (lowIndex k j / 2^(k+1))*2^k+lowIndex k j%2^k=j := by
  rw [lowIndex,Nat.and_two_pow_sub_one_eq_mod]
  interval_cases k <;> omega

def thread (h i : ℕ) := i/2^(h+1)*2^h+i%2^h

theorem pair_owner (hh : k ≤ 10) (hi : i < 2048) :
    thread k i < 1024 ∧
      (i = lowIndex k (thread k i) ∨ i = lowIndex k (thread k i)+2^k) := by
  rw [thread,lowIndex,Nat.and_two_pow_sub_one_eq_mod]
  interval_cases k <;> omega

theorem single_writer (hh : k ≤ 10) (hj : j < 1024)
    (hw : i = lowIndex k j ∨ i = lowIndex k j + 2^k) :
    thread k i = j := by
  unfold thread lowIndex at *
  rw [Nat.and_two_pow_sub_one_eq_mod] at hw
  interval_cases k <;> omega

theorem strides (hj : j < 1024) :
    j%256 < 256 ∧ j/256 < 4 ∧ j%256+256*(j/256) = j := by omega

theorem load_strides (hj : j < 2048) :
    j%256 < 256 ∧ j/256 < 8 ∧ j%256+256*(j/256) = j := by omega

theorem group_index {high : Bool} {l : ℕ} (hl : l < levels high)
    (hb : b < 16) (hk : k < 2048) (he : k%2^(localLog high l+1) < 2^localLog high l) :
    let g := group high b l k
    let s := globalLog high l
    let i := address high b k
    g < 2^depth high l ∧ i = base s g + i%2^s ∧
      address high b (k+2^localLog high l) = i+2^s := by
  cases high <;>
    simp only [levels,group,depth,address,localLog,globalLog,base,Bool.false_eq_true,ite_false,ite_true,
      Nat.shiftRight_eq_div_pow,show 15=2^4-1 by rfl,Nat.and_two_pow_sub_one_eq_mod] at * <;>
    interval_cases l <;> omega

def gpuExponent (high : Bool) (b l k : ℕ) :=
  rev 32 ((1 <<< depth high l) + group high b l k) >>> 17

theorem gpu_exp {high : Bool} {l : ℕ} (hl : l < levels high)
    (hg : group high b l k < 2^depth high l) :
    gpuExponent high b l k = exponent (14-globalLog high l) (group high b l k) ∧
    0 < gpuExponent high b l k ∧ gpuExponent high b l k < N := by
  obtain ⟨_,hs,hd⟩ := logs hl
  have hp : 2^depth high l + group high b l k < 32768 := by
    have hu : 2^depth high l ≤ 2^14 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [gpuExponent,Nat.shiftLeft_eq,one_mul,brev32,Nat.mod_eq_of_lt hp,← hd]
  exact ⟨rfl,exp_range (k := globalLog high l) (by omega) hg⟩

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
