import PE.ExpLUT.Practical.PackedSampler.Base

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

/-- A finite prefix and a sequential anonymous file. Positions are
in objects, before multiplication by sizeof(Z). -/
structure Backing (α : Type) where
  ram : ℕ → α
  disk : ℕ → α

variable {α : Type}
def splitAt (resident pos size : ℕ) := if pos<resident then min size (resident-pos) else 0

def loc (resident pos size i : ℕ) : Bool × ℕ :=
  let m := splitAt resident pos size
  if i<m then (true,pos+i) else (false,pos-resident+(i-m))

def select (v : Backing α) (p : Bool × ℕ) := if p.1 then v.ram p.2 else v.disk p.2
def backing (resident : ℕ) (f : ℕ → α) : Backing α :=
  ⟨f,fun i => f (resident+i)⟩

theorem slot_position (resident pos : ℕ) (hi : i<n) :
    loc resident pos n i =
      if pos+i<resident then (true,pos+i) else (false,pos+i-resident) := by
  simp only [loc,splitAt]
  split_ifs <;> first | rfl | omega | exact Prod.ext rfl (by dsimp;omega)

theorem slot_distinct (resident : ℕ) (hi : i<n) (hj : j<m)
    (h : loc resident a n i = loc resident b m j) : a+i=b+j := by
  rw [slot_position _ _ hi,slot_position _ _ hj] at h
  split_ifs at h <;> simp at h <;> omega

theorem sequential_copy (resident pos : ℕ) (f : ℕ → α) (hi : i<n) :
    select (backing resident f) (loc resident pos n i) = f (pos+i) := by
  rw [slot_position _ _ hi]
  split
  · rfl
  · simp only [backing,select,Bool.false_eq_true,ite_false,Nat.add_sub_of_le (by omega : resident≤pos+i)]

theorem prefix_bounds (h : a≤n) (hu : p+m≤n) :
    let r := splitAt a p m
    r≤m ∧ (0<r → p+r≤a) ∧ (m-r>0 → p+r≥a) ∧
    p-a+(m-r)=p+m-a ∧ p-a+(m-r)≤n-a := by
  unfold splitAt;split <;> omega

theorem stream_bounds (h : k<c) (hn : 0<n) :
    k*n+n≤c*n ∧ k*n+n=(k+1)*n ∧ k*n<c*n := by
  have ht := Nat.mul_le_mul_right n h
  rw [Nat.succ_mul] at ht
  rw [Nat.succ_mul];omega

def lowerResident (split spill : Bool) :=
  if split then min (25*2^30/32) (N*triangle) else if spill then 0 else N*triangle

theorem store_sizes :
    N*triangle*32=36957061120 ∧ N*M*K*32=8336179200 ∧
    N*triangle*32+N*M*K*32=45293240320 ∧
    256*W*N*8=19797114880 ∧
    N*triangle*32-25*2^30+256*W*N*8<31*2^30 ∧
    128*(tile*triangle)=N*triangle ∧ 32*(8*W*N)=256*W*N := by decide

theorem tile_cover (hr : r<128) (hi : i<tile*triangle) :
    let pos := r*(tile*triangle)
    pos+tile*triangle≤N*triangle ∧ pos+i<N*triangle ∧
    (pos+i)/(tile*triangle)=r ∧ (pos+i)%(tile*triangle)=i := by
  unfold tile triangle N at *;omega

theorem anchor_cover (hr : r<256) (hi : i<W*N) :
    r*(W*N)+W*N≤256*W*N ∧ (r/8)*(8*W*N)+(r%8)*(W*N)+i=r*(W*N)+i ∧
    r*(W*N)+i<256*W*N := by unfold N W at *;omega

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
