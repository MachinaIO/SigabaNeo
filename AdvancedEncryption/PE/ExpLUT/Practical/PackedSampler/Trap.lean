import PE.ExpLUT.Practical.PackedSampler.Butterfly

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

abbrev Master := ℕ → ℤ
def MasterOf (ms : Master) (I : Input calendar) :=
  ∀ (i : Fin M) (k : Fin K) (l : Coeff),
  ms ((i.val*K+k.val)*N+l.val) = (I.T i k l).valMinAbs

def canonicalMaster (I : Input calendar) : Master := fun a =>
  (I.T ⟨a/N/K%M,Nat.mod_lt _ (by decide)⟩ ⟨a/N%K,Nat.mod_lt _ (by decide)⟩
    ⟨a%N,Nat.mod_lt _ (by decide)⟩).valMinAbs

theorem master_layout (I : Input calendar) : MasterOf (canonicalMaster I) I := by
  intro i k l
  have hi := i.isLt;have hk := k.isLt;have hl := l.isLt
  unfold Coeff M K N at *
  unfold canonicalMaster
  have ha : ((i.val*30+k.val)*32768+l.val)/N/K%M=i.val := by unfold N K M;omega
  have hb : ((i.val*30+k.val)*32768+l.val)/N%K=k.val := by unfold N K;omega
  have hc : ((i.val*30+k.val)*32768+l.val)%N=l.val := by unfold N;omega
  simp only [K,N,M] at *
  simp only [ha,hb,hc];rfl

def chunk (a : ℕ) := a/128*128
def height (b : ℕ) := min 128 (M*K-b)
def toComplex (ms : Master) (b : ℕ) : RowC := fun i => realC (integer (ms (b*N+i)))
def forwardTrap (ms : Master) (b : ℕ) := fft false (toComplex ms b)

def transpose (rows : ℕ) (x : RowC) : Buffer := fun a =>
  write (x (a%rows*N+a/rows))

def cache (ms : Master) : Buffer := fun addr =>
  let slot := addr/(M*K)
  let a := addr%(M*K)
  let b := chunk a
  transpose (height b) (forwardTrap ms b) (slot*height b+(a-b))

theorem chunk_geometry (ha : a<M*K) :
    let b := chunk a
    let h := height b
    b≤a ∧ a-b<h ∧ 0<h ∧ h≤128 ∧ b+h≤M*K ∧
    a/128<63 ∧ (a/128<62 → h=128) ∧ (a/128=62 → h=14) := by
  unfold M K at ha;simp only [chunk,height,M,K];omega

theorem transpose_layout (hr : r<b) (hi : i<N) :
    let a := r*N+i
    let d := (a%N)*b+a/N
    d=i*b+r ∧ d<N*b ∧ d%b=r ∧ d/b=i ∧ d%b*N+d/b=a := by
  obtain ⟨he,hu⟩ := transpose_slot hr hi
  dsimp only at *
  rw [he] at hu
  rw [he,Nat.mul_comm i,Nat.mul_add_mod,Nat.mod_eq_of_lt hr,Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hr,add_zero]
  exact ⟨rfl,by rw [Nat.mul_comm b];exact hu,rfl,rfl,rfl⟩

def trapRow (I : Input calendar) (i : Fin M) (k : Fin K) (l : Coeff) :=
  realC (integer (I.T i k l).valMinAbs)

theorem trap_row {ms : Master} (h : MasterOf ms I)
    (i : Fin M) (k : Fin K) (l : Coeff) (hb : b≤ i.val*K+k.val) :
    forwardTrap ms b ((i.val*K+k.val-b)*N+l.val) =
      sequential 14 false (trapRow I i k) l := by
  apply fft_eq
  intro j
  rw [toComplex,← Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le hb,h];rfl

theorem cache_eq {ms : Master} (h : MasterOf ms I)
    (s : Coeff) (i : Fin M) (k : Fin K) :
    cache ms ((s.val*M+i.val)*K+k.val) = trapBuffer 14 I.T ((s.val*M+i.val)*K+k.val) := by
  have hu := rect_range i.isLt k.isLt
  obtain ⟨hb,hr,_,_⟩ := chunk_geometry hu
  have hd := (transpose_layout hr s.isLt)
  dsimp only at hd
  have h₁ : ((s.val*M+i.val)*K+k.val)/(M*K)=s.val := by unfold M K at *;omega
  have h₂ : ((s.val*M+i.val)*K+k.val)%(M*K)=i.val*K+k.val := by unfold M K at *;omega
  have hx := hd.2.2.2.2
  rw [hd.1] at hx
  simp only [cache,h₁,h₂,transpose,hx]
  rw [trap_row h i k s hb,trapBuffer,show (s.val*M+i.val)*K+k.val =
    trapAddr (p:=calendar) (s,i,k) by rfl,trap_inj.extend_apply]
  rfl

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
