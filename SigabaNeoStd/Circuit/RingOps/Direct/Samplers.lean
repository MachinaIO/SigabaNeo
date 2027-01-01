import SigabaNeoStd.Circuit.Ops.Basic
import SigabaNeoStd.Circuit.RingOps.Direct.Ports
import SigabaNeoStd.Circuit.Direct.Population
import SigabaNeoStd.Circuit.Direct.Rotation

/-! Pointwise sampler certificates for every choice of coins. In particular,
a sampler may consume coins even when the result width is zero. -/
namespace SigabaNeo.Circuit.Direct.Kernels

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Lattices.Algo.NegaG
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {n k j i b : Nat}

theorem block_bit (cs : List Bool) (j : Nat) (hi : i < b) :
    SigabaNeo.CoinBlocks.bit (SigabaNeo.CoinBlocks.block b cs j) i = stream cs (b*j+i) := by
  simp [SigabaNeo.CoinBlocks.bit,SigabaNeo.CoinBlocks.block,List.getD,hi,stream]

theorem be_bit (cs : List Bool) (j : Nat) (hi : i < b) :
    (SigabaNeo.CoinBlocks.beVal b (SigabaNeo.CoinBlocks.block b cs j)).testBit i = stream cs (j*b+(b-1-i)) := by
  let bs := SigabaNeo.CoinBlocks.block b cs j
  have hl : bs.length = b := by simp [bs,SigabaNeo.CoinBlocks.block]
  have e : Component.bitsBE b (SigabaNeo.CoinBlocks.beVal b bs) = bs := by
    have h := CoinBlocks.beVal_eq_bitsVal bs
    rw [hl,← Ops.ofBits_eq_bitsVal] at h
    rw [h,← hl,Ops.bitsBE_ofBits]
  have h := congrArg (fun l => SigabaNeo.CoinBlocks.bit l (b-1-i)) e
  have he : SigabaNeo.CoinBlocks.bit (Component.bitsBE b (SigabaNeo.CoinBlocks.beVal b bs)) (b-1-i) =
      (SigabaNeo.CoinBlocks.beVal b bs).testBit i := by
    simp [SigabaNeo.CoinBlocks.bit,Component.bitsBE,List.getD,show b-1-i<b by omega,show b-1-(b-1-i)=i by omega]
  rw [he,block_bit cs j (by omega : b-1-i < b),Nat.mul_comm b j] at h
  exact h

theorem kernel_SampleU : HasKernel SampleU 3 := by
  intro ps hl
  match ps,hl with
  | [m,n,k],_ =>
    refine ⟨⟨sampleU (m*n) k,none⟩,rfl,?_⟩
    intro xs cs _ _
    change some [portOut (m*n) k ((sampleU (m*n) k).run (stream cs))] =
      some [sampleCoefs n k m k (uCoef k) cs]
    congr 2
    apply portOut_map (fun j => (uCoef k (SigabaNeo.CoinBlocks.block k cs j)).val)
    intro j hj i hi
    have raw : Raw ((reverseWords k).run (stream cs)) (j*k) (uCoef k (SigabaNeo.CoinBlocks.block k cs j)) := by
      refine ⟨_,SigabaNeo.CoinBlocks.beVal_lt _ _,?_,rfl⟩
      intro l hl
      rw [reverse_at _ _ hl,be_bit cs j hl]
    rw [Nat.zero_add]
    exact canonical_at raw hj i hi

private def wide (b k : Nat) :=
  seq (pair b (reverseWords b) (wires fun _ => .lit true)) (rem b k)

private theorem wide_at (cs : List Bool) (b k j : Nat) :
    At ((wide b k).run (Pin.read (stream cs) ∘ pins (j*b))) 0
      (floodCoef k b (SigabaNeo.CoinBlocks.block b cs j)) := by
  apply reduce_at (SigabaNeo.CoinBlocks.beVal_lt _ _)
  intro i hi
  rw [Nat.zero_add,be_bit _ _ hi]
  have hr := reverse_at (Pin.read (stream cs) ∘ pins (j*b)) 0 hi
  simpa only [Nat.zero_mul,Nat.zero_add,pin_read] using! hr

theorem kernel_SampleFlood : HasKernel SampleFlood 4 := by
  intro ps hl
  match ps,hl with
  | [m,n,k,b],_ =>
    refine ⟨⟨sampleWide (m*n) k b,none⟩,rfl,?_⟩
    intro xs cs _ _
    change some [portOut (m*n) k ((sampleWide (m*n) k b).run (stream cs))] =
      some [sampleCoefs n k m b (floodCoef k b) cs]
    congr 2
    apply portOut_map (fun j => (floodCoef k b (SigabaNeo.CoinBlocks.block b cs j)).val)
    intro j hj i hi
    rw [Nat.zero_add,sampleWide,batch_at _ _ _ j hj i hi]
    exact (wide_at cs b k j).bit i hi

private theorem cbd_at (cs : List Bool) (e k j : Nat) :
    At ((binary k (minusQ k) (Mersenne.count e k) (seq (wire e) (Mersenne.count e k))).run
      (Pin.read (stream cs) ∘ pins (2*e*j))) 0 (cbdCoef k e (SigabaNeo.CoinBlocks.block (2*e) cs j)) := by
  let x := Pin.read (stream cs) ∘ pins (2*e*j)
  let bs := SigabaNeo.CoinBlocks.block (2*e) cs j
  have ea (i : Fin e) : SigabaNeo.CoinBlocks.bit bs i = x i := block_bit cs j (by omega : i.val < 2*e)
  have eb (i : Fin e) : SigabaNeo.CoinBlocks.bit bs (e+i) = (wire e).run x i :=
    block_bit cs j (by omega : e+i.val < 2*e)
  have val : cbdCoef k e bs =
      ((Finset.univ.filter fun i : Fin e => x i).card : Z k) -
      ((Finset.univ.filter fun i : Fin e => (wire e).run x i).card : Z k) := by
    rw [cbdCoef,SigabaNeo.Lattices.RingSampler.cbdCoef]
    simp only [ea,eb]
    push_cast
    rfl
  rw [binary_run,seq_run,val]
  apply minus_at
  · exact (count_at e k x).map (by intro i hi;rw [Nat.zero_add,append_left hi])
  · exact (count_at e k ((wire e).run x)).map (by intro i hi;rw [append_right,Nat.zero_add])

theorem kernel_SampleCBD : HasKernel SampleCBD 4 := by
  intro ps hl
  match ps,hl with
  | [m,n,k,e],_ =>
    refine ⟨⟨sampleCBD (m*n) k e,none⟩,rfl,?_⟩
    intro xs cs _ _
    change some [portOut (m*n) k ((sampleCBD (m*n) k e).run (stream cs))] =
      some [sampleCoefs n k m (2*e) (cbdCoef k e) cs]
    congr 2
    apply portOut_map (fun j => (cbdCoef k e (SigabaNeo.CoinBlocks.block (2*e) cs j)).val)
    intro j hj i hi
    rw [Nat.zero_add,sampleCBD,batch_at _ _ _ j hj i hi]
    exact (cbd_at cs e k j).bit i hi

end SigabaNeo.Circuit.Direct.Kernels
