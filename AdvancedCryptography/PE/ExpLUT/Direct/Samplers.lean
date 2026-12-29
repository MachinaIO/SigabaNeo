import SigabaNeoStd.Circuit.Ops.Basic
import PE.ExpLUT.Direct.Ports
import PE.ExpLUT.Impl.SampCommon
import SigabaNeoStd.Circuit.Direct.Population
import SigabaNeoStd.Circuit.Direct.Rotation

/-! Pointwise sampler certificates for every choice of coins. In particular,
a sampler may consume coins even when the result width is zero. -/
namespace AdvancedCryptography.ExpLUT.Arch.NAND
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Lattices.Algo.NegaG
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {n k j i b : Nat}

theorem block_bit (cs : List Bool) (j : Nat) (hi : i < b) :
    Samplers.bit (Samplers.block b cs j) i = stream cs (b*j+i) := by
  simp [Samplers.bit,Samplers.block,List.getD,hi,stream]

theorem be_bit (cs : List Bool) (j : Nat) (hi : i < b) :
    (Samplers.beVal b (Samplers.block b cs j)).testBit i = stream cs (j*b+(b-1-i)) := by
  let bs := Samplers.block b cs j
  have hl : bs.length = b := by simp [bs,Samplers.block]
  have e : Component.bitsBE b (Samplers.beVal b bs) = bs := by
    have h := beVal_eq_bitsVal bs
    rw [hl,← Ops.ofBits_eq_bitsVal] at h
    rw [h,← hl,Ops.bitsBE_ofBits]
  have h := congrArg (fun l => Samplers.bit l (b-1-i)) e
  have he : Samplers.bit (Component.bitsBE b (Samplers.beVal b bs)) (b-1-i) =
      (Samplers.beVal b bs).testBit i := by
    simp [Samplers.bit,Component.bitsBE,List.getD,show b-1-i<b by omega,show b-1-(b-1-i)=i by omega]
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
    apply portOut_map (fun j => (uCoef k (Samplers.block k cs j)).val)
    intro j hj i hi
    have raw : Raw ((reverseWords k).run (stream cs)) (j*k) (uCoef k (Samplers.block k cs j)) := by
      refine ⟨_,Samplers.beVal_lt _ _,?_,rfl⟩
      intro l hl
      rw [reverse_at _ _ hl,be_bit cs j hl]
    rw [Nat.zero_add]
    exact canonical_at raw hj i hi

private def wide (b k : Nat) :=
  seq (pair b (reverseWords b) (wires fun _ => .lit true)) (rem b k)

private theorem wide_at (cs : List Bool) (b k j : Nat) :
    At ((wide b k).run (Pin.read (stream cs) ∘ pins (j*b))) 0
      (floodCoef k b (Samplers.block b cs j)) := by
  apply reduce_at (Samplers.beVal_lt _ _)
  intro i hi
  rw [Nat.zero_add,be_bit _ _ hi]
  have hr := reverse_at (Pin.read (stream cs) ∘ pins (j*b)) 0 hi
  simpa only [Nat.zero_mul,Nat.zero_add,pin_read] using! hr

private theorem box_at (cs : List Bool) (b k j : Nat) :
    At ((binary k (minusQ k) (wide b k) (wires fun i => .lit (k > 1 ∧ i = (b-1)%k))).run
      (Pin.read (stream cs) ∘ pins (j*b))) 0 (boxCoef k b (Samplers.block b cs j)) := by
  have e : boxCoef k b (Samplers.block b cs j) =
      floodCoef k b (Samplers.block b cs j) - 2^(b-1) := by
    unfold boxCoef floodCoef
    push_cast
    rfl
  rw [e,binary_run]
  apply minus_at
  · exact (wide_at cs b k j).map (by intro i hi;rw [Nat.zero_add,append_left hi])
  · intro i hi
    rw [append_right,pow_bit _ hi]
    rfl

theorem kernel_SampleFlood : HasKernel SampleFlood 4 := by
  intro ps hl
  match ps,hl with
  | [m,n,k,b],_ =>
    refine ⟨⟨sampleWide (m*n) k b false,none⟩,rfl,?_⟩
    intro xs cs _ _
    change some [portOut (m*n) k ((sampleWide (m*n) k b false).run (stream cs))] =
      some [sampleCoefs n k m b (floodCoef k b) cs]
    congr 2
    apply portOut_map (fun j => (floodCoef k b (Samplers.block b cs j)).val)
    intro j hj i hi
    rw [Nat.zero_add,sampleWide,batch_at _ _ _ j hj i hi]
    exact (wide_at cs b k j).bit i hi

theorem kernel_SampleBox : HasKernel SampleBox 4 := by
  intro ps hl
  match ps,hl with
  | [m,n,k,b],_ =>
    refine ⟨⟨sampleWide (m*n) k b true,none⟩,rfl,?_⟩
    intro xs cs _ _
    change some [portOut (m*n) k ((sampleWide (m*n) k b true).run (stream cs))] =
      some [sampleCoefs n k m b (boxCoef k b) cs]
    congr 2
    apply portOut_map (fun j => (boxCoef k b (Samplers.block b cs j)).val)
    intro j hj i hi
    rw [Nat.zero_add,sampleWide,batch_at _ _ _ j hj i hi]
    exact (box_at cs b k j).bit i hi

private theorem cbd_at (cs : List Bool) (e k j : Nat) :
    At ((binary k (minusQ k) (Mersenne.count e k) (seq (wire e) (Mersenne.count e k))).run
      (Pin.read (stream cs) ∘ pins (2*e*j))) 0 (cbdCoef k e (Samplers.block (2*e) cs j)) := by
  let x := Pin.read (stream cs) ∘ pins (2*e*j)
  let bs := Samplers.block (2*e) cs j
  have ea (i : Fin e) : Samplers.bit bs i = x i := block_bit cs j (by omega : i.val < 2*e)
  have eb (i : Fin e) : Samplers.bit bs (e+i) = (wire e).run x i :=
    block_bit cs j (by omega : e+i.val < 2*e)
  have val : cbdCoef k e bs =
      ((Finset.univ.filter fun i : Fin e => x i).card : Z k) -
      ((Finset.univ.filter fun i : Fin e => (wire e).run x i).card : Z k) := by
    rw [cbdCoef,Samplers.cbdCoef]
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
    apply portOut_map (fun j => (cbdCoef k e (Samplers.block (2*e) cs j)).val)
    intro j hj i hi
    rw [Nat.zero_add,sampleCBD,batch_at _ _ _ j hj i hi]
    exact (cbd_at cs e k j).bit i hi

end AdvancedCryptography.ExpLUT.Arch.NAND
