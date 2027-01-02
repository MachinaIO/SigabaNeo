import SigabaNeoStd.Circuit.RingOps.Direct.Gaussian.Attempt

/-! The Gaussian sampler for every choice of coins. The scan keeps the sign
and the magnitude of the first accepted attempt. A single reduction then
gives the coefficient modulo 2^K - 1. All sizes may be zero. -/
namespace SigabaNeo.Circuit.Direct.Kernels

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Lattices.Algo.NegaG
open SigabaNeo.Lattices.Trapdoor.MP12
open Block Mersenne Compiler
open SigabaNeo.Tape (bitsVal bitsVal_lt)
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem readAttempts_step (x t : Nat) (l : List Bool) (p : Nat) :
    Dyadic.readAttempts x (t+1) (l.drop (p*Dyadic.attemptBits x)) =
      match Dyadic.attemptVal x ((l.drop (p*Dyadic.attemptBits x)).take (Dyadic.attemptBits x)) with
      | some z => z
      | none => Dyadic.readAttempts x t (l.drop ((p+1)*Dyadic.attemptBits x)) := by
  rw [Dyadic.readAttempts,List.drop_drop,Nat.add_mul,Nat.one_mul]
  rfl

theorem choose_bit (x : Nat) (u : Bus) (i : Nat) (hi : i < 1+gaussMagnitude x) :
    (gaussChoose x).run u i =
      if (gaussAccept x).run (fun j => u (1+gaussMagnitude x+j)) 0 then
        (Pin.read (fun j => u (1+gaussMagnitude x+j)) ∘
          append 1 (pins 0) (bigEndian 1 (gaussMagnitude x))) i
      else u i := by
  change (seq _ (mux (1+gaussMagnitude x))).run u i = _
  rw [seq_run,mux_bit _ _ hi,pair_run,pair_run,append_left (by decide : 0 < 1),seq_run,wire_run,
    append_right,append_left hi,Nat.add_assoc,append_right,append_right,wire_id,seq_run,
    wire_run,wires_run]

/-- The sign and the magnitude selected among all the attempts of one tape. -/
theorem pick_at (x : Nat) (ct : List Bool) (c : Bus) (hl : ct.length = Dyadic.tapeBits x)
    (hc : ∀ i < Dyadic.tapeBits x, c i = stream ct i) :
    ∃ (s : Bool) (m : Nat), m < 2^Dyadic.magnitudeBits x ∧ (gaussPick x).run c 0 = s ∧
      (∀ i < Dyadic.magnitudeBits x, (gaussPick x).run c (1+i) = m.testBit i) ∧
      (if s then -1-(m : ℤ) else (m : ℤ)) = Dyadic.readTape x ct := by
  have hT : Dyadic.tapeBits x = 8*x*x*Dyadic.attemptBits x := rfl
  have hA : Dyadic.attemptBits x = 1+Dyadic.magnitudeBits x+x*Dyadic.testBits x := rfl
  have h := fold_invariant (8*x*x) (1+Dyadic.magnitudeBits x) (constant 0)
    (fun j => pins ((8*x*x-1-j)*Dyadic.attemptBits x)) (gaussChoose x) c
    (fun t y => t ≤ 8*x*x → ∃ (s : Bool) (m : Nat), m < 2^Dyadic.magnitudeBits x ∧ y 0 = s ∧
      (∀ i < Dyadic.magnitudeBits x, y (1+i) = m.testBit i) ∧
      (if s then -1-(m : ℤ) else (m : ℤ)) =
        Dyadic.readAttempts x t (ct.drop ((8*x*x-t)*Dyadic.attemptBits x)))
    (fun _ => ⟨false,0,Nat.two_pow_pos _,by simp [constant_run],
      fun i _ => by simp [constant_run],by simp [Dyadic.readAttempts]⟩) (by
      intro j hj y hy _
      obtain ⟨s,m,hm,h0,hb,hv⟩ := hy (by omega)
      let p := 8*x*x-1-j
      let att := (ct.drop (p*Dyadic.attemptBits x)).take (Dyadic.attemptBits x)
      let u := append (1+Dyadic.magnitudeBits x) y
        (Pin.read c ∘ pins (p*Dyadic.attemptBits x))
      let v : Bus := fun i => u (1+Dyadic.magnitudeBits x+i)
      have bound : p*Dyadic.attemptBits x+Dyadic.attemptBits x ≤
          8*x*x*Dyadic.attemptBits x := by
        have a := Nat.mul_le_mul_right (Dyadic.attemptBits x) (show p+1 ≤ 8*x*x by omega)
        rwa [Nat.succ_mul] at a
      have ev : ∀ i, v i = c (p*Dyadic.attemptBits x+i) := by
        intro i
        simp only [v,u,append_right]
        rfl
      have hlen : att.length = Dyadic.attemptBits x := slice_length _ _ _ (by omega)
      have hv' : ∀ i < Dyadic.attemptBits x, v i = stream att i := by
        intro i hi
        rw [ev,hc _ (by omega),slice_stream _ _ hi]
      have val := attempt_at x att v hlen hv'
      have step := readAttempts_step x j ct p
      rw [show p+1 = 8*x*x-j by omega] at step
      change Dyadic.readAttempts x (j+1) _ = match Dyadic.attemptVal x att with
        | some z => z
        | none => _ at step
      rw [val] at step
      rw [show 8*x*x-(j+1) = p by omega,step]
      have bit := choose_bit x u
      change ∀ i, i < 1+Dyadic.magnitudeBits x → (gaussChoose x).run u i =
        if (gaussAccept x).run v 0 then
          (Pin.read v ∘ append 1 (pins 0) (bigEndian 1 (Dyadic.magnitudeBits x))) i
        else u i at bit
      change ∃ (s : Bool) (m : Nat), m < 2^Dyadic.magnitudeBits x ∧
        (gaussChoose x).run u 0 = s ∧
        (∀ i < Dyadic.magnitudeBits x, (gaussChoose x).run u (1+i) = m.testBit i) ∧ _
      by_cases acc : (gaussAccept x).run v 0 = true
      · refine ⟨v 0,word v 1 (Dyadic.magnitudeBits x),word_lt _ _ _,?_,?_,?_⟩
        · rw [bit 0 (by omega),ite_eq_left acc]
          rfl
        · intro i hi
          rw [bit (1+i) (by omega),ite_eq_left acc,append_read,append_right,bigEndian_read]
        · simp only [acc,↓reduceIte]
      · refine ⟨s,m,hm,?_,?_,?_⟩
        · rw [bit 0 (by omega),ite_eq_right acc]
          exact (append_left (by omega)).trans h0
        · intro i hi
          rw [bit (1+i) (by omega),ite_eq_right acc]
          exact (append_left (by omega)).trans (hb i hi)
        · simp only [acc]
          exact hv)
  obtain ⟨s,m,hm,h0,hb,hv⟩ := h le_rfl
  rw [Nat.sub_self,Nat.zero_mul,List.drop_zero] at hv
  exact ⟨s,m,hm,h0,hb,hv⟩

theorem neg_one_bit {k i : Nat} (hi : i < k) :
    (-1 : Z k).val.testBit i = decide (i ≠ 0) := by
  have hk := Nat.zero_lt_of_lt hi
  have := nz hk
  have e : (-1 : Z k).val = 2^k-2 := by
    rw [ZMod.neg_val',ZMod.val_one_eq_one_mod]
    by_cases h1 : k = 1
    · subst h1
      rfl
    · have h4 : 2^2 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.mod_eq_of_lt (a := 1) (by unfold Q;omega),Nat.mod_eq_of_lt (by unfold Q;omega)]
      unfold Q
      omega
  rw [e]
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  have hp := Nat.two_pow_pos j
  rw [show 2^(j+1)-2 = 2*(2^j-1) by rw [Nat.pow_succ];omega]
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.testBit_succ,Nat.mul_div_cancel_left _ (by decide),Nat.testBit_two_pow_sub_one]
    simp
    omega

theorem residue_at (k w : Nat) (y : Bus) (s : Bool) (m : Nat) (hm : m < 2^w) (h0 : y 0 = s)
    (hb : ∀ i < w, y (1+i) = m.testBit i) :
    At ((gaussResidue k w).run y) 0 (((if s then -1-(m : ℤ) else (m : ℤ) : ℤ)) : Z k) := by
  let base := seq (pair w (wire 1) (wires fun _ => .lit true)) (rem w k)
  have pos : At (base.run y) 0 (m : Z k) := by
    apply reduce_at hm
    intro i hi
    rw [Nat.zero_add]
    exact hb i hi
  let v := append k (base.run y) y
  have neg : At ((binary k (minusQ k) (wires fun i => .lit (i ≠ 0)) (wire 0)).run v) 0
      (-1-(m : Z k)) := by
    rw [binary_run]
    apply minus_at
    · intro i hi
      rw [Nat.zero_add,append_left hi,neg_one_bit hi]
      rfl
    · exact pos.map (by
        intro i hi
        rw [append_right,wire_id,Nat.zero_add]
        exact append_left hi)
  have cast : (((if s then -1-(m : ℤ) else (m : ℤ) : ℤ)) : Z k) =
      if s then -1-(m : Z k) else (m : Z k) := by
    cases s <;> simp
  rw [cast]
  intro i hi
  rw [Nat.zero_add,gaussResidue,bind_run]
  change (seq _ (mux k)).run v i = _
  rw [seq_run,mux_bit _ _ hi,pair_run,pair_run,append_left (by decide : 0 < 1),wire_run,
    append_right,append_left hi,Nat.add_assoc,append_right,append_right,wire_id]
  have sel : v (k+0) = s := by
    simp only [v,append_right]
    exact h0
  beta_reduce
  rw [sel]
  cases s
  · simpa using (append_left hi).trans (pos.bit i hi)
  · simpa using neg.bit i hi

theorem coef_at (cs : List Bool) (k x j : Nat) :
    At ((seq (gaussPick x) (gaussResidue k (gaussMagnitude x))).run
      (Pin.read (stream cs) ∘ pins (j*gaussTape x))) 0
      (gaussCoef k x (SigabaNeo.CoinBlocks.block (Dyadic.tapeBits x) cs j)) := by
  let ct := SigabaNeo.CoinBlocks.block (Dyadic.tapeBits x) cs j
  let c := Pin.read (stream cs) ∘ pins (j*gaussTape x)
  have hl : ct.length = Dyadic.tapeBits x := by simp [ct,SigabaNeo.CoinBlocks.block]
  have hc : ∀ i < Dyadic.tapeBits x, c i = stream ct i := by
    intro i hi
    have e := block_bit cs j hi
    rw [Nat.mul_comm] at e
    exact e.symm
  obtain ⟨s,m,hm,h0,hb,hv⟩ := pick_at x ct c hl hc
  rw [seq_run,gaussCoef,Dyadic.coeff,← hv]
  exact residue_at k _ _ s m hm h0 hb

theorem kernel_SampleGaussian : HasKernel SampleGaussian 4 := by
  intro ps hl
  match ps,hl with
  | [m,n,k,x],_ =>
    refine ⟨⟨sampleGaussian (m*n) k x,none⟩,rfl,?_⟩
    intro xs cs _ _
    change some [portOut (m*n) k ((sampleGaussian (m*n) k x).run (stream cs))] =
      some [sampleCoefs n k m (Dyadic.tapeBits x) (gaussCoef k x) cs]
    congr 2
    apply portOut_map (fun j => (gaussCoef k x (SigabaNeo.CoinBlocks.block (Dyadic.tapeBits x) cs j)).val)
    intro j hj i hi
    rw [Nat.zero_add,sampleGaussian,batch_at _ _ _ j hj i hi]
    exact (coef_at cs k x j).bit i hi

end SigabaNeo.Circuit.Direct.Kernels
