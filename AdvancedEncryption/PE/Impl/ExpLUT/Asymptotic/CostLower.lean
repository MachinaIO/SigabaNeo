import SigabaNeoStd.Machines.Prog.FamilyCost
import SigabaNeo.Trusted.TightCost
import PE.Impl.ExpLUT.Asymptotic.Machines
import PE.Impl.ExpLUT.Prog.KeySizeConf

/-! Lower bounds from the time charged for the bounded KeyGen input and its length guard. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyCore
open AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram

private theorem tails_lower {k} (i j : Fin k) (hne : j ≠ i) (s : ℕ) (l : Fin k → ℕ) :
    s * l j ≤ timeBoundT (tailsP i s) l := by
  induction s generalizing l with
  | zero => simp
  | succ s ih =>
    simp only [tailsP,timeBoundT_seq]
    let l' := Prim.lenT (.tail i) l
    have keep : l' j = l j := Function.update_of_ne hne ..
    have rest := ih l'
    rw [keep] at rest
    change _ ≤ 2*(supB l + _) + 3 + timeBoundT (tailsP i s) l'
    rw [Nat.succ_mul]
    have := le_supB l j
    omega

private theorem guard_lower (s : ℕ) (l : Fin 105 → ℕ) :
    s*l 0 ≤ timeBoundT (guardP s) l := by
  let l' := Prim.lenT (.copy (104 : Fin 105) 0) (Prim.lenT (.clear 103) l)
  have keep : l' 0 = l 0 := rfl
  have h := tails_lower (104 : Fin 105) 0 (by decide) s l'
  rw [keep] at h
  simp only [guardP,timeBoundT_seq]
  change _ ≤ _ + (_ + (timeBoundT (tailsP (104 : Fin 105) s) l' + _))
  omega

theorem key_input_lower (n : ℕ) : (n+1)^7 ≤ keyInputBound (dims n) predLen := by
  let D := dims n
  let u := n+1
  have hN : u^2 ≤ D.N := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^22)).trans (ring_degree_lower n)
  have hK : u ≤ D.K := Nat.le_mul_of_pos_left _ (by decide : 0 < 65536)
  have hw : u^3 ≤ D.N * D.K := by
    rw [show u^3 = u^2*u from by ring]
    exact Nat.mul_le_mul hN hK
  have hm : D.N * D.K ≤ D.mb := by change _ ≤ 3*(D.N*D.K) + 408*(n+1); omega
  have hz := Nat.mul_le_mul (Nat.mul_le_mul (hw.trans hm) hK) hw
  have hp : u^7 ≤ D.mb * D.K * (D.N*D.K) := by convert hz using 1 <;> ring
  unfold keyInputBound
  rw [codecSize_mskEnc,(keyCodec_lengths _).2]
  dsimp only [D] at hp
  change u^7 ≤ _; omega

theorem key_input_cost : PolyCost (fun n => keyInputBound (dims n) predLen) 7 := by
  have hN : PolyCost (fun n => (dims n).N) 2 := ⟨2^24,ring_degree_upper⟩
  have hK : PolyCost (fun n => (dims n).K) 1 :=
    ⟨65536,fun n => by simp [dims,modulusBits]⟩
  have hU : PolyCost (fun n : ℕ => n+1) 1 := ⟨1,by simp⟩
  have hm : PolyCost (fun n => (dims n).mb) 3 := by
    change PolyCost (fun n => 3*((dims n).N*(dims n).K)+408*(n+1)) 3
    exact ((PolyCost.const 3).mul (hN.mul hK)).add ((PolyCost.const 408).mul hU)
  simp only [keyInputBound,codecSize_mskEnc,fun D => (keyCodec_lengths D).1,
    fun D => (keyCodec_lengths D).2,show ∀ n, (dims n).b = 22 from fun _ => rfl]
  have word := hN.mul hK
  have k2 := (PolyCost.const 2).mul hK
  have k4 := (PolyCost.const 2).mul k2
  have k4k := k4.mul hK
  have count := (((((((PolyCost.const 2).mul (hm.add hK)).add
    ((PolyCost.const (22*2)).mul k4)).add ((PolyCost.const w8.len).mul k2)).add k4).add
    (((PolyCost.const w8.len).mul k4k).mul k4)).add (((PolyCost.const 22).mul k4k).mul k4)).add
    (PolyCost.const 2)
  exact ((PolyCost.const (2*pwW.length+1)).add (((PolyCost.const 2).mul
    ((count.mul word).add ((hm.mul hK).mul word))).add (PolyCost.const 1))).add
    (PolyCost.const (2*predLen+1))

/-- The actual guard clock is quadratic in its input limit, which has degree seven. -/
noncomputable def guardClock (n : ℕ) : ℕ :=
  let s := keyInputBound (dims n) predLen
  timeBoundT (guardP s) (inputBound 0 (s+1))

theorem guard_clock_bounds (n : ℕ) :
    (n+1)^14 ≤ guardClock n ∧ guardClock n ≤
      leT (keyInputBound (dims n) predLen) (keyInputBound (dims n) predLen+1) := by
  let s := keyInputBound (dims n) predLen
  let l := inputBound (0 : Fin 105) (s+1)
  have h := guard_lower s l
  change s*(s+1) ≤ _ at h
  have sq := Nat.mul_le_mul (key_input_lower n) ((key_input_lower n).trans (Nat.le_succ s))
  rw [← pow_add] at sq
  exact ⟨sq.trans h, (ubp_guardP s (s+1) l (fun i => by
    simp only [l,inputBound,Function.update_apply]; split_ifs <;> omega)).1⟩

theorem guard_clock_tight : TightCost guardClock (Growth.polynomial 14 (by decide)) := by
  have hf := key_input_cost
  have calcBound {f : ℕ → ℕ} (hf : PolyCost f 7) : PolyCost (fun n => leT (f n) (f n+1)) 14 := by
    unfold leT
    exact ((hf.add (PolyCost.const 5)).mul
      (((PolyCost.const 2).mul ((hf.add (PolyCost.const 1)).add (PolyCost.const 2))).add (PolyCost.const 3))).add
        (PolyCost.const 1)
  have up := ((calcBound hf).mono fun n => (guard_clock_bounds n).2).costLe (by decide)
  apply TightCost.of_polynomial _ up 1
  apply Filter.Eventually.of_forall
  intro n
  norm_num
  exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ n) 14).trans (guard_clock_bounds n).1

theorem guard_le_key_clock (n : ℕ) : guardClock n ≤ ((internalImpl n).machine .keyGen).time := by
  let D := dims n
  let s := keyInputBound D predLen
  let l := inputBound (0 : Fin 105) (s+1)
  change _ ≤ XProg.totalTimeB (keyGuardP D (boxBits n) (acceptRadius n) s) 0 0 s
  simp only [XProg.totalTimeB,keyGuardP,XProg.timeBoundT_seq]
  change timeBoundT (guardP s) l ≤ _ + (timeBoundT (guardP s) l + _) + _
  omega

theorem key_clock_lower (n : ℕ) : (n+1)^14 ≤ ((internalImpl n).machine .keyGen).time :=
  (guard_clock_bounds n).1.trans (guard_le_key_clock n)

theorem guard_le_charged (n : ℕ) : guardClock n ≤ PE.cost (familyParams n) (implementation n) := by
  have h := guard_le_key_clock n
  have hw : ((internalImpl n).machine .keyGen).time ≤ ((implementation n).machine .keyGen).time := by
    change _ ≤ (Machine.andThenLin _ _).time
    rw [Machine.time_andThenLin]; omega
  exact (h.trans hw).trans (by simp only [PE.cost, familyParams,Nat.one_mul]; omega)

theorem charged_cost_lower (n : ℕ) : (n+1)^14 ≤ PE.cost (familyParams n) (implementation n) :=
  (guard_clock_bounds n).1.trans (guard_le_charged n)

end AdvancedEncryption.ExpLUT.Asymptotic
