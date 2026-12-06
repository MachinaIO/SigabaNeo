import PE.Impl.RingBTVW.FamilyCost
import SigabaNeoStd.Machines.Prog.FamilyCost
import SigabaNeoStd.Machines.Prog.NatPSize
open Cslib SigabaNeo SigabaNeo.Tape

private theorem literal_linear {k} (t c : Fin k) {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    PolyCost (fun n => (XProg.natP t c (f n)).size) 1 := by
  obtain ⟨C,d,hf⟩ := Cslib.polynomiallyBounded_iff_le.mp hf
  have hlt (n : ℕ) : f n < 2^(C+1 + (n+1)*d) := by
    apply (hf n).trans_lt
    rw [pow_add, pow_mul]
    apply Nat.mul_lt_mul_of_lt_of_le
    · exact (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    · exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    · positivity
  apply PolyCost.mono (g := fun n => 195*(C+1 + (n+1)*d) + 36)
  · exact ((PolyCost.const 195).mul ((PolyCost.const (C+1)).add (((PolyCost.index.add (PolyCost.const 1))).mul (PolyCost.const d)))).add (PolyCost.const 36)
  exact fun n => XProg.size_natP_le t c (f n) _ (hlt n)

namespace AdvancedEncryption.RingBTVW.Family
open AdvancedEncryption.RingBTVW.Prog WB2 SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Encode
open SigabaNeo.Tape.XProg SigabaNeo.Tape.Prog SigabaNeo.Tape.ValVM
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
/-- Only the binary lengths of the numeric templates contribute parameter-dependent states. -/
theorem stream_size_degree : PolyCost (fun n => (stream n).size) 1 := by
  simp only [stream,size_wfB2S,tmpl31,WB2.stepT,WB2.stepG,wordsT,wordsG,keyT,List.cons_append,
    List.nil_append,tmplP,size_seq,VT,VG,nPos,nBI,lenA,show ∀ n, (config n).d=columns n from fun _=>rfl]
  apply PolyCost.weaken
  · repeat' first
      | with_reducible exact PolyCost.const _
      | with_reducible apply PolyCost.add
      | with_reducible apply literal_linear; fun_prop
  · decide

end AdvancedEncryption.RingBTVW.Family
