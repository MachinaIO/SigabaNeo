import PE.Impl.ExpLUT.Asymptotic.RedMidBase
import PE.Impl.ExpLUT.Asymptotic.RedMidEvaluate
import PE.Impl.ExpLUT.Asymptotic.RedKeyStates

/-! Complete polynomial resources for the compiled simulated key-query handler. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.MidCost
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime
open AdvancedEncryption.ExpLUT.Prog.RedKeyM AdvancedEncryption.ExpLUT.Prog.RedKeyMid
open AdvancedEncryption.ExpLUT.Prog.RedKeyC AdvancedEncryption.ExpLUT.Prog.RedKeyC3M
open AdvancedEncryption.ExpLUT.Prog.RedKeyC4
open ResourceScale AdvancedEncryption.ExpLUT.Prog.RedKeyPkt
set_option maxHeartbeats 1900000
set_option maxRecDepth 32000

theorem middle_of_packet (packet clock : ℕ → ℕ) (hbudget : PolynomiallyBounded packet)
    (hclock : ∀ {m}, PolynomiallyBounded m → PolynomiallyBounded (fun n => clock (m n)))
    (cert : ∀ n b, packet n ≤ b → ∀ x : Fin 64 → ℕ, x ≤ bx (box b m3In) →
      Cert (compile (@pkOf (reductionConfig n) (pktC (dims n))))
        (layout (lift b (2^150)) (dims n).N (dims n).K x)
        (layout (lift b (2^150)) (dims n).N (dims n).K (bx (box b (c4In.set 31 256))))
        (clock (lift b (2^150)))) : KeyReduction.MidBound KeyReduction.packetMid := by
  intro s hs
  let B n := base n (s n) predLen (packet n)
  let H n := lift (B n) (2^160)
  let t n := headTime n (s n) predLen+(clock (lift (B n) (2^150))+finalTime (B n))
  have hb : PolynomiallyBounded B := polynomial_base hs (.const predLen) hbudget
  have hM : PolynomiallyBounded H := ResourceScale.polynomial hb _
  have hP := hclock (ResourceScale.polynomial hb (2^150))
  refine ⟨t,H,(polynomial_head hs (.const predLen)).add (hP.add (polynomial_final hb)),hM,?_⟩
  intro n
  let D := dims n
  let g := saved n (s n) predLen
  let regs := loadedRegs g
  let M := headCap n (s n) predLen
  obtain ⟨positive,stored,pk,lit,degree,width⟩ := base_bounds n (s n) predLen (packet n)
  have hcap : M ≤ lift (B n) (2^150) := stored.trans (base_le _ _ positive (by decide))
  have stage : lift (B n) (2^150) ≤ H n := ResourceScale.mono positive (show (2:ℕ)^150 ≤ 2^160 by decide)
  have hd : Dimensions (B n) (2^160) (2^24) (2^16) D.N D.K :=
    ⟨positive,by decide,by decide,by decide,by decide,
      degree.trans (base_le _ _ positive (by decide)),width.trans (base_le _ _ positive (by decide))⟩
  have p := cert n (B n) pk regs (input_registers n (s n) predLen (packet n))
  have pp := p.mono (layout_lift _ _ _ _ regs hcap)
    (layout_lift _ _ _ _ _ stage) le_rfl
  have publicKey : g tMpk ≤ lift (B n) (2^102) :=
    ((saved_bound n _ _ _).trans stored).trans (base_le _ _ positive (by decide))
  have hg : ∀ i, g i ≤ H n := fun i => (saved_bound n _ _ i).trans (hcap.trans stage)
  have q := evaluate n (B n) hd lit (bx (box (B n) Reference.entry)) le_rfl g hg publicKey
  have hmid := head n (s n) predLen ((c3_onM _ pp g).seq q)
  have hn := hd.degree.trans (ResourceScale.mono positive hd.refDegree)
  have hk := hd.width.trans (ResourceScale.mono positive hd.refWidth)
  have hnK := hd.word.trans (ResourceScale.mono positive hd.refWord)
  exact ⟨_,hmid,returned_inputs (H n) D.N D.K hn hk hnK, returned_bound (H n) D.N D.K hn hk hnK⟩

end AdvancedEncryption.ExpLUT.Asymptotic.MidCost
