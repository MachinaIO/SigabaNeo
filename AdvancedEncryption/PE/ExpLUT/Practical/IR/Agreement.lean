import PE.ExpLUT.Practical.IR.Interpreter

/-! Equality on every input tape for all four graphs. Admission remains explicit and decryption includes unauthorized queries. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

variable (c : Config p) (w : List Bool) (K : PK p) (F : FinitePE.BP p)

theorem setup_exact :
    execute c .setup () w = FinitePE.setup p factors w := by
  rfl

theorem enc_exact (x : Attr p) (b : Bool) :
    execute c .enc (K,x,b) w = FinitePE.enc factors x b K w := by
  rfl

theorem dec_exact (k : Key p) (C : CT p) :
    execute c .dec ((K,k,C),F) w = some (decrypt c.fit K F k C) := by
  change some (roundBit c.fit (innerProduct K C k
    (expanded K C (evalPublic K F) (evaluate K C F).2))) = _
  rw [phase_exact]
  rfl

theorem key_exact (T : Trap p) :
    execute c .keyGen ((K,T),F) w =
      if c.allow T then selectKey c F K T w else none := by
  change ((if c.allow T then some () else none).bind fun _ =>
    (banks p c.sampling w).1.bind fun v =>
      (sampleFamily c w (residuals K T (evalPublic K F) v)).bind (fun a => (checkedKey v a).bind some)) = _
  have ret (x : Option (Key p)) : x.bind some = x := by cases x <;> rfl
  simp only [targets_exact, ret]
  split
  · exact banks_exact c w F K T
  · rfl

end
end AdvancedEncryption.ExpLUT.Practical.IR
