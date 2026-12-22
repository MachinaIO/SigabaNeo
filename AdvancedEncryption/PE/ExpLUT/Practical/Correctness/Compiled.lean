import PE.ExpLUT.Practical.Correctness.Verdict
import PE.ExpLUT.Practical.CircuitDecCost
import PE.ExpLUT.Practical.CircuitRecipe

/-! Correctness of saved-tape circuits, with an explicit interface for the
remaining key implementation. The standalone compiled Dec result quantifies
over generated keys directly. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

open BlockSampler Cslib.Probability CoinLoader CoinLoader.Gates ExpLUTSaved
variable {f : Factors} (H : Fits p) (body : KeyBody p f)

/-- Keep the saved-tape machine semantics throughout the four calls. -/
def Implements (B : Programs (protocol H body)) :=
  ∀ (F : FinitePE.BP p) (x : Attr p) (b : Bool), F.result x = 0 →
    B.joint (wiring H F x b) =
      (BitString.uniformList (protocol H body).tapeLength).map (expected H body F x b) ∧
    (B.joint (wiring H F x b)).toOuterMeasure (Wrong b) = 0 ∧
    ∀ tape ps pk pe pd : List Bool, tape.length = (protocol H body).tapeLength →
      ps.length = setupBits p + 2 + B.setup.time →
      pk.length = body.bits + 2 + B.keyGen.time →
      pe.length = encBits p + 2 + B.enc.time →
      pd.length = 0 + 2 + B.dec.time →
      B.replay (wiring H F x b) tape ps pk pe pd =
        pure (true,expected H body F x b tape)

theorem implements (margin : Safe p) (B : Programs (protocol H body)) :
    Implements H body B := by
  intro F x b auth
  rw [B.joint_eq _ (valid H body F x b)]
  refine ⟨joint H body F x b margin auth, (verify H body margin F x b auth).2.2, ?_⟩
  intro tape ps pk pe pd ht hs hk he hd
  rw [B.joint_fixed _ (valid H body F x b) _ _ _ _ _ ht hs hk he hd,
    transcript H body F x b margin auth]

/-- The witnesses for Setup, Enc and Dec are built here. The only
additional input is a circuit computing the supplied key procedure. -/
theorem compose (margin : Safe p) (k : Circuit (protocol H body).keyGen) :
    ∃ (a : Circuit (protocol H body).setup) (e : Circuit (protocol H body).enc)
        (d : Circuit (protocol H body).dec),
      (program a).compile.cost ≤ SetupNet.charge H f ∧
      EncNet.Size H f e ∧ DecNet.Size H d ∧
      Implements H body (programs (C := protocol H body) a k e d) := by
  obtain ⟨a,_,_,ha,_⟩ := SetupNet.realize H f
  obtain ⟨e,he⟩ := EncNet.realize H f
  obtain ⟨d,hd⟩ := DecNet.realize H
  exact ⟨a,e,d,ha,he,hd,implements H body margin _⟩

/-- No assumption about a compiled KeyGen is needed to run compiled Dec
on actual keys returned by the finite KeyGen. This covers its physical
padding, halting flag and output mass. -/
theorem compiled_dec (margin : Safe p) :
    ∃ d : Circuit (DecNet.stage H), DecNet.Size H d ∧
      ∀ (F : FinitePE.BP p) (x : Attr p) (b : Bool) (K : PK p) (T : Trap p) (k : Key p)
        (C : CT p) (w u v : List Bool), F.result x = 0 →
        FinitePE.setup p f w = some (K,T) → body.run F K T u = some k →
        enc f x b K v = some C →
        DecNet.Answer d ((DecNet.input H).code.enc ((K,k,C),F)) [b] := by
  obtain ⟨d,h⟩ := DecNet.realize H
  refine ⟨d,h,?_⟩
  intro F x b K T k C w u v auth hs hk hc
  have he := DecNet.onInput h K k C F
  rw [successful H F x b body margin auth w u v hs hk hc] at he
  exact he

#print axioms implements
#print axioms compose
#print axioms compiled_dec
end
end AdvancedEncryption.ExpLUT.Practical.Correctness
