import PE.ExpLUT.Practical.CircuitFast.Complete

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
open FinitePE PreimageSampling SpectralSampler FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {d : ℕ}
open CoinLoader.Gates Cslib.Probability Reliability BlockSampler
variable {p : Params} {h : FinitePE.Fits p} {m u : ℕ} {R : Run p} {C : Circuit (stage h m R)}

/-- All outcomes use the same fixed-address gate list. The physical tape
has the machine clock length. Bits past the allocated prefix are ignored. -/
structure Outcomes (h : FinitePE.Fits p) (m u : ℕ) (R : Run p) (C : Circuit (stage h m R)) : Prop where
  size : Size h m u R C
  allWords : Complete (stage h m R) (work h u) C
  malformed : ∀ x, (¬ ∃ a, (input h).code.enc a = x) →
    (program C).compile.run x = PMF.pure [] ∧
    ∀ t : List Bool, t.length = (program C).compile.time →
      FiniteTM.replay (program C).compile x t = pure (true,[])
  short : ∀ x : List Bool, x.length < (input h).bits → (program C).compile.run x = PMF.pure []
  encoded : ∀ F K T,
    (program C).compile.run ((input h).code.enc ((K,T),F)) =
      ((BitString.uniformList m).map (R F K T)).map (keyCode h).put
  replay : ∀ F K T (t : List Bool), t.length = (program C).compile.time →
    FiniteTM.replay (program C).compile ((input h).code.enc ((K,T),F)) t =
      pure (true,(keyCode h).put (R F K T (t.take m)))
  abort : ∀ F K T (t : List Bool), t.length = (program C).compile.time →
    R F K T (t.take m) = none →
    FiniteTM.replay (program C).compile ((input h).code.enc ((K,T),F)) t = pure (true,[])
  success : ∀ F K T (t : List Bool) y, t.length = (program C).compile.time →
    R F K T (t.take m) = some y →
    FiniteTM.replay (program C).compile ((input h).code.enc ((K,T),F)) t =
      pure (true,(keyCode h).code.enc y)

theorem outcomes (ok : Size h m u R C) : Outcomes h m u R C := by
  have on (F K T) (t : List Bool) (ht : t.length = (program C).compile.time) :
      FiniteTM.replay (program C).compile ((input h).code.enc ((K,T),F)) t =
        pure (true,(keyCode h).put (R F K T (t.take m))) := by
    change t.length = m+(m+2+(program C).time) at ht
    have a := (onInput ok F K T).2 (t.take m) (t.drop m)
      (by rw [List.length_take];omega) (by rw [List.length_drop];omega)
    rwa [List.take_append_drop] at a
  refine ⟨ok,complete ok,?_,fun x l => wrongLength ok x l.ne,fun F K T => (onInput ok F K T).1,
    on,?_,?_⟩
  · intro x bad
    refine ⟨(invalid ok x bad).1,?_⟩
    intro t ht
    change t.length = m+(m+2+(program C).time) at ht
    have a := (invalid ok x bad).2 (t.take m) (t.drop m)
      (by rw [List.length_take];omega) (by rw [List.length_drop];omega)
    rwa [List.take_append_drop] at a
  · intro F K T t ht e
    rw [on F K T t ht,e];rfl
  intro F K T t y ht e
  rw [on F K T t ht,e];rfl

theorem allFast {P : Profile p} {f : BlockSampler.Factors} (h : FinitePE.Fits p)
    (z : Initialized P f) (d : ℕ) (rt : Roots P) (a : Extension.Profile) (r extra : ℕ) :
    ∃ C : Circuit (RadixTwo.core d P (generated P f z) r h a extra).keyGen,
      Outcomes h (bitsNeeded p r extra) (keyCost p (publicWidth P) d a r extra)
        (runKey d z a r extra) C := by
  obtain ⟨C,ok,_⟩ := completeFast h z d rt a r extra
  exact ⟨C,outcomes ok⟩

end
end ExpLUTSaved.KeyNet.Fast
