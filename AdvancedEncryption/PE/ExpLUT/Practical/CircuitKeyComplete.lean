import PE.ExpLUT.Practical.CircuitKeyPublic

/-! Single entry points for the three key stages. A single gate list
works on every input word and every physical clock-length random tape. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FinitePE PreimageSampling SpectralSampler
open CDT.Moving
variable {p : Params} {P : Profile p} {f : BlockSampler.Factors}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}
open CoinLoader.Gates Cslib.Probability BlockSampler

def steps (s : Stage) (u : ℕ) :=
  gates s.inputBound u s.outputBound * (2*cells s.coinCount s.inputBound u+1)+1
def states (s : Stage) (u : ℕ) := 2*(s.coinCount+1)+steps s u*2

structure Complete (s : Stage) (u : ℕ) (C : Circuit s) : Prop where
  words : AllWords C
  pmf : ∀ x, (program C).compile.run x = s.law x
  fixed : ∀ x tape, tape.length = (program C).compile.time →
    FiniteTM.replay (program C).compile x tape = pure (true,s.eval x (tape.take s.coinCount))
  gateBound : C.gates.length ≤ gates s.inputBound u s.outputBound
  cellCount : C.cells = cells s.coinCount s.inputBound u
  stateBound : (program C).compile.states ≤ states s u
  clockBound : (program C).compile.time ≤ s.coinCount+(s.coinCount+2+steps s u)
  description : (program C).compile.descLen ≤ 6*states s u*3*(8+states s u)
  cost : (program C).compile.cost ≤ charge s.coinCount s.inputBound u s.outputBound

theorem complete {h : FinitePE.Fits p} {R : Run p} {C : Circuit (stage h m R)}
    (ok : Size h m u R C) : Complete (stage h m R) (work h u) C := by
  have b : CoinLoader.Gates.bound C ≤ steps (stage h m R) (work h u) := by
    unfold CoinLoader.Gates.bound
    exact Nat.add_le_add_right (Nat.mul_le_mul ok.2.1
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ ok.1.le) _)) _
  have e : 2*((stage h m R).coinCount+1)+CoinLoader.Gates.bound C*2 ≤
      states (stage h m R) (work h u) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _
  have res := resources C
  refine ⟨ok.2.2.2,fun x => (law ok x).1,?_,ok.2.1,ok.1,res.2.1.trans e,
    res.1.trans (Nat.add_le_add_left (Nat.add_le_add_left b _) _),
    res.2.2.trans ?_,ok.2.2.1⟩
  · intro x tape ht
    change tape.length = m+(m+2+(program C).time) at ht
    have l := (law ok x).2 (tape.take m) (tape.drop m)
      (by rw [List.length_take]; omega) (by rw [List.length_drop]; omega)
    rwa [List.take_append_drop] at l
  · exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)) (Nat.add_le_add_left e _)

theorem agrees {s : Stage} {C : Circuit s} (ok : Complete s u C)
    (x : List Bool) (hx : x.length ≤ s.inputBound) :
    (program C).compile.run x = s.tm.run x ∧
    ∀ tape refTape : List Bool, tape.length = (program C).compile.time →
      refTape.length = s.tm.time → tape.take s.coinCount = refTape.take s.coinCount →
      FiniteTM.replay (program C).compile x tape = FiniteTM.replay s.tm x refTape := by
  refine ⟨(ok.pmf x).trans (s.run x hx).symm,?_⟩
  intro b c hb hc e
  rw [ok.fixed x b hb,s.fixed_clock x c hx hc,e]

variable (h : FinitePE.Fits p) (z : Initialized P f) (rts : Roots P)
include rts
theorem completeCore (g : BlockSampler.Factors) :
    ∃ C, Complete (FinitePE.core h P g (generated P f z)).keyGen
      (work h (bodyCost p (publicWidth P) g)) C := by
  obtain ⟨l,w⟩ := publicWidths h z rts
  obtain ⟨C,ok⟩ := core_keyGen h z g l w
  exact ⟨C,complete ok⟩

theorem completeIndexed (a : Extension.Profile) (r : ℕ) :
    ∃ C, Complete (Extension.indexedCore h P (generated P f z) a r).keyGen
      (work h (Indexed.work p (publicWidth P) a r)) C := by
  obtain ⟨l,w⟩ := publicWidths h z rts
  obtain ⟨C,ok⟩ := Indexed.indexedKey h l w z a r
  exact ⟨C,complete ok⟩

theorem completeRetry (a : Extension.Profile) (r : ℕ) :
    ∃ C, Complete (ColumnRetry.core h P (generated P f z) r a).keyGen
      (work h (Indexed.retryWork p (publicWidth P) a r)) C := by
  obtain ⟨l,w⟩ := publicWidths h z rts
  obtain ⟨C,ok⟩ := Indexed.retryKey h l w z a r
  exact ⟨C,complete ok⟩

end
end ExpLUTSaved.KeyNet
