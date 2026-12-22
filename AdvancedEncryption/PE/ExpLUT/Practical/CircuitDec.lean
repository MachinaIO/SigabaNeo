import PE.ExpLUT.Practical.CircuitDecrypt

/-! The complete deterministic core Dec stage on arbitrary physical inputs. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.DecNet
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n q k r u v : ℕ} {α β : Type}
open FinitePE
open SetupNet (small large)
variable {p : Params} (h : FinitePE.Fits p)

open BlockSampler CoinLoader.Gates Cslib.Probability

def input (h : FinitePE.Fits p) := (decCode h).pair (bpCode p)
def stage (h : FinitePE.Fits p) :=
  FinitePE.stage (input h) bit 0
    (fun a _ => some (decrypt h a.1.1 a.2 a.1.2.1 a.1.2.2))

def work (h : FinitePE.Fits p) :=
  pkRead p+(p.keyLength*qRead p+ctRead p)+bpRead p+verifyCost (input h).bits+decryptCost p+1

def compute (h : FinitePE.Fits p) (t : Frame 0 (input h).bits) :=
  ((input h).get t.2.val).bind fun a => some (decrypt h a.1.1 a.2 a.1.2.1 a.1.2.2)

include h
theorem plan :
    Build (initial 0 (input h).bits) (work h) (Encoded bit) (compute h) := by
  unfold compute
  apply Build.bind (parse (decInput h)) (se _)
  intro D _ a w
  apply Build.purePlan
  obtain ⟨_,r,v⟩ := decryptNet h w.1.1 w.1.2.2 w.1.2.1 w.2 D (Set.Subset.refl _)
  exact ⟨_,r,bitParser.out v⟩

def Size (h : FinitePE.Fits p) (C : Circuit (stage h)) :=
  C.cells = cells 0 (input h).bits (work h) ∧
    C.gates.length ≤ gates (input h).bits (work h) 1 ∧
    (program C).compile.cost ≤ charge 0 (input h).bits (work h) 1 ∧ AllWords C

theorem realize : ∃ C, Size h C :=
  EncNet.compile (s := stage h) (run := compute h) (plan h) (fun _ => rfl)

theorem core_dec (P : SpectralSampler.Profile p) (f : Factors) (D : Tables p) :
    ∃ C : Circuit (FinitePE.core h P f D).dec, Size h C :=
  realize h

omit h
variable {h : FinitePE.Fits p} {C : Circuit (stage h)}
def Answer {s : Stage} (C : Circuit s) (x y : List Bool) :=
  (program C).compile.run x = PMF.pure y ∧
    ∀ pad : List Bool, pad.length = 2+(program C).time →
      FiniteTM.replay (program C).compile x pad = pure (true,y)

theorem law (ok : Size h C) (x : List Bool) : Answer C x ((stage h).eval x []) := by
  have e := allLaw ok.2.2.2 x
  refine ⟨?_,fun pad hp => e.2 [] pad rfl hp⟩
  rw [e.1]
  exact PMF.map_const _ _

theorem onInput (ok : Size h C) (K : PK p) (V : Key p) (T : CT p) (F : BP p) :
    Answer C ((input h).code.enc ((K,V,T),F)) [decrypt h K F V T] := by
  have e := law ok ((input h).code.enc ((K,V,T),F))
  unfold stage at e
  rw [stage_eval] at e
  exact e

theorem invalid (ok : Size h C) (x : List Bool) (bad : ¬ ∃ a, (input h).code.enc a = x) :
    Answer C x [] := by
  have e : (stage h).eval x [] = [] := by
    have empty : (input h).get x = none := by unfold Codec.get; exact dite_eq_right bad
    simp only [stage,FinitePE.stage,empty]
    rfl
  rw [←e]
  exact law ok x

end
end ExpLUTSaved.DecNet
