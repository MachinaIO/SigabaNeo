import PE.ExpLUT.Practical.CircuitBody
import PE.ExpLUT.Practical.CircuitEncDraw

/-! Physical encryption stage including canonical parsing and abort. The
gate proof covers every bit string, even longer than the FinitePE.core input bound. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.EncNet
open Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n q k r u v : ℕ} {α β : Type}
open FinitePE
open SetupNet (small large)
variable {p : Params} (h : FinitePE.Fits p)

open BlockSampler CoinLoader.Gates Cslib.Probability

def input (h : FinitePE.Fits p) := (pkCode h).pair (attrCode p)
def stage (h : FinitePE.Fits p) (f : Factors) :=
  FinitePE.stage (input h) (ctCode h) (encBits p)
    (fun a => FinitePE.enc f a.2.1 a.2.2 a.1)

def work (h : FinitePE.Fits p) (f : Factors) :=
  pkRead p + attrRead p + verifyCost (input h).bits + (rawCost p f + bodyCost p + 1) + 1
abbrev Inputs (h : FinitePE.Fits p) := Frame (encBits p) (input h).bits

def compute (h : FinitePE.Fits p) (f : Factors) (t : Inputs h) : Option (CT p) :=
  ((input h).get t.2.val).bind fun a =>
    (raw p f t.1.val).bind fun z => some (encrypt a.1 a.2.1 a.2.2 z.1 z.2)

theorem plan (f : Factors) :
    Build (initial (encBits p) (input h).bits) (work h f) (Encoded (ctCode h)) (compute h f) := by
  have pr : Parser (input h) (Both (PublicW (S := Inputs h) p) (Attributes p))
      (pkRead p + attrRead p) := (publicParser h).prod (attrParser h)
  unfold compute
  apply Build.bind (parse pr) (se _)
  intro D e a wa
  apply Build.bind (drawFrame h f e) (se _)
  intro K g z wz
  have w := pr.stable g wa
  apply Build.purePlan
  obtain ⟨_,p1,y⟩ := encryptPlan h w.1 wz.1 wz.2 w.2.1 w.2.2
  exact ⟨_,p1,(cipherParser h).out y⟩

theorem computes (f : Factors) (t : Inputs h) :
    (ctCode h).put (compute h f t) = (stage h f).eval t.2.val t.1.val := by
  unfold stage FinitePE.stage compute
  simp only [raw_eq]

def Size (h : FinitePE.Fits p) (f : Factors) (C : Circuit (stage h f)) :=
  C.cells = cells (encBits p) (input h).bits (work h f) ∧
    C.gates.length ≤ gates (input h).bits (work h f) (ctCode h).bits ∧
    (program C).compile.cost ≤ charge (encBits p) (input h).bits (work h f) (ctCode h).bits ∧
    AllWords C

theorem realize (f : Factors) : ∃ C, Size h f C :=
  EncNet.compile (s := stage h f) (run := compute h f) (plan h f) (computes h f)

theorem core_enc (P : SpectralSampler.Profile p) (f : Factors) (D : Tables p) :
    ∃ C : Circuit (FinitePE.core h P f D).enc, Size h f C :=
  realize h f

variable {h : FinitePE.Fits p} {f : Factors}
theorem law (C : Circuit (stage h f)) (x : List Bool) (hx : x.length ≤ (input h).bits) :
    (program C).compile.run x =
      (BitString.uniformList (encBits p)).map ((stage h f).eval x) ∧
    ∀ c pad : List Bool, c.length = encBits p →
      pad.length = encBits p+2+(program C).time →
      FiniteTM.replay (program C).compile x (c++pad) = pure (true,(stage h f).eval x c) :=
  ⟨(program C).run x hx,fun c pad hc hp => (program C).fixed x c pad hx hc hp⟩

theorem onInput (C : Circuit (stage h f)) (K : PK p) (x : Attr p) (b : Bool) :
    let a := (input h).code.enc (K,x,b)
    let answer := fun c => (ctCode h).put (FinitePE.enc f x b K c)
    (program C).compile.run a = (BitString.uniformList (encBits p)).map answer ∧
    ∀ c pad : List Bool, c.length = encBits p →
      pad.length = encBits p+2+(program C).time →
      FiniteTM.replay (program C).compile a (c++pad) = pure (true,answer c) := by
  have e : (stage h f).eval ((input h).code.enc (K,x,b)) =
      fun c => (ctCode h).put (FinitePE.enc f x b K c) :=
    funext fun c => stage_eval _ _ _ _ _ c
  rw [←e]
  exact law C _ ((input h).code.length _).le

theorem abort (C : Circuit (stage h f)) (K : PK p) (x : Attr p) (b : Bool)
    (c pad : List Bool) (hc : c.length = encBits p)
    (hp : pad.length = encBits p+2+(program C).time)
    (he : FinitePE.enc f x b K c = none) :
    FiniteTM.replay (program C).compile ((input h).code.enc (K,x,b)) (c++pad) =
      pure (true,[]) := by
  have e := (onInput C K x b).2 c pad hc hp
  simpa only [he,Codec.put,Option.elim_none] using e

theorem invalid {C : Circuit (stage h f)} (ok : Size h f C) (x : List Bool)
    (bad : ¬ ∃ a, (input h).code.enc a = x) :
    (program C).compile.run x = PMF.pure [] ∧
    ∀ c pad : List Bool, c.length = encBits p →
      pad.length = encBits p+2+(program C).time →
      FiniteTM.replay (program C).compile x (c++pad) = pure (true,[]) := by
  have e : (stage h f).eval x = Function.const (List Bool) [] := by
    funext t
    have empty : (input h).get x = none := by unfold Codec.get; exact dite_eq_right bad
    simp only [stage,FinitePE.stage,empty]
    rfl
  have hl := allLaw ok.2.2.2 x
  unfold Stage.law at hl
  rw [e,PMF.map_const] at hl
  exact hl

theorem wrongLength {C : Circuit (stage h f)} (ok : Size h f C) (x : List Bool)
    (hx : x.length ≠ (input h).bits) :
    (program C).compile.run x = PMF.pure [] := by
  apply (invalid ok x _).1
  rintro ⟨a,rfl⟩
  exact hx ((input h).code.length _)

end
end ExpLUTSaved.EncNet
