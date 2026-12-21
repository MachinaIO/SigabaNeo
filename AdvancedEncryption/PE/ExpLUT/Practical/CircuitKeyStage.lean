import PE.ExpLUT.Practical.CircuitKeyBody

/-! Compilation boundary shared by the three fixed-tape key procedures.
The validation pass re-encodes both halves of the master and the entire
padded branching program before accepting the input. -/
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

abbrev Run (p : Params) := BP p → PK p → Trap p → List Bool → Option (Key p)
def input (h : FinitePE.Fits p) := (masterCode h).pair (bpCode p)
def stage (h : FinitePE.Fits p) (m : ℕ) (R : Run p) :=
  FinitePE.stage (input h) (keyCode h) m (fun a => R a.2 a.1.1 a.1.2)
def work (h : FinitePE.Fits p) (u : ℕ) :=
  pkRead p+p.mBar*(p.tau*qRead p)+DecNet.bpRead p+verifyCost (input h).bits+u+1
def Size (h : FinitePE.Fits p) (m u : ℕ) (R : Run p) (C : Circuit (stage h m R)) :=
  C.cells = cells m (input h).bits (work h u) ∧
    C.gates.length ≤ gates (input h).bits (work h u) (keyCode h).bits ∧
    (program C).compile.cost ≤ charge m (input h).bits (work h u) (keyCode h).bits ∧
    AllWords C

def Body (m u : ℕ) (R : Run p) :=
  ∀ {S : Type} {G : Ctx S} {K : S → PK p} {T : S → Trap p} {F : S → BP p}
    {w : S → List Bool}, PublicW p G K → TrapW p G T → DecNet.Program p G F →
    Bits G m w → Build G u (KeyW p) (fun t => R (F t) (K t) (T t) (w t))

variable {R : Run p} {h : FinitePE.Fits p} {C : Circuit (stage h m R)}
theorem realize (h : FinitePE.Fits p) (l : Body m u R) : ∃ C, Size h m u R C := by
  let run (t : Frame m (input h).bits) := ((input h).get t.2.val).bind
    fun a => R a.2 a.1.1 a.1.2 t.1.val
  have a : Build (initial m (input h).bits) (work h u) (Encoded (keyCode h)) run := by
    unfold run
    apply Build.bind (parse (DecNet.keyInput h)) (se _)
    intro D e x v
    have b : Bits D m (fun t => t.1.val) :=
      ⟨fun t => t.1.property,fun i hi => Or.inl (e (coins ⟨_,⟨i,hi,rfl⟩,rfl⟩))⟩
    obtain ⟨_,s,y,z,w,g⟩ := l v.1.1 v.1.2 v.2 b
    exact ⟨_,s,y,z,((parseq h).vec _).out w,g⟩
  exact EncNet.compile (s := stage h m R) (run := run) a (fun _ => rfl)

theorem law (ok : Size h m u R C) (x : List Bool) :
    (program C).compile.run x = (BitString.uniformList m).map ((stage h m R).eval x) ∧
    ∀ c pad : List Bool, c.length = m → pad.length = m+2+(program C).time →
      FiniteTM.replay (program C).compile x (c++pad) = pure (true,(stage h m R).eval x c) :=
  allLaw ok.2.2.2 x

theorem onInput (ok : Size h m u R C) (F : BP p) (K : PK p) (T : Trap p) :
    let a := (input h).code.enc ((K,T),F)
    (program C).compile.run a = ((BitString.uniformList m).map (R F K T)).map (keyCode h).put ∧
    ∀ c pad : List Bool, c.length = m → pad.length = m+2+(program C).time →
      FiniteTM.replay (program C).compile a (c++pad) = pure (true,(keyCode h).put (R F K T c)) := by
  have e : (stage h m R).eval ((input h).code.enc ((K,T),F)) =
      (keyCode h).put ∘ R F K T := funext fun c => stage_eval _ _ _ _ _ c
  have b := law ok ((input h).code.enc ((K,T),F))
  rw [e] at b
  dsimp only
  rw [PMF.map_comp]
  exact b

theorem abort (ok : Size h m u R C) (F : BP p) (K : PK p) (T : Trap p)
    (c pad : List Bool) (hc : c.length = m) (hp : pad.length = m+2+(program C).time)
    (e : R F K T c = none) :
    FiniteTM.replay (program C).compile ((input h).code.enc ((K,T),F)) (c++pad) =
      pure (true,[]) := by
  simpa only [e,Codec.put,Option.elim_none] using (onInput ok F K T).2 c pad hc hp

theorem success (ok : Size h m u R C) (F : BP p) (K : PK p) (T : Trap p)
    (c pad : List Bool) (hc : c.length = m) (hp : pad.length = m+2+(program C).time)
    {x : Key p} (e : R F K T c = some x) :
    FiniteTM.replay (program C).compile ((input h).code.enc ((K,T),F)) (c++pad) =
      pure (true,(keyCode h).code.enc x) := by
  simpa only [e,Codec.put,Option.elim_some] using (onInput ok F K T).2 c pad hc hp

theorem invalid (ok : Size h m u R C) (x : List Bool)
    (bad : ¬ ∃ a, (input h).code.enc a = x) :
    (program C).compile.run x = PMF.pure [] ∧
    ∀ c pad : List Bool, c.length = m → pad.length = m+2+(program C).time →
      FiniteTM.replay (program C).compile x (c++pad) = pure (true,[]) := by
  have e : (stage h m R).eval x = Function.const (List Bool) [] := by
    funext t
    have empty : (input h).get x = none := by unfold Codec.get; exact dite_eq_right bad
    simp only [stage,FinitePE.stage,empty]
    rfl
  have b := law ok x
  rw [e,PMF.map_const] at b
  exact b

theorem wrongLength (ok : Size h m u R C) (x : List Bool)
    (hx : x.length ≠ (input h).bits) : (program C).compile.run x = PMF.pure [] := by
  apply (invalid ok x _).1
  rintro ⟨a,rfl⟩
  exact hx ((input h).code.length _)

end
end ExpLUTSaved.KeyNet
