import PE.RingBTVW.LayerRowChallenge
import PE.Utils.Game.UntilBad
import PE.RingBTVW.LayerSimulatedKeys

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids

open SigabaNeo PE.Generic Cslib

/-- Agreement on all unflagged outcomes determines the entire word distribution
after the handler collapses flagged runs to the single rejection word. -/
private theorem post_agrees {U : PE.Universe}
    {μ ν : PMF (List Bool × Option U.Attr × Option U.Msg × Bool)}
    (good : ∀ o, o.2.2.2 = false → μ o = ν o) :
    μ.map (postG (U := U)) = ν.map (postG (U := U)) := by
  classical
  let p := μ.map (postG (U := U))
  let q := ν.map (postG (U := U))
  have other (w : List Bool) (hn : w ≠ [false]) : p w = q w := by
    simp only [p,q,PMF.map_apply]
    apply tsum_congr
    intro o
    by_cases h : o.2.2.2 = false
    · rw [good o h]
    · have bad : o.2.2.2 = true := by simpa using h
      simp [postG,bad,hn]
  apply PMF.ext
  intro w
  change p w = q w
  by_cases hw : w = [false]
  · subst w
    have total (r : PMF (List Bool)) :
        r [false] + (∑' x, if x = [false] then 0 else r x) = 1 := by
      rw [← r.tsum_coe, tsum_eq_add_tsum_ite (f := fun x => r x) [false]]
      congr 1
      apply tsum_congr
      intro x
      by_cases h : x = [false] <;> simp [h]
    have rest : (∑' x, if x = [false] then 0 else p x) =
        ∑' x, if x = [false] then 0 else q x := by
      apply tsum_congr
      intro x
      split_ifs with h
      · rfl
      · exact other x h
    have a := total p
    rw [rest] at a
    exact (ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((le_add_self : _ ≤ q [false] + _).trans_eq (total q)))).mp (a.trans (total q).symm)
  · exact other w hw

/-- A row challenger can retain setup coins for its key sampler. Projecting its
selection to the public key and ciphertext must give the hybrid selection law.
Key responses need only agree for queries that leave the flag down. -/
theorem row_challenger_post_law {U : PE.Universe} {View Secret : Type}
    (sp : PE.Generic.Spec U View) (sim : PE.Generic.Spec U Secret) (view : Secret → View)
    (setup : ∀ x, (sim.setup x).map view = sp.setup x)
    (pub : sim.pub = sp.pub ∘ view) (chal : sim.chal = sp.chal ∘ view)
    (auth : sim.auth = sp.auth)
    (keys : ∀ x, ∀ s ∈ (sim.setup x).support, ∀ w, sp.auth w x = false →
      sim.key s w = sp.key (view s) w)
    (A : Machine 3) (input : List Bool) :
    ((A.runWith (oracle sim) input {}).map obs).map (postG (U := U)) =
      ((A.runWith (oracle sp) input {}).map obs).map (postG (U := U)) := by
  let program := A.machine.runOracle A.time input
  let lifted := sp.comap view sim.setup
  have projection := runWith_comap sp view program sim.setup setup
  apply post_agrees
  intro o ho
  have same := obs_until_bad lifted sim rfl pub chal auth keys program o ho
  have projected := congrArg (PMF.map (obs (U := U))) projection
  rw [PMF.map_comp] at projected
  exact same.trans (congrFun (congrArg DFunLike.coe projected) o)

open SigabaNeo.Lattices Family Fresh PE.BranchingProgram

variable (S t : ℕ)
local notation "n" => (t+1)
local notation "idx" => (parameterIndex S n)
local notation "cfg" => (config idx (predicateBound S n))
local notation "ringS" => (ringAt idx n)
local notation "k" => (digits idx)
local notation "Coeff" => (Rg (degree idx) (modulusBits idx))
local notation "cols" => Fin (columns idx)

/-- Private coins retained at selection for a key query. The GSW rows used to
construct the key can differ from the ciphertext delivered at challenge time. -/
structure KeyWitness where
  attributeBits : Growing.Attribute n
  c₀ : Matrix (Fin 1) cols Coeff
  Rm : Input n → Matrix cols (Col k) Coeff
  W : (ringS).Attr × (ringS).ctBits.Index → Matrix cols (Col k) Coeff
  Ψ : Input n → Matrix (Fin 2) (Col k) Coeff

variable {S t}

def KeyWitness.Valid (d : KeyWitness S t) (pk : MPK ringS cols (TrapCol k)) : Prop :=
  (∀ i, d.Ψ i = gswPK pk.B₀ d.c₀ * d.Rm i +
    bitR (R := Coeff) (inputBits d.attributeBits i) • (ringS).Γ.G) ∧
  (∀ j, pk.Bj j = pk.B₀ * d.W j + bitsOf ringS d.Ψ j • (ringS).Γ₁.G) ∧
  (∀ i a b, cnorm (d.Rm i a b) ≤ 1) ∧ ∀ j a b, cnorm (d.W j a b) ≤ 1

/-- The simulated answer to a query whose word is already a predicate word. -/
noncomputable def KeyWitness.rawAnswer (d : KeyWitness S t) (pk : MPK ringS cols (TrapCol k))
    (w : List Bool) : PMF (List Bool) :=
  if w.length ≤ predicateBound S n then
    let f := (RegisterExecution.decoded S n w).predicate
    let M := simKeyMat (S := ringS) d.Rm (inputBits d.attributeBits) d.W d.Ψ pk.Bj f
    (keyLaw (cfg).Big (cfg).Small (cfg).hBig (cfg).dec pk (simTrap (Wt := TrapCol k) M)).map
      fun o => (publicCodec n (digit_capacity idx) cfg).enc pk ++ (keyEnc cfg).enc (keyOfOutput o)
  else PMF.pure []

/-- The simulated answer to a key query: the table word is rewritten first. -/
noncomputable def KeyWitness.answer (d : KeyWitness S t) (pk : MPK ringS cols (TrapCol k))
    (w : List Bool) : PMF (List Bool) :=
  d.rawAnswer pk (TableFront.prep S n w)

/-- Sampling the witness with the selected view suffices for all subsequent key
queries, including overlong and authorized words. The distribution delivered to
the guarded distinguisher agrees for every adversary and every layer count. -/
theorem simulated_joint_post {Secret : Type} (hS : 0 < S) (A : Machine 3)
    (select : Growing.Attribute n → PMF Secret)
    (view : Secret → MPK ringS cols (TrapCol k) × Ciphertext ringS cols (TrapCol k))
    (witness : Secret → KeyWitness S t)
    (valid : ∀ x, ∀ s ∈ (select x).support,
      (witness s).attributeBits = x ∧ (witness s).Valid (view s).1) :
    let U := Growing.univ S hS n
    let p := linearUseParams n
    let joint := jointViewSpec (U := U) p (implementation S hS n)
      (publicCodec n (digit_capacity idx) cfg).enc (publicKeyAnswer S t) (shiftedView S t)
      (fun x => (select x).map view)
    let sim := { joint.comap view select with key := fun s => (witness s).answer (view s).1 }
    ((A.runWith (oracle sim) (PE.paramsWord U p) {}).map obs).map (postG (U := U)) =
      (jointGame hS t A (fun x => (select x).map view)).map (postG (U := U)) := by
  classical
  intro U p joint sim
  apply row_challenger_post_law joint sim view (fun _ => rfl) rfl rfl rfl
  intro x s hs w off
  obtain ⟨hx,hΨ,hB,hR,hW⟩ := valid x s hs
  change (witness s).answer (view s).1 w = publicKeyAnswer S t (view s).1 w
  by_cases fits : (TableFront.prep S n w).length ≤ predicateBound S n
  · have denied : ¬ PE.Authorized (U := U) p (implementation S hS n) w x := of_decide_eq_false off
    rw [← hx] at denied
    simp only [KeyWitness.answer,KeyWitness.rawAnswer,ite_eq_left fits]
    exact simulated_key_answer hS _ w fits denied _ _ _ _ _ hΨ hB hR hW
  · simp [KeyWitness.answer,KeyWitness.rawAnswer,publicKeyAnswer,fits]

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
