import PE.ExpLUT.Practical.CircuitFast.Outcomes

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
open FinitePE PreimageSampling SpectralSampler FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {d : ℕ}
namespace Script
open CoinLoader.Gates Cslib.Probability Turing
variable {S : Type} {G : Ctx S} {m n r u : ℕ} {p : Params} {R : Run p}

/-- Executable emission from a first-order finite instruction list. -/
def build (m n u : ℕ) (body : Recipe.Body (m+n+1+u)) : List (Gate (m+n+1+u+1)) :=
  readAll (by omega : m+n ≤ m+n+1+u) ++ Recipe.emit body

theorem size (b : Recipe.Body (m+n+1+u)) (l : b.steps.length ≤ u) (j : b.outputs.length = r) :
    (build m n u b).length ≤ gates n u r := by
  rw [build,List.length_append,readAll,List.length_append,copy_length,List.length_singleton,
    Recipe.emit_length,j]
  unfold gates
  omega

theorem operand {s : S → Store} (h : Layout G n s) {a : Sig S} (ha : Known G a) :
    ∃ i : Recipe.Source n, ∀ t, i.read ((s t).mem i.addr.val) = a t := by
  rcases ha with ha|⟨d,rfl⟩
  · obtain ⟨i,hi,e⟩ := h a ha
    exact ⟨⟨⟨i,by omega⟩,none⟩,e⟩
  · exact ⟨⟨0,some d⟩,fun _ => rfl⟩

theorem outputs {s : S → Store} {ok : Sig S} (hs : Layout G m s)
    (ho : ∀ t, (s t).acc = ok t) (x : S → List Bool)
    (os : List (Sig S)) (h : ∀ a ∈ os, Known G a) :
    ∃ gs : List (Recipe.Source m), gs.length = os.length ∧ ∀ t,
      ((gs.map Recipe.emitIf).foldl (evalGate (x t)) (s t)).out =
        (s t).out ++ (if ok t then os.map (fun a => a t) else []) := by
  induction os generalizing s with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a os ih =>
    obtain ⟨i,e⟩ := operand hs (h a (by simp))
    obtain ⟨gs,l,w⟩ := ih (s := fun t => evalGate (x t) (s t) (Recipe.emitIf i)) hs ho
      (fun d hd => h d (by simp [hd]))
    refine ⟨i::gs,by simp [l],fun t => ?_⟩
    rw [List.map_cons,List.foldl_cons,w]
    cases he : ok t <;> simp [Recipe.emitIf,evalGate,update,e,ho,he]

theorem internal (l : List (Recipe.Step n)) (s : Store) (x : List Bool) :
    ((l.flatMap Recipe.triple).foldl (evalGate x) s) =
      ((l.flatMap Recipe.triple).foldl (evalGate []) s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,List.foldl_append,List.foldl_append,ih]; rfl

theorem assemble {α : Type} {c : Codec α} {run : Frame m n → Option α}
    (p : Build (initial m n) u (Encoded c) run) :
    ∃ body : Recipe.Body (m+n+1+u), body.steps.length ≤ u ∧ body.outputs.length = c.bits ∧
      ∀ t : Frame m n, eval t.2.val (build m n u body) t.1.val = c.put (run t) := by
  obtain ⟨D,l,b,y,⟨os,v,h⟩,e⟩ := p
  let r := m+n+1+u
  have hr : m+n ≤ r := by unfold r; omega
  obtain ⟨h0,empty⟩ := start_spec hr
  obtain ⟨gs,ll,w,f⟩ := Recipe.layout l h0 le_rfl
  obtain ⟨i,d⟩ := operand w b
  let mid (t : Frame m n) := (gs.flatMap Recipe.triple).foldl (evalGate []) (startStore hr t)
  obtain ⟨ts,j,z⟩ := outputs (s := fun t => evalGate t.2.val (mid t) (Recipe.load i))
    (ok := fun t => (run t).isSome) w d (fun t => t.2.val) os v
  have olen : os.length = c.bits := by
    let t : Frame m n := (⟨List.replicate m false,by simp⟩,⟨[]⟩)
    simpa only [List.length_map,c.code.length] using congrArg List.length (h t)
  refine ⟨⟨gs,i,ts⟩,ll,j.trans olen,?_⟩
  intro t
  rw [eval,build,List.foldl_append,Recipe.emit,List.foldl_append,internal,List.foldl_cons]
  change ((ts.map Recipe.emitIf).foldl (evalGate t.2.val)
    (evalGate t.2.val (mid t) (Recipe.load i))).out = _
  rw [z,h]
  have ho : (evalGate t.2.val (mid t) (Recipe.load i)).out = [] := by
    simp [Recipe.load,evalGate,update,mid,f,empty]
  rw [ho,List.nil_append]
  by_cases hv : (run t).isSome
  · simp [e t hv,Codec.put]
  · simp [Option.not_isSome_iff_eq_none.mp hv,Codec.put]

end Script

end
end ExpLUTSaved.KeyNet.Fast
