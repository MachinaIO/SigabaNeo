import PE.ExpLUT.Practical.CircuitUniformDispatch

/-! An unbounded family with no gates as machine input. For any fixed public
ring and sampler parameters, one binary word chooses the stage and one
chooses the protocol. The final unary field specifies the retry count.
Both retry modes permit zero, with different prescribed semantics. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

open Cslib.Probability FinitePE BlockSampler PreimageSampling Compact
open ExpLUTSaved.Uniform.KeyNet (InputData)
open ExpLUTSaved.KeyNet (input)

open Turing.MultiTapeTM ComputableTidilyInPolyTime

abbrev Mode := Bool × Bool
abbrev Query := Mode × Mode × ℕ
abbrev encMode := encPair encBool encBool
abbrev encQuery := encPair encMode (encPair encMode encUnary)

def which (m : Mode) : StageId :=
  if m.1 then (if m.2 then .dec else .enc) else (if m.2 then .keyGen else .setup)

def scheduleOf (a : Extension.Profile) (g : Vector (Fin (2^64)) 70) (m : Mode) (r : ℕ) : Schedule :=
  if m.1 then (if m.2 then .retry a r else .indexed a r) else .classical g

variable (D : Public) (c : D.Certificate) (a : Extension.Profile) (g : Vector (Fin (2^64)) 70)

noncomputable def family (x : Query) :=
  ExpLUTSaved.Uniform.select (D.specCore c (D.input c).profile (D.init c) (scheduleOf a g x.2.1 x.2.2)) (which x.1)

def mainCall (x : Query) : Call :=
  let w := if x.2.1.1 then FinitePE.factors else fun i => g[i]
  if x.1.1 then (if x.1.2 then single (Image.build (decFile c.fits))
    else single (Image.build (encFile c.fits w)))
  else if x.1.2 then D.keyCall c (scheduleOf a g x.2.1 x.2.2)
  else single (Image.build (setupFile c.fits w))

private theorem setup (w : BlockSampler.Factors) :
    Computes (single (Image.build (setupFile c.fits w))) (ExpLUTSaved.SetupNet.stage c.fits w) :=
  single_ok (setup_valid c.fits w).realizes

private theorem enc (w : BlockSampler.Factors) :
    Computes (single (Image.build (encFile c.fits w))) (ExpLUTSaved.EncNet.stage c.fits w) :=
  single_ok (enc_valid c.fits w).realizes

private theorem dec :
    Computes (single (Image.build (decFile c.fits))) (ExpLUTSaved.DecNet.stage c.fits) :=
  single_ok (dec_valid c.fits).realizes

theorem main_ok (x : Query) : Computes (mainCall D c a g x) (family D c a g x) := by
  rcases x with ⟨⟨_|_,_|_⟩,m,r⟩
  · rcases m with ⟨_|_,_|_⟩ <;> exact setup D c _
  · exact D.prepareKey_ok c (scheduleOf a g m r)
  · rcases m with ⟨_|_,_|_⟩ <;> exact enc D c _
  · rcases m with ⟨_|_,_|_⟩ <;> exact dec D c

theorem key_pt : ComputableTidilyInPolyTime
    (fun x : Query => D.keyCall c (scheduleOf a g x.2.1 x.2.2)) encQuery Macro.encCall := by
  have u : ComputableTidilyInPolyTime (fun x : Query => x.2.2) encQuery encUnary := by fun_prop
  have v : ComputableTidilyInPolyTime (rowsCall c.fits a (D.init c)) encUnary Macro.encCall := by
    unfold rowsCall
    exact ite_decide (decide_eq' id' (const 0)) (const _)
      (prod (const _) (unary_sub.comp (prod id' (const 1))))
  have l : ComputableTidilyInPolyTime (indexedCall c.fits a (D.init c)) encUnary Macro.encCall :=
    prod (const _) id'
  have b : ComputableTidilyInPolyTime (fun x : Query => x.2.1.1) encQuery encBool := by fun_prop
  have d : ComputableTidilyInPolyTime (fun x : Query => x.2.1.2) encQuery encBool := by fun_prop
  have e : (fun x : Query => D.keyCall c (scheduleOf a g x.2.1 x.2.2)) =
      (fun x => if x.2.1.1 then (if x.2.1.2 then rowsCall c.fits a (D.init c) x.2.2
        else indexedCall c.fits a (D.init c) x.2.2)
        else classic c.fits (D.init c) (fun i => g[i])) := by
    funext x
    unfold scheduleOf
    split_ifs <;> rfl
  rw [e]
  exact b.cond (d.cond (v.comp u) (l.comp u)) (const _)

private theorem mux_pt (f : BlockSampler.Factors → Call) : ComputableTidilyInPolyTime
    (fun x : Query => f (if x.2.1.1 then FinitePE.factors else fun i => g[i]))
    encQuery Macro.encCall := by
  have h : ComputableTidilyInPolyTime (fun x : Query => x.2.1.1) encQuery encBool := by fun_prop
  simp only [apply_ite f]
  exact h.cond (const _) (const _)

theorem main_pt : ComputableTidilyInPolyTime (mainCall D c a g) encQuery Macro.encCall := by
  have b : ComputableTidilyInPolyTime (fun x : Query => x.1.1) encQuery encBool := by fun_prop
  have d : ComputableTidilyInPolyTime (fun x : Query => x.1.2) encQuery encBool := by fun_prop
  exact b.cond
    (d.cond (const (single (Image.build (decFile c.fits))))
      (mux_pt g (fun w => single (Image.build (encFile c.fits w)))))
    (d.cond (key_pt D c a g)
      (mux_pt g (fun w => single (Image.build (setupFile c.fits w)))))

theorem schedule_timed : Timed encQuery (fun x => codeword (mainCall D c a g x)) :=
  timed (Macro.gen_pt.comp (main_pt D c a g))

end ExpLUTSaved.Uniform.Batch
