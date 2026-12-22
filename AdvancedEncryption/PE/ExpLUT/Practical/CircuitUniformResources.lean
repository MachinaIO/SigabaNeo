import PE.ExpLUT.Practical.CircuitUniformPublic

/-! Bounds on the generated images and the particular compiled machines
obtained by expanding them. No existential choice of circuits is used. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Image
variable {s : Stage} {x : Image}

theorem Realizes.coins (v : x.Realizes s) : x.coins = s.coinCount := by
  obtain ⟨_,_,rfl,_⟩ := v
  rfl

theorem Realizes.inputs (v : x.Realizes s) : x.inputs = s.inputBound := by
  obtain ⟨_,_,rfl,_⟩ := v
  rfl

theorem Realizes.outputs (v : x.Realizes s) : x.file.outputs.length = s.outputBound := by
  obtain ⟨_,_,rfl,e⟩ := v
  exact e.outputs

theorem Realizes.steps (v : x.Realizes s) : x.file.steps.length ≤ x.budget := by
  obtain ⟨_,_,rfl,e⟩ := v
  exact e.operations

theorem Realizes.eval (v : x.Realizes s) (a w : List Bool) (h : w.length = s.coinCount) :
    CoinLoader.Gates.eval a (expand x.file) w = s.eval a w := by
  obtain ⟨_,_,rfl,e⟩ := v
  exact e.evaluates a w h

def Realizes.circuit (v : x.Realizes s) : Circuit s :=
  ⟨_,expand x.file,fun a w _ h => v.eval a w h⟩

theorem Realizes.complete (v : x.Realizes s) :
    ExpLUTSaved.KeyNet.Complete s x.budget v.circuit := by
  obtain ⟨_,_,rfl,e⟩ := v
  exact e.complete

variable {B : ℕ → Image} {S : ℕ → Stage} {d : ℕ}
local notation "cn" => PolyCost.const

structure Growth (B : ℕ → Image) (d : ℕ) : Prop where
  coins : PolyCost (fun i => (B i).coins) d
  inputs : PolyCost (fun i => (B i).inputs) d
  budget : PolyCost (fun i => (B i).budget) d
  outputs : PolyCost (fun i => (B i).file.outputs.length) d

theorem growth (ok : ∀ i, (B i).Realizes (S i))
    (m : PolyCost (fun i => (B i).coins) d)
    (n : PolyCost (fun i => (B i).inputs) d)
    (u : PolyCost (fun i => (B i).budget) d)
    (r : PolyCost (fun i => (S i).outputBound) d) : Growth B d :=
  ⟨m,n,u,r.mono fun i => (ok i).outputs.le⟩

theorem Growth.weaken {e : ℕ} (h : Growth B d) (le : d ≤ e) : Growth B e :=
  ⟨h.coins.weaken le,h.inputs.weaken le,h.budget.weaken le,h.outputs.weaken le⟩

structure Resources (ok : ∀ i, (B i).Realizes (S i)) (d : ℕ) : Prop where
  gates : PolyCost (fun i => (ok i).circuit.gates.length) d
  cells : PolyCost (fun i => (ok i).circuit.cells) d
  states : PolyCost (fun i => (program (ok i).circuit).compile.states) (2*d)
  clock : PolyCost (fun i => (program (ok i).circuit).compile.time) (2*d)
  description : PolyCost (fun i => (program (ok i).circuit).compile.descLen) (4*d)
  cost : PolyCost (fun i => (program (ok i).circuit).compile.cost) (4*d)

theorem Growth.resources (h : Growth B d) (ok : ∀ i, (B i).Realizes (S i)) :
    Resources ok d := by
  let C := fun i => (ok i).circuit
  have one := cn 1
  have two := cn 2
  have n : PolyCost (fun i => (S i).coinCount) d := h.coins.mono fun i => (ok i).coins.ge
  have a : PolyCost (fun i => (S i).inputBound) d := h.inputs.mono fun i => (ok i).inputs.ge
  have o : PolyCost (fun i => (S i).outputBound) d := h.outputs.mono fun i => (ok i).outputs.ge
  have g : PolyCost (fun i => (C i).gates.length) d :=
    (((((a.add two).add (h.budget.mul (cn 3))).add one).add o).weaken
      (b := d) (by simp)).mono (fun i => (ok i).complete.gateBound)
  have c : PolyCost (fun i => (C i).cells) d :=
    ((((h.coins.add h.inputs).add one).add h.budget).add one).weaken (by simp)
  have b := (g.mul ((two.mul c).add one)).add one
  have st := two.mul (n.add one) |>.add (b.mul two)
  have tm := n.add ((n.add two).add b)
  have de := (((cn 6).mul st).mul (cn 3)).mul ((cn 8).add st)
  exact ⟨g,c,(st.weaken (b := 2*d) (by simp; omega)).mono (fun i => (CoinLoader.Gates.resources (C i)).2.1),
    (tm.weaken (b := 2*d) (by simp; omega)).mono (fun i => (CoinLoader.Gates.resources (C i)).1),
    (de.weaken (b := 4*d) (by simp; omega)).mono (fun i => (CoinLoader.Gates.resources (C i)).2.2),
    (polynomial C g c n).weaken (by simp; omega)⟩
end Image

namespace Public
variable {D : ℕ → Public} (c : ∀ i, (D i).Certificate) {d : ℕ}
local notation "cn" => PolyCost.const

abbrev images (j : StageId) := fun i => (D i).generate (c i) j

theorem setup_growth (h : ExpLUTSaved.SetupNet.Linear (fun i => (D i).p) (fun i => (D i).weights)) :
    Image.Growth (images c .setup) 6 := by
  let H := fun i => (c i).fits
  exact Image.growth (fun i => (setup_valid (H i) (D i).weights).realizes)
    ((ExpLUTSaved.SetupNet.tapePoly h).weaken (by decide))
    ((cn 0).weaken (by decide)) (((cn 0).add (ExpLUTSaved.SetupNet.workPoly h H)).add (cn 1))
    ((ExpLUTSaved.SetupNet.outputPoly h H).weaken (by decide))

theorem enc_growth (h : ExpLUTSaved.EncNet.Scales (fun i => (D i).p) (fun i => (D i).weights) d) :
    Image.Growth (images c .enc) (6*d) := by
  let H := fun i => (c i).fits
  exact Image.growth (fun i => (enc_valid (H i) (D i).weights).realizes)
    ((ExpLUTSaved.EncNet.tapePoly h).weaken (by omega))
    ((ExpLUTSaved.EncNet.inputPoly h H).weaken (by omega))
    (ExpLUTSaved.EncNet.workPoly h H)
    ((ExpLUTSaved.EncNet.outputPoly h H).weaken (by omega))

theorem dec_growth (t : PolyCost (fun i => (D i).p.tMax) d) :
    Image.Growth (images c .dec) (d+d) := by
  let H := fun i => (c i).fits
  exact Image.growth (fun i => (dec_valid (H i)).realizes) ((cn 0).weaken (by omega))
    ((ExpLUTSaved.DecNet.inputPoly H t).weaken (by omega))
    (ExpLUTSaved.DecNet.workPoly H t) ((cn 1).weaken (by omega))

end Public
end ExpLUTSaved.Uniform
