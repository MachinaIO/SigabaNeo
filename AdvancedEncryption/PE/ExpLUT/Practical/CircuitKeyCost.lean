import PE.ExpLUT.Practical.CircuitKeyColumnCost

/-! Composed size and compiled clock, transition and description bounds
for every family with a polynomial width budget and program depth. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet
open EncNet Net RingNet SigabaNeo SigabaNeo.Encode CoinLoader.Gates FinitePE
open CDT.Moving SpectralSampler PreimageSampling
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace Bounds
variable {d : ℕ} {K M F : ℕ → ℕ}
local notation "cn" => PolyCost.const

variable {A : ℕ → Params} (H : ∀ i, FinitePE.Fits (A i)) (k : PolyCost K d)
  (t : PolyCost (fun i => (A i).tMax) d)

include H
theorem lengths :
    PolyCost (fun i => extension (A i)*(A i).n) 0 ∧
    PolyCost (fun i => columnBits (A i)) 0 ∧ PolyCost (fun i => keyBits (A i)) 0 := by
  have h := dimensions H
  have a := (h.key.sub (fun i => (A i).W*(A i).mB)).mul h.n
  have b := ((((cn 2).mul (h.left.add h.tau)).add h.tau).mul h.n).mul (cn db)
  exact ⟨a,b,(a.mul (cn db)).add (h.W.mul b)⟩

theorem outputPoly : PolyCost (fun i => (keyCode (H i)).bits) 0 := by
  have h := dimensions H
  have len (n : ℕ) : (Enum.list (α := Fin n)).length = n := List.length_finRange
  simp only [keyCode,narrow,Codec.poly,Codec.vec,len]
  exact h.key.mul (h.n.mul ((cn 64).mul h.limbs))

include t
theorem inputPoly : PolyCost (fun i => (input (H i)).bits) d := by
  have h := dimensions H
  have m := (cn 2).mul h.tau
  have q := h.n.mul ((cn 64).mul h.limbs)
  have Q := h.n.mul ((cn 128).mul h.limbs)
  have two := cn 2
  have one := cn 1
  have pk := (two.mul ((h.left.add h.tau).mul Q)).add
    ((two.mul q).add ((two.mul (m.mul q)).add ((two.mul (h.helpers.mul q)).add
      (((h.ell.mul m).mul q).add (two.mul (h.companions.mul Q))))))
  have bp := (t.add one).add ((t.mul (h.ell.add one)).add (t.mul (h.W.mul (h.w.add one))))
  have len (n : ℕ) : (Enum.list (α := Fin n)).length = n := List.length_finRange
  simp only [input,masterCode,pkCode,wide,narrow,Codec.poly,Codec.vec,Codec.pair,bpCode,finCode,len]
  exact ((pk.add (h.left.mul (h.tau.mul q))).add bp).weaken (by simp)

theorem parser :
    PolyCost (fun i => pkRead (A i)+(A i).mBar*((A i).tau*qRead (A i))+DecNet.bpRead (A i)+
      verifyCost (input (H i)).bits) (2*d) := by
  have h := dimensions H
  have sm := (cn 64).mul h.limbs
  have q := h.n.mul (sm.mul (polyStep sm))
  have b := DecNet.parsePoly H t
  have pk : PolyCost (fun i => pkRead (A i)) (d+d) :=
    b.mono fun i => (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have bp : PolyCost (fun i => DecNet.bpRead (A i)) (d+d) := b.mono fun _ => Nat.le_add_left _ _
  have a := inputPoly H t
  have check := ((a.mul (cn 1)).add a).add (cn 1)
  exact (((pk.add (h.left.mul (h.tau.mul q))).add bp).add check).weaken (by simp; omega)

theorem eval : PolyCost (fun i => DecNet.evalCost (A i)) (2*d) :=
  ((DecNet.decryptPoly H t).mono (f := fun i => DecNet.evalCost (A i)) (fun _ =>
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))).weaken (by omega)

include k in
theorem anchors : PolyCost (fun i => anchorsCost (A i) (K i)) (3*d) :=
  ((eval H t).add (polyRows (dimensions H).W ((ring H).2.2.1.add (column H k)))).weaken
    (by simp)

include k in
theorem body {P : ∀ i, Profile (A i)} (L : ∀ i, Limits (P i) (K i))
    (g : ℕ → BlockSampler.Factors) : PolyCost (fun i => bodyCost (A i) (K i) (g i)) (3*d) := by
  have h := dimensions H
  have s : PolyCost (fun i => CDT.shift (Noise.params (noise (A i) (g i)))) d :=
    k.mono fun i => (L i).sigma
  have a := coeffPoly s (((cn 64).mul h.limbs).weaken (Nat.zero_le d))
  have b := polyRows h.key (polyRows h.n a)
  exact ((b.add (((anchors H k t).add (checked H)).add (cn 1))).add (cn 1)).weaken
    (by simp)

omit H t in
def Family (H : ∀ i, FinitePE.Fits (A i)) (N U : ℕ → ℕ) (R : ∀ i, Run (A i)) (e : ℕ) :=
  ∃ C : ∀ i, Circuit (stage (H i) (N i) (R i)),
    (∀ i, Size (H i) (N i) (U i) (R i) (C i)) ∧
    PolyCost (fun i => (C i).gates.length) e ∧
    PolyCost (fun i => (C i).cells) e ∧
    PolyCost (fun i => (program (C i)).compile.states) (2*e) ∧
    PolyCost (fun i => (program (C i)).compile.time) (2*e) ∧
    PolyCost (fun i => (program (C i)).compile.descLen) (4*e) ∧
    PolyCost (fun i => (program (C i)).compile.cost) (4*e)

theorem family {N U : ℕ → ℕ} {R : ∀ i, Run (A i)} {e : ℕ}
    (le : 2*d ≤ e) (n : PolyCost N e) (u : PolyCost U e) (l : ∀ i, Body (N i) (U i) (R i)) :
    Family H N U R e := by
  choose C ok using fun i => realize (H i) (l i)
  have w : PolyCost (fun i => work (H i) (U i)) e :=
    (((parser H t).add u).add (cn 1)).weaken (by omega)
  have a := inputPoly H t
  have one := cn 1
  have two := cn 2
  have g : PolyCost (fun i => (C i).gates.length) e :=
    (((((a.add two).add (w.mul (cn 3))).add one).add (outputPoly H)).weaken
      (b := e) (by omega)).mono (fun i => (ok i).2.1)
  have c : PolyCost (fun i => (C i).cells) e :=
    (((((n.add a).add one).add w).add one).weaken (b := e) (by omega)).mono
      (fun i => (ok i).1.le)
  have b := (g.mul ((two.mul c).add one)).add one
  have st := (two.mul (n.add one)).add (b.mul two)
  have tm := n.add ((n.add two).add b)
  have de := (((cn 6).mul st).mul (cn 3)).mul ((cn 8).add st)
  exact ⟨C,ok,g,c,(st.weaken (b := 2*e) (by simp; omega)).mono (fun i => (resources (C i)).2.1),
    (tm.weaken (b := 2*e) (by simp; omega)).mono (fun i => (resources (C i)).1),
    (de.weaken (b := 4*e) (by simp; omega)).mono (fun i => (resources (C i)).2.2),
    (polynomial C g c n).weaken (by simp; omega)⟩

include k in
theorem classicalFamily {P : ∀ i, Profile (A i)} {f : ℕ → BlockSampler.Factors}
    (L : ∀ i, Limits (P i) (K i)) (W : ∀ i, WideEnough (A i) (K i))
    (z : ∀ i, BlockSampler.Initialized (P i) (f i)) (g : ℕ → BlockSampler.Factors) :
    Family H (fun i => keyBits (A i)) (fun i => bodyCost (A i) (K i) (g i))
      (fun i => classicalRun (H i) (z i) (g i)) (3*d) :=
  family H t (by omega) ((lengths H).2.2.weaken (Nat.zero_le _)) (body H k t L g)
    fun i => classicalBody (H i) (z i) (g i) (L i) (W i)

end Bounds

end
end ExpLUTSaved.KeyNet
