import PE.ExpLUT.Practical.CircuitSetup

/-! Size of an indexed family. The varying cost of the 70 factors is already
charged in the gate count. Only the CDT shift, not the numerical sigma, has
to be linearly bounded. No hypothesis on the numerical CRT product. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.SetupNet
open Net RingNet CoinLoader.Gates SigabaNeo SigabaNeo.Encode
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

private theorem polyRows {n u : ℕ → ℕ} {a b : ℕ}
    (x : PolyCost n a) (y : PolyCost u b) :
    PolyCost (fun i => rows (n i) (u i)) (a+b) := by
  exact ((x.mul y).add x).weaken (max_le le_rfl (Nat.le_add_right _ _))

private theorem polyStep {k : ℕ → ℕ} (hk : PolyCost k 1) :
    PolyCost (fun i => modStep (k i)) 1 :=
  ((((hk.add (PolyCost.const 1)).mul (PolyCost.const 5)).add
    ((hk.add (PolyCost.const 2)).mul (PolyCost.const 5))).add
      ((hk.add (PolyCost.const 1)).mul (PolyCost.const 4))).add
        ((hk.add (PolyCost.const 1)).mul (PolyCost.const 3))

private theorem polyAdd {k : ℕ → ℕ} (hk : PolyCost k 1) :
    PolyCost (fun i => addCost (k i)) 2 :=
  ((hk.add (PolyCost.const 1)).mul (PolyCost.const 5)).add
    ((hk.add (PolyCost.const 1)).mul (polyStep hk))

private theorem polyMul {k : ℕ → ℕ} (hk : PolyCost k 1) :
    PolyCost (fun i => mulCost (k i)) 2 :=
  (hk.mul ((hk.add hk).mul (PolyCost.const 8))).add ((hk.add hk).mul (polyStep hk))

private theorem coeffPoly {B : ℕ → Noise.Config} {k : ℕ → ℕ}
    (hc : PolyCost (fun i => CDT.shift (Noise.params (B i))) 1) (hk : PolyCost k 1) :
    PolyCost (fun i => coeffCost (B i) (k i)) 2 := by
  have hw := hc.add (PolyCost.const 10)
  have hb := hw.add (PolyCost.const 3)
  have ht := (hw.add (PolyCost.const 65)).add (PolyCost.const 129)
  have hs := ((PolyCost.const (65*3)).add ((hw.add (PolyCost.const 65)).mul
    (PolyCost.const 5))).add ((hw.add (PolyCost.const 65)).mul (ht.mul (PolyCost.const 8)))
  have mass := (((ht.mul ((ht.add ht).mul (PolyCost.const 8))).add
    (PolyCost.const (70*CDT.fCost))).add (ht.mul (PolyCost.const 4))).add (PolyCost.const (64*3))
  have attempt := ((((((PolyCost.const CDT.tableCost).add (hw.mul (PolyCost.const 5))).add
    (hs.add mass)).add (PolyCost.const CDT.acceptCost)).add (PolyCost.const (2*3))).add
    (hb.mul (PolyCost.const 5))).add (hb.mul (PolyCost.const 3))
  have batch := (PolyCost.const 128).mul
    ((attempt.add (hb.mul (PolyCost.const 4))).add (hb.mul (PolyCost.const 3)))
  have hu : PolyCost (fun i => Noise.unitCost (B i)) 2 :=
    (batch.add ((hb.mul (PolyCost.const 4)).add (hb.mul (PolyCost.const 3)))).mono
      fun i => by unfold Noise.unitCost; split; exact Nat.zero_le _; exact le_rfl
  have ms := polyStep hk
  have plus := polyAdd hk
  have times := polyMul hk
  exact (((hu.add (hb.mul (PolyCost.const 4))).add (hb.mul ms)).add
    (times.add plus)).add (hk.mul (PolyCost.const 3))

private theorem crtPoly {n l k : ℕ → ℕ} (hn : PolyCost n 1) (hl : PolyCost l 1)
    (hk : PolyCost k 1) : PolyCost (fun i => crtCost (n i) (l i) (k i)) 4 := by
  have res := ((PolyCost.const (128*Residue.trialCost+65*4)).add
    ((PolyCost.const 65).mul (polyStep hk))).add (polyAdd hk)
  exact ((polyRows hl (polyRows hn res)).add
    (hn.mul (hl.mul ((polyMul hk).add (polyAdd hk))))).add (PolyCost.const 1)

structure Linear (P : ℕ → Params) (F : ℕ → CDT.Factors) : Prop where
  n : PolyCost (fun i => (P i).n) 1
  limbs : PolyCost (fun i => (P i).qPrimes.length) 1
  left : PolyCost (fun i => (P i).mBar) 1
  tau : PolyCost (fun i => (P i).tau) 1
  ell : PolyCost (fun i => (P i).ell) 1
  helpers : PolyCost (fun i => FinitePE.helpers (P i)) 1
  companions : PolyCost (fun i => companions (P i)) 1
  shift : PolyCost (fun i => CDT.shift (Noise.params ⟨(P i).sigmaT,F i,none⟩)) 1

variable {P : ℕ → Params} {F : ℕ → CDT.Factors} (h : Linear P F)
  (H : ∀ i, FinitePE.Fits (P i))
include h

theorem tapePoly : PolyCost (fun i => FinitePE.setupBits (P i)) 4 := by
  have m := (PolyCost.const 2).mul h.tau
  have countP := (((((h.left.add ((PolyCost.const 4).mul (h.left.add h.tau))).add
    (PolyCost.const 2)).add ((PolyCost.const 2).mul m)).add
      ((PolyCost.const 2).mul h.helpers)).add (h.ell.mul m)).add
        ((PolyCost.const 4).mul h.companions)
  exact (((h.left.mul h.tau).mul h.n).mul (PolyCost.const FinitePE.db)).add
    (((countP.mul h.limbs).mul h.n).mul (PolyCost.const FinitePE.ub))

include H
theorem outputPoly : PolyCost (fun i => (FinitePE.masterCode (H i)).bits) 4 := by
  have m := (PolyCost.const 2).mul h.tau
  have q := h.n.mul ((PolyCost.const 64).mul h.limbs)
  have Q := h.n.mul ((PolyCost.const 128).mul h.limbs)
  have two := PolyCost.const 2
  have width := ((two.mul ((h.left.add h.tau).mul Q)).add
    ((two.mul q).add ((two.mul (m.mul q)).add ((two.mul (h.helpers.mul q)).add
      (((h.ell.mul m).mul q).add (two.mul (h.companions.mul Q))))))).add
        (h.left.mul (h.tau.mul q))
  apply width.mono
  intro i
  have len (n : ℕ) : (Enum.list (α := Fin n)).length = n := List.length_finRange
  simp only [FinitePE.masterCode,FinitePE.pkCode,FinitePE.wide,FinitePE.narrow,
    FinitePE.Codec.poly,FinitePE.Codec.vec,FinitePE.Codec.pair,len,Params.mB,FinitePE.m]
  exact le_rfl

theorem workPoly : PolyCost (fun i => work (P i) (F i)) 6 := by
  have k := (PolyCost.const 64).mul h.limbs
  have K := (PolyCost.const 128).mul h.limbs
  have ll : PolyCost (fun i => ((P i).qPrimes ++ (P i).pPrimes).length) 1 :=
    (h.limbs.add h.limbs).mono fun i => by rw [List.length_append,(H i).alg.2.1.2.1]
  have nq := crtPoly h.n h.limbs k
  have wq := crtPoly h.n ll K
  have a := polyAdd k
  have b := polyMul k
  have conv := h.n.mul ((b.add b).add a)
  have right := (h.left.mul (conv.add a)).add (b.add a)
  have K1 := K.add (PolyCost.const 1)
  have div := K1.mul (((K1.mul (polyStep K1)).add (K1.mul (PolyCost.const 4))).add
    (PolyCost.const 1))
  have lift := ((((((right.add (K1.mul (PolyCost.const 5))).add div).add
    (K1.mul (polyStep k))).add (b.add a)).add (k.mul (polyStep K))).add (polyMul K)).add
      (polyAdd K)
  have two := PolyCost.const 2
  have one := PolyCost.const 1
  have m := two.mul h.tau
  have t := polyRows h.left (polyRows h.tau (polyRows h.n (coeffPoly
    (B := fun i => ⟨(P i).sigmaT,F i,none⟩) h.shift k)))
  have aa := polyRows two (polyRows (h.left.add h.tau) ((wq.add (h.n.mul lift)).add one))
  have f := ((polyRows two (polyRows h.companions wq)).add (PolyCost.const 0)).add one
  have top := ((polyRows (h.ell.mul m) nq).add f).add one
  have help := ((polyRows two (polyRows h.helpers nq)).add top).add one
  have init := ((polyRows two (polyRows m nq)).add help).add one
  have d := ((polyRows two nq).add init).add one
  exact (t.add (((polyRows h.left nq).add ((aa.add d).add one)).add one)).add one

omit h in
private theorem sizes (i : ℕ) : ∃ C : Circuit (stage (H i) (F i)),
    C.gates.length ≤ work (P i) (F i)*3+((FinitePE.masterCode (H i)).bits+1) ∧
    C.cells ≤ FinitePE.setupBits (P i)+work (P i) (F i)+1 := by
  obtain ⟨C,a,b,_⟩ := realize (H i) (F i)
  exact ⟨C,b,a.le⟩

omit h H in
private theorem compiled {s : ℕ → Stage} (C : ∀ i, Circuit (s i))
    (g : PolyCost (fun i => (C i).gates.length) 6) (c : PolyCost (fun i => (C i).cells) 6)
    (t : PolyCost (fun i => (s i).coinCount) 4) :
    PolyCost (fun i => (program (C i)).compile.cost) 24 :=
  (polynomial C g c t).weaken (by decide)

omit h H in
private theorem indexed {s : ℕ → Stage} {w t b : ℕ → ℕ}
    (size : ∀ i, ∃ C : Circuit (s i), C.gates.length ≤ w i*3+(b i+1) ∧
      C.cells ≤ t i+w i+1)
    (hw : PolyCost w 6) (ht : PolyCost t 4) (hb : PolyCost b 4)
    (he : ∀ i, (s i).coinCount = t i) :
    ∃ C : ∀ i, Circuit (s i),
      PolyCost (fun i => (C i).gates.length) 6 ∧ PolyCost (fun i => (C i).cells) 6 ∧
      PolyCost (fun i => (program (C i)).compile.cost) 24 := by
  choose C ok using size
  have g : PolyCost (fun i => (C i).gates.length) 6 :=
    ((hw.mul (PolyCost.const 3)).add (hb.add (PolyCost.const 1))).mono
      (fun i => (ok i).1)
  have c : PolyCost (fun i => (C i).cells) 6 :=
    ((ht.add hw).add (PolyCost.const 1)).mono (fun i => (ok i).2)
  exact ⟨C,g,c,compiled C g c (ht.mono (fun i => (he i).le))⟩

theorem family :
    ∃ C : ∀ i, Circuit (stage (H i) (F i)),
      PolyCost (fun i => (C i).gates.length) 6 ∧ PolyCost (fun i => (C i).cells) 6 ∧
      PolyCost (fun i => (program (C i)).compile.cost) 24 := by
  exact indexed (sizes H) (workPoly h H) (tapePoly h) (outputPoly h H) (fun _ => rfl)

end
end ExpLUTSaved.SetupNet
