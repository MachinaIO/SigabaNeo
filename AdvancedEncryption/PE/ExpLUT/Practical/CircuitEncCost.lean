import PE.ExpLUT.Practical.CircuitEnc

/-! Explicit polynomial bounds for the whole Enc circuit and its compiled
machine, including parsing, failure, head movement and description length. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.EncNet
open Net RingNet SigabaNeo SigabaNeo.Encode CoinLoader.Gates BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

private theorem polyRows {n u : ℕ → ℕ} {a b : ℕ}
    (x : PolyCost n a) (y : PolyCost u b) :
    PolyCost (fun i => rows (n i) (u i)) (a+b) := by
  exact ((x.mul y).add x).weaken (max_le le_rfl (Nat.le_add_right _ _))

variable {d : ℕ}

private theorem polyStep {k : ℕ → ℕ} (hk : PolyCost k d) :
    PolyCost (fun i => modStep (k i)) d :=
  (((((hk.add (PolyCost.const 1)).mul (PolyCost.const 5)).add
    ((hk.add (PolyCost.const 2)).mul (PolyCost.const 5))).add
      ((hk.add (PolyCost.const 1)).mul (PolyCost.const 4))).add
        ((hk.add (PolyCost.const 1)).mul (PolyCost.const 3))).weaken (by simp)

private theorem polyAdd {k : ℕ → ℕ} (hk : PolyCost k d) :
    PolyCost (fun i => addCost (k i)) (2*d) :=
  (((hk.add (PolyCost.const 1)).mul (PolyCost.const 5)).add
    ((hk.add (PolyCost.const 1)).mul (polyStep hk))).weaken (by simp; omega)

private theorem polyMul {k : ℕ → ℕ} (hk : PolyCost k d) :
    PolyCost (fun i => mulCost (k i)) (2*d) :=
  ((hk.mul ((hk.add hk).mul (PolyCost.const 8))).add ((hk.add hk).mul (polyStep hk))).weaken (by simp; omega)

private theorem coeffPoly {B : ℕ → Noise.Config} {k : ℕ → ℕ}
    (hc : PolyCost (fun i => CDT.shift (Noise.params (B i))) d) (hk : PolyCost k d) :
    PolyCost (fun i => coeffCost (B i) (k i)) (2*d) := by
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
  have hu : PolyCost (fun i => Noise.unitCost (B i)) (2*d) :=
    ((batch.add ((hb.mul (PolyCost.const 4)).add (hb.mul (PolyCost.const 3)))).weaken (b := 2*d) (by simp; omega)).mono
      fun i => by unfold Noise.unitCost; split; exact Nat.zero_le _; exact le_rfl
  have ms := polyStep hk
  have plus := polyAdd hk
  have times := polyMul hk
  exact ((((hu.add (hb.mul (PolyCost.const 4))).add (hb.mul ms)).add
    (times.add plus)).add (hk.mul (PolyCost.const 3))).weaken (by simp; omega)


structure Scales (P : ℕ → Params) (F : ℕ → Factors) (d : ℕ) : Prop where
  n : PolyCost (fun i => (P i).n) d
  limbs : PolyCost (fun i => (P i).qPrimes.length) d
  left : PolyCost (fun i => (P i).mBar) d
  tau : PolyCost (fun i => (P i).tau) d
  ell : PolyCost (fun i => (P i).ell) d
  helpers : PolyCost (fun i => FinitePE.helpers (P i)) d
  companions : PolyCost (fun i => AdvancedEncryption.ExpLUT.Practical.companions (P i)) d
  alphabet : PolyCost (fun i => (P i).alphabet) d
  shift : PolyCost (fun i => CDT.shift (Noise.params (config (P i) (F i)))) d

abbrev Linear (P : ℕ → Params) (F : ℕ → Factors) := Scales P F 1

variable {P : ℕ → Params} {F : ℕ → Factors} (h : Scales P F d)
  (H : ∀ i, FinitePE.Fits (P i))

include h
theorem tapePoly : PolyCost (fun i => encBits (P i)) (3*d) := by
  have m := (PolyCost.const 2).mul h.tau
  have count := (((((h.left.add h.tau).add (PolyCost.const 1)).add m).add
    h.helpers).add (h.ell.mul m)).add h.companions
  apply (((h.n.mul (PolyCost.const ub)).add ((count.mul h.n).mul (PolyCost.const db))).weaken (b := 3*d) (by simp; omega)).mono
  intro i
  unfold encBits
  apply Nat.add_le_add_left
  split
  · exact Nat.zero_le _
  exact le_rfl

theorem rawPoly : PolyCost (fun i => rawCost (P i) (F i)) (5*d) := by
  have k := (PolyCost.const 64).mul h.limbs
  have K := (PolyCost.const 128).mul h.limbs
  have m := (PolyCost.const 2).mul h.tau
  have a := polyRows h.n (coeffPoly h.shift (k.weaken (by simp)))
  have b := polyRows h.n (coeffPoly h.shift (K.weaken (by simp)))
  have one := PolyCost.const 1
  have residue := ((PolyCost.const (128*Residue.trialCost+65*4)).add
    ((PolyCost.const 65).mul (polyStep K))).add (polyAdd K)
  have secret := polyRows h.n ((residue.add ((polyMul K).add (polyAdd K))).add one)
  have c := ((polyRows h.companions b).add (PolyCost.const 0)).add one
  have top := ((polyRows (h.ell.mul m) a).add c).add one
  have help := ((polyRows h.helpers a).add top).add one
  have init := ((polyRows m a).add help).add one
  have msg := (a.add init).add one
  exact ((secret.add (((polyRows (h.left.add h.tau) b).add msg).add one)).add one).weaken (by simp; omega)

theorem parsePoly : PolyCost (fun i => pkRead (P i)+attrRead (P i)) (5*d) := by
  have k := (PolyCost.const 64).mul h.limbs
  have K := (PolyCost.const 128).mul h.limbs
  have q := h.n.mul (k.mul (polyStep k))
  have Q := h.n.mul (K.mul (polyStep K))
  have two := PolyCost.const 2
  have m := two.mul h.tau
  have pk := (two.mul ((h.left.add h.tau).mul Q)).add
    ((two.mul q).add ((two.mul (m.mul q)).add ((two.mul (h.helpers.mul q)).add
      (((h.ell.mul m).mul q).add (two.mul (h.companions.mul Q))))))
  exact (pk.add ((h.ell.mul (h.alphabet.mul (polyStep h.alphabet))).add (PolyCost.const 0))).weaken (by simp; omega)

theorem bodyPoly : PolyCost (fun i => bodyCost (P i)) (6*d) := by
  have k := (PolyCost.const 64).mul h.limbs
  have K := (PolyCost.const 128).mul h.limbs
  have a := polyAdd k
  have A := polyAdd K
  have b := polyMul k
  have B := polyMul K
  have z := PolyCost.const 0
  have four := PolyCost.const 4
  have n := h.n
  have qAdd := n.mul a
  have QAdd := n.mul A
  have qSub := n.mul (b.add a)
  have QSub := n.mul (B.add A)
  have qMul := n.mul (n.mul ((b.add b).add a))
  have QMul := n.mul (n.mul ((B.add B).add A))
  have aut := n.mul (n.mul ((b.add a).add a))
  have big := z.add (n.mul (n.mul ((B.add A).add A)))
  have choice := k.mul (PolyCost.const 3)
  have sq := n.mul ((((K.mul (polyStep k)).add (K.mul four)).add choice).add a)
  have pay := ((sq.add aut).add qMul).add qAdd
  have common := ((sq.add qMul).add qAdd).add qAdd
  have fst := (QMul.add QAdd).add QAdd
  have msg := (common.add (n.mul choice)).add qAdd
  have helper := (common.add pay).add qSub
  have sh := n.mul (h.alphabet.mul ((h.alphabet.mul four).add choice))
  have top := ((((sh.add pay).add qMul).add ((sq.add (z.add aut)).add qMul)).add qSub).add qAdd
  have ctr := (((k.mul (PolyCost.const (modStep 32))).add (PolyCost.const (32*4))).add
    (PolyCost.const (2100*3))).add (PolyCost.const (2100*5))
  have dig := ((((ctr.add (PolyCost.const (62*roundCost))).add (PolyCost.const bitCost)).add
    ((PolyCost.const 32).mul (polyStep K))).add (K.mul (PolyCost.const 3))).add A
  have sub := (big.add ((qSub.add aut).add (n.mul (dig.add B)))).add QMul
  have comp := ((((big.add QMul).add QAdd).add QAdd).add sub).add QSub
  have m := (PolyCost.const 2).mul h.tau
  exact (((((((h.left.add h.tau).mul fst).add msg).add (m.mul helper)).add
    (h.helpers.mul helper)).add ((h.ell.mul m).mul top)).add (h.companions.mul comp)).weaken (by simp; omega)

include H
theorem inputPoly : PolyCost (fun i => (input (H i)).bits) (4*d) := by
  have m := (PolyCost.const 2).mul h.tau
  have q := h.n.mul ((PolyCost.const 64).mul h.limbs)
  have Q := h.n.mul ((PolyCost.const 128).mul h.limbs)
  have two := PolyCost.const 2
  have pk := (two.mul ((h.left.add h.tau).mul Q)).add
    ((two.mul q).add ((two.mul (m.mul q)).add ((two.mul (h.helpers.mul q)).add
      (((h.ell.mul m).mul q).add (two.mul (h.companions.mul Q))))))
  apply ((pk.add ((h.ell.mul h.alphabet).add (PolyCost.const 1))).weaken (b := 4*d) (by simp; omega)).mono
  intro i
  have len (n : ℕ) : (Enum.list (α := Fin n)).length = n := List.length_finRange
  simp only [input,pkCode,wide,narrow,Codec.poly,Codec.vec,Codec.pair,attrCode,finCode,
    bit,len,Params.mB,FinitePE.m]
  exact le_rfl

theorem outputPoly : PolyCost (fun i => (ctCode (H i)).bits) (4*d) := by
  have m := (PolyCost.const 2).mul h.tau
  have q := h.n.mul ((PolyCost.const 64).mul h.limbs)
  have Q := h.n.mul ((PolyCost.const 128).mul h.limbs)
  have width := ((h.left.add h.tau).mul Q).add (q.add ((m.mul q).add
    ((h.helpers.mul q).add (((h.ell.mul m).mul q).add (h.companions.mul Q)))))
  apply (width.weaken (b := 4*d) (by simp; omega)).mono
  intro i
  have len (n : ℕ) : (Enum.list (α := Fin n)).length = n := List.length_finRange
  simp only [ctCode,wide,narrow,Codec.poly,Codec.vec,Codec.pair,len,Params.mB,FinitePE.m]
  exact le_rfl

theorem workPoly : PolyCost (fun i => work (H i) (F i)) (6*d) := by
  have a := inputPoly h H
  have one := PolyCost.const 1
  have check := ((a.mul one).add a).add one
  exact ((((parsePoly h).add check).add (((rawPoly h).add (bodyPoly h)).add one)).add one).weaken (by simp)

omit h H in
theorem machinePoly {s : ℕ → Stage} (C : ∀ i, Circuit (s i))
    (hg : PolyCost (fun i => (C i).gates.length) (6*d))
    (hc : PolyCost (fun i => (C i).cells) (6*d)) (ht : PolyCost (fun i => (s i).coinCount) (3*d)) :
    PolyCost (fun i => (program (C i)).compile.states) (12*d) ∧
    PolyCost (fun i => (program (C i)).compile.time) (12*d) ∧
    PolyCost (fun i => (program (C i)).compile.descLen) (24*d) ∧
    PolyCost (fun i => (program (C i)).compile.cost) (24*d) := by
  have two := PolyCost.const 2
  have one := PolyCost.const 1
  have b := (hg.mul ((two.mul hc).add one)).add one
  have st := (two.mul (ht.add one)).add (b.mul two)
  have tm := ht.add ((ht.add two).add b)
  have de := (((PolyCost.const 6).mul st).mul (PolyCost.const 3)).mul
    ((PolyCost.const 8).add st)
  exact ⟨(st.weaken (b := 12*d) (by simp; omega)).mono (fun i => (resources (C i)).2.1),
    (tm.weaken (b := 12*d) (by simp; omega)).mono (fun i => (resources (C i)).1),
    (de.weaken (b := 24*d) (by simp; omega)).mono (fun i => (resources (C i)).2.2),
    (polynomial C hg hc ht).weaken (by simp; omega)⟩

theorem family :
    ∃ C : ∀ i, Circuit (EncNet.stage (H i) (F i)),
      (∀ i, Size (H i) (F i) (C i)) ∧
      PolyCost (fun i => (C i).gates.length) (6*d) ∧
      PolyCost (fun i => (C i).cells) (6*d) ∧
      PolyCost (fun i => (program (C i)).compile.states) (12*d) ∧
      PolyCost (fun i => (program (C i)).compile.time) (12*d) ∧
      PolyCost (fun i => (program (C i)).compile.descLen) (24*d) ∧
      PolyCost (fun i => (program (C i)).compile.cost) (24*d) := by
  choose C ok using fun i => realize (H i) (F i)
  have w := workPoly h H
  have t := tapePoly h
  have a := inputPoly h H
  have one := PolyCost.const 1
  have g : PolyCost (fun i => (C i).gates.length) (6*d) :=
    (((((a.add (PolyCost.const 2)).add (w.mul (PolyCost.const 3))).add one).add
      (outputPoly h H)).weaken (b := 6*d) (by simp)).mono (fun i => (ok i).2.1)
  have c : PolyCost (fun i => (C i).cells) (6*d) :=
    (((((t.add a).add one).add w).add one).weaken (b := 6*d) (by simp)).mono (fun i => (ok i).1.le)
  exact ⟨C,ok,g,c,machinePoly C g c t⟩

end
end ExpLUTSaved.EncNet
