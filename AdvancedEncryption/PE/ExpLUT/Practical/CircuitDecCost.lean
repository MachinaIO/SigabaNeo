import PE.ExpLUT.Practical.CircuitDec
import PE.ExpLUT.Practical.CircuitDimensions

/-! Dec complexity in terms of the degree of the padded program depth.
The remaining dimensions follow directly from FinitePE.Fits. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.DecNet
open EncNet Net RingNet SigabaNeo SigabaNeo.Encode CoinLoader.Gates FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

private theorem steps {k : ℕ → ℕ} {d : ℕ} (hk : PolyCost k d) :
    PolyCost (fun i => modStep (k i)) d :=
  (((((hk.add (PolyCost.const 1)).mul (PolyCost.const 5)).add
    ((hk.add (PolyCost.const 2)).mul (PolyCost.const 5))).add
      ((hk.add (PolyCost.const 1)).mul (PolyCost.const 4))).add
        ((hk.add (PolyCost.const 1)).mul (PolyCost.const 3))).weaken (by simp)

private theorem additions {k : ℕ → ℕ} (hk : PolyCost k 0) :
    PolyCost (fun i => addCost (k i)) 0 :=
  ((hk.add (PolyCost.const 1)).mul (PolyCost.const 5)).add
    ((hk.add (PolyCost.const 1)).mul (steps hk))

private theorem products {k : ℕ → ℕ} (hk : PolyCost k 0) :
    PolyCost (fun i => mulCost (k i)) 0 :=
  (hk.mul ((hk.add hk).mul (PolyCost.const 8))).add ((hk.add hk).mul (steps hk))

variable {P : ℕ → Params} {d : ℕ} (H : ∀ i, FinitePE.Fits (P i))
  (t : PolyCost (fun i => (P i).tMax) d)

include H t
theorem inputPoly : PolyCost (fun i => (input (H i)).bits) d := by
  have h := dimensions H
  have m := (PolyCost.const 2).mul h.tau
  have q := h.n.mul ((PolyCost.const 64).mul h.limbs)
  have Q := h.n.mul ((PolyCost.const 128).mul h.limbs)
  have two := PolyCost.const 2
  have one := PolyCost.const 1
  have pk := (two.mul ((h.left.add h.tau).mul Q)).add
    ((two.mul q).add ((two.mul (m.mul q)).add ((two.mul (h.helpers.mul q)).add
      (((h.ell.mul m).mul q).add (two.mul (h.companions.mul Q))))))
  have ct := ((h.left.add h.tau).mul Q).add (q.add ((m.mul q).add
    ((h.helpers.mul q).add (((h.ell.mul m).mul q).add (h.companions.mul Q)))))
  have bp := (t.add one).add ((t.mul (h.ell.add one)).add (t.mul (h.W.mul (h.w.add one))))
  apply (((pk.add ((h.key.mul q).add ct)).add bp).weaken (b := d) (by simp)).mono
  intro i
  have len (n : ℕ) : (Enum.list (α := Fin n)).length = n := List.length_finRange
  simp only [input,decCode,pkCode,keyCode,ctCode,wide,narrow,Codec.poly,Codec.vec,Codec.pair,
    bpCode,finCode,len,Params.mB,FinitePE.m]
  exact le_rfl

theorem parsePoly : PolyCost (fun i => pkRead (P i)+((P i).keyLength*qRead (P i)+
    ctRead (P i))+bpRead (P i)) (d+d) := by
  have h := dimensions H
  have k := (PolyCost.const 64).mul h.limbs
  have K := (PolyCost.const 128).mul h.limbs
  have q := h.n.mul (k.mul (steps k))
  have Q := h.n.mul (K.mul (steps K))
  have two := PolyCost.const 2
  have m := two.mul h.tau
  have pk := (two.mul ((h.left.add h.tau).mul Q)).add
    ((two.mul q).add ((two.mul (m.mul q)).add ((two.mul (h.helpers.mul q)).add
      (((h.ell.mul m).mul q).add (two.mul (h.companions.mul Q))))))
  have ct := ((h.left.add h.tau).mul Q).add (q.add ((m.mul q).add
    ((h.helpers.mul q).add (((h.ell.mul m).mul q).add (h.companions.mul Q)))))
  have one := PolyCost.const 1
  have three := PolyCost.const 3
  have a := t.add one
  have b := h.ell.add one
  have c := h.w.add one
  have x := b.mul (steps b)
  have y := c.mul (steps c)
  have cmp := a.mul (PolyCost.const 4)
  have rd := (a.mul (steps a)).add ((t.mul x).add (t.mul (h.W.mul y)))
  have ed := (cmp.add (a.mul three)).add ((t.mul ((cmp.add x).add (b.mul three))).add
    (t.mul (h.W.mul ((cmp.add y).add (c.mul three)))))
  exact ((pk.add ((h.key.mul q).add ct)).add (rd.add ed)).weaken (by simp)

theorem decryptPoly : PolyCost (fun i => decryptCost (P i)) (d+d) := by
  have h := dimensions H
  have z := PolyCost.const 0
  have one := PolyCost.const 1
  have two := PolyCost.const 2
  have four := PolyCost.const 4
  have k := (PolyCost.const 64).mul h.limbs
  have K := (PolyCost.const 128).mul h.limbs
  have K1 := K.add one
  have n := h.n
  have m := two.mul h.tau
  have a := additions k
  have b := products k
  have plus := n.mul a
  have sub := n.mul (b.add a)
  have mul := n.mul (n.mul ((b.add b).add a))
  have aut := n.mul (n.mul ((b.add a).add a))
  have choice := k.mul (PolyCost.const 3)
  have mux := n.mul choice
  have ctr := (((k.mul (PolyCost.const (modStep 32))).add (PolyCost.const (32*4))).add
    (PolyCost.const (2100*3))).add (PolyCost.const (2100*5))
  have dig := n.mul (((((ctr.add (PolyCost.const (62*roundCost))).add (PolyCost.const bitCost)).add
    ((PolyCost.const 32).mul (steps k))).add choice).add a)
  have div := K1.mul (((K1.mul (steps K1)).add (K1.mul four)).add one)
  have down := n.mul (((K1.mul (PolyCost.const 5)).add div).add (K1.mul (steps k)))
  have dc := (z.add (n.mul (products K))).add down
  have r := m.add two
  have c := (h.key.add m).add one
  have auto := z.add aut
  have fromT := (z.add (auto.add dig)).add mul
  have fromL := (z.add ((sub.add aut).add dig)).add mul
  have prod := n.mul (m.mul (((dc.add (z.add dig)).add mul).add a))
  have comp := n.mul (h.tau.mul (prod.add a))
  have up := ((n.mul (h.tau.mul (fromT.add a))).add comp).add plus
  have low := ((n.mul (h.tau.mul (((fromT.add fromL).add plus).add a))).add comp).add plus
  have mix := (r.mul (c.mul up)).add (c.mul low)
  have ell := h.ell.add one
  have pickU := up.add (ell.mul ((up.add (ell.mul four)).add mux))
  have pickL := low.add (ell.mul ((low.add (ell.mul four)).add mux))
  have read := (r.mul (c.mul pickU)).add (c.mul pickL)
  have rot := (r.mul (c.mul auto)).add (c.mul auto)
  have pr := n.mul (m.mul (((z.add (z.add dig)).add mul).add a))
  have post := (r.mul (c.mul pr)).add (c.mul ((z.add pr).add plus))
  have radix := rot.add (mix.add post)
  have cmp := (t.add one).mul four
  have ent := cmp.add mux
  have w := h.w.add one
  have pick := ent.add (w.mul ((ent.add (w.mul four)).add mux))
  have layer := ((n.mul (h.W.mul (pick.add a))).add z).add mul
  have pt := n.mul (m.mul (((z.add (layer.add dig)).add mul).add a))
  have weigh := n.mul (h.W.mul (pt.add a))
  have weight := (r.mul (c.mul weigh)).add (c.mul weigh)
  have update := read.add ((h.W.mul (h.r.mul radix)).add weight)
  have mask := cmp.add ((r.mul (c.mul mux)).add (c.mul mux))
  have tick := update.add mask
  have eval := ((r.mul (c.mul z)).add (c.mul z)).add (t.mul tick)
  have first := (((z.add down).add (z.add down)).add sub).add aut
  have second := ((((z.add z).add sub).add aut).add z).add plus
  have third := ((dc.add dc).add sub).add aut
  have ext := ((first.add second).add third).add ((z.add z).add sub)
  have tail := n.mul (h.key.mul (((ext.add z).add mul).add a))
  have phase := (((z.add z).add sub).add tail).add sub
  have test := (k.add two).mul four
  exact ((eval.add eval).add (phase.add ((test.add test).add one))).weaken (by simp)

theorem workPoly : PolyCost (fun i => work (H i)) (d+d) := by
  have a := inputPoly H t
  have one := PolyCost.const 1
  have check := ((a.mul one).add a).add one
  exact ((((parsePoly H t).add check).add (decryptPoly H t)).add one).weaken (by simp)

theorem family :
    ∃ C : ∀ i, Circuit (DecNet.stage (H i)),
      (∀ i, Size (H i) (C i)) ∧
      PolyCost (fun i => (C i).gates.length) (d+d) ∧
      PolyCost (fun i => (C i).cells) (d+d) ∧
      PolyCost (fun i => (program (C i)).compile.states) (4*d) ∧
      PolyCost (fun i => (program (C i)).compile.time) (4*d) ∧
      PolyCost (fun i => (program (C i)).compile.descLen) (8*d) ∧
      PolyCost (fun i => (program (C i)).compile.cost) (8*d) := by
  choose C ok using fun i => realize (H i)
  have w := workPoly H t
  have a := inputPoly H t
  have z := PolyCost.const 0
  have one := PolyCost.const 1
  have two := PolyCost.const 2
  have g : PolyCost (fun i => (C i).gates.length) (d+d) :=
    (((((a.add two).add (w.mul (PolyCost.const 3))).add one).add one).weaken
      (b := d+d) (by simp)).mono (fun i => (ok i).2.1)
  have c : PolyCost (fun i => (C i).cells) (d+d) :=
    (((((z.add a).add one).add w).add one).weaken (b := d+d) (by simp)).mono
      (fun i => (ok i).1.le)
  have b := (g.mul ((two.mul c).add one)).add one
  have st := (two.mul (z.add one)).add (b.mul two)
  have tm := z.add ((z.add two).add b)
  have de := (((PolyCost.const 6).mul st).mul (PolyCost.const 3)).mul
    ((PolyCost.const 8).add st)
  exact ⟨C,ok,g,c,(st.weaken (b := 4*d) (by simp; omega)).mono (fun i => (resources (C i)).2.1),
    (tm.weaken (b := 4*d) (by simp; omega)).mono (fun i => (resources (C i)).1),
    (de.weaken (b := 8*d) (by simp; omega)).mono (fun i => (resources (C i)).2.2),
    (polynomial C g c z).weaken (by simp; omega)⟩

end
end ExpLUTSaved.DecNet
