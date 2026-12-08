import PE.ExpLUT.Family.LayerReductionReadyKey
import PE.ExpLUT.Family.LayerKeyDecoderClock

namespace AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.MVM AdvancedEncryption.ExpLUT.Prog

/-- Polynomial VM clock and output widths on every polynomial-width input
whose unary literal register has at most one bit. -/
private def Stage (p : ℕ → Code) : Prop :=
  ∀ (l : ℕ → Fin 105 → ℕ) {a : ℕ}, PolyCost (fun t => supB (l t)) a →
    (∀ t, l t (tR rBit1) ≤ 1) → ∃ d b,
      PolyCost (fun t => (compile (p t)).timeBoundT (l t)) d ∧
        PolyCost (fun t => supB ((compile (p t)).lenBoundT (l t))) b

private theorem Stage.seq {p q : ℕ → Code} (hp : Stage p) (hq : Stage q)
    (keep : ∀ t, (p t).writes rBit1 = false) : Stage (fun t => .seq (p t) (q t)) := by
  intro l a bound unit
  obtain ⟨_,_,first,ls⟩ := hp l bound unit
  obtain ⟨_,_,second,out⟩ := hq _ ls (fun t => (XProg.lenBoundT_of_preserves _ _
    (preserves_compile _ _ (keep t)) _).le.trans (unit t))
  exact ⟨_,_,first.add second,out⟩

private theorem stableStage (p : Code) (ng : (compile p).flat.NoGrow) : Stage (fun _ => p) := by
  intro l a bound _
  let flat := (compile p).flat
  let t := (PolyCost.const flat.tbC).mul ((bound.add (PolyCost.const 1)).pow flat.tbD)
  have h n := nongrowing_clock p flat.tbD ng le_rfl (l n) (le_supB _)
  exact ⟨_,_,t.mono fun n => (h n).1,bound.mono fun n => Finset.sup_le fun i _ => (h n).2 i⟩

private theorem appStage (r s : Fin 64) : Stage (fun _ => .app r s) := by
  intro l a bound _
  let cap := bound.add bound
  let time := (((PolyCost.const 4).mul bound).add (PolyCost.const 6)).mul (((PolyCost.const 2).mul cap).add (PolyCost.const 5))
  have h t := append_register_clock r s (l t) (M := supB (l t)+supB (l t))
    (fun i => (le_supB _ i).trans (Nat.le_add_right ..)) (Nat.add_le_add (le_supB ..) (le_supB ..))
  exact ⟨_,_,time.mono fun t => (h t).1.trans (by gcongr; exact le_supB ..),
    cap.mono fun t => Finset.sup_le fun i _ => (h t).2.1 i⟩

private theorem natStage (r : Fin 64) (hr : r ≠ rBit1) (n : ℕ → ℕ) {e : ℕ}
    (cost : PolyCost n e) : Stage (fun t => natC r rBit1 (n t)) := by
  intro l a bound unit
  let cap := bound.add cost
  let time := (((PolyCost.const 24).mul cost).add (PolyCost.const 1)).mul (((PolyCost.const 2).mul cap).add (PolyCost.const 5))
  have h t := unary_offset_clock r rBit1 hr (supB (l t)+n t) (n t) (Nat.le_add_left ..)
    (l t) (fun i => (le_supB _ i).trans (Nat.le_add_right ..)) (unit t)
  exact ⟨_,_,time.mono fun t => (h t).1,cap.mono fun t => Finset.sup_le fun i _ => (h t).2.1 i⟩

private theorem replicateStage : Stage (fun _ => repAppC 1 rCs 0) := by
  intro l a bound _
  let k := PolyCost.const
  let cap := bound.add (bound.mul bound)
  let body := (((k 4).mul bound).add (k 6)).mul (((k 2).mul cap).add (k 5))
  let clock := (bound.mul (((((k 2).mul cap).add (k 3)).add body).add (k 1))).add (k 2)
  have cert t :=
    let L := supB (l t)
    let M := L+L*L
    let T := (4*L+6)*(2*M+5)
    append_loop_clock 1 rCs (.app rCs 0) M L T (fun v => v (tR 0) ≤ L)
      (fun hv h => (hv _).trans h)
      (fun v fit src room => by
        obtain ⟨tm,space,out⟩ := append_register_clock rCs 0 v fit ((Nat.add_le_add_left src _).trans room)
        exact ⟨tm.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 4 src) _)),
          space,(register_width (.app rCs 0) _ _ (by decide +kernel) v).le.trans src,
          out.trans (Nat.add_le_add_left src _)⟩)
      (l t) (fun i => (le_supB _ i).trans (Nat.le_add_right ..)) (le_supB ..)
      (Nat.add_le_add (le_supB ..) (Nat.mul_le_mul_right L (le_supB ..)))
  exact ⟨_,_,clock.mono fun t => (cert t).1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_supB ..)) _),
    cap.mono fun t => Finset.sup_le fun i _ => (cert t).2.1 i⟩

/-- A counted copy of fixed-width chunks. The prefix sets the scratch width
from the template and leaves the accumulator width unchanged on every round. -/
private theorem chunkStage (cnt dst tmp tmpl : Fin 64) (p q : Code)
    (ng : (compile (.seq p q)).flat.NoGrow)
    (scratch : (compile (.seq p q)).flat.widthSource (tR tmp) = some (tR tmpl))
    (acc : (compile (.seq p q)).flat.widthSource (tR dst) = some (tR dst))
    (keep : (Code.seq p (.seq q (.app dst tmp))).writes tmpl = false) :
    Stage (fun _ => .rep cnt (.seq p (.seq q (.app dst tmp)))) := by
  intro l a bound _
  let k := PolyCost.const
  let cap := bound.add (bound.mul bound)
  let flat := (compile (.seq p q)).flat
  let scan := (k flat.tbC).mul ((cap.add (k 1)).pow flat.tbD)
  let step := scan.add ((((k 4).mul bound).add (k 6)).mul (((k 2).mul cap).add (k 5)))
  let clock := (bound.mul (((((k 2).mul cap).add (k 3)).add step).add (k 1))).add (k 2)
  have cert t :=
    let L := supB (l t)
    let M := L+L*L
    let C := flat.tbC*(M+1)^flat.tbD + (4*L+6)*(2*M+5)
    append_loop_clock cnt dst (.seq p (.seq q (.app dst tmp))) M L C (fun v => v (tR tmpl) ≤ L)
      (fun hv h => (hv _).trans h)
      (fun v fit h room => by
        let u := (compile (.seq p q)).lenBoundT v
        have hd : u (tR dst) = v (tR dst) := register_width (.seq p q) _ _ acc v
        have hx : u (tR tmp) ≤ L := (register_width (.seq p q) _ _ scratch v).le.trans h
        obtain ⟨time,space⟩ := nongrowing_clock (.seq p q) flat.tbD ng le_rfl v fit
        obtain ⟨append,out,width⟩ := append_register_clock dst tmp u space
          ((Nat.add_le_add hd.le hx).trans room)
        refine ⟨?_,out,
          (XProg.lenBoundT_of_preserves _ _ (preserves_compile _ _ keep) _).le.trans h,
          width.trans (Nat.add_le_add hd.le hx)⟩
        change _ + (_ + _) ≤ _
        rw [← Nat.add_assoc]
        exact Nat.add_le_add time (append.trans (by gcongr)))
      (l t) (fun i => (le_supB _ i).trans (Nat.le_add_right ..)) (le_supB ..)
      (Nat.add_le_add (le_supB ..) (Nat.mul_le_mul_right L (le_supB ..)))
  exact ⟨_,_,clock.mono fun t => (cert t).1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_supB ..)) _),
    cap.mono fun t => Finset.sup_le fun i _ => (cert t).2.1 i⟩

/-- Loading one simulated slab has polynomial clock and output widths,
including both counted stream reads into growing destinations. -/
theorem slabLoad_resources (l : ℕ → Fin 105 → ℕ) {a : ℕ}
    (input : PolyCost (fun t => supB (l t)) a) (unit : ∀ t, l t (tR rBit1) ≤ 1) :
    ∃ d b, PolyCost (fun t => (compile seLoadC).timeBoundT (l t)) d ∧
      PolyCost (fun t => supB ((compile seLoadC).lenBoundT (l t))) b := by
  have proof : Stage (fun _ => seLoadC) := by
    unfold seLoadC sePopsC sePopC
    repeat' first
      | apply Stage.seq _ _ (by intro; decide +kernel)
      | exact stableStage _ (by decide +kernel)
      | exact appStage _ _
      | exact chunkStage _ _ _ seTRec _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      | exact chunkStage _ _ _ rT2KNK _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact proof l input unit

theorem stageRows_resources (S : ℕ) (l : ℕ → Fin 105 → ℕ) {a : ℕ} (bound : PolyCost (fun t => supB (l t)) a)
    (unit : ∀ t, l t (tR rBit1) ≤ 1) :
    let p t := compile (stageRows (dimensions (address S) (t+1)) (address S))
    ∃ d b, PolyCost (fun t => (p t).timeBoundT (l t)) d ∧
      PolyCost (fun t => supB ((p t).lenBoundT (l t))) b := by
  let b := address S
  let D t := dimensions b (t+1)
  let k := PolyCost.const
  obtain ⟨_,K,M,_⟩ := dimBounds b
  have count : PolyCost (fun t => (seRestL (D t)).length) 4 := by
    simp only [length_seRestL]
    exact (M.add ((k b).mul ((k 2).mul ((k 2).mul K)))).succIndex
  have copies : Stage (fun t => queryCopies b (seRestL (D t)).length) := by
    apply Stage.seq (stableStage (.cp 0 rCs) (by decide +kernel)) _ (by intro; decide)
    apply Stage.seq (natStage 1 (by decide) _ (k (b*2^b-2^b))) _ (fun _ => natC_writes 1 rBit1 _ rBit1 (by decide))
    apply Stage.seq (appStage 0 1) _ (by intro; decide)
    apply Stage.seq (stableStage (.clr rCs) (by decide +kernel)) _ (by intro; decide)
    exact Stage.seq (natStage 1 (by decide) _ count) replicateStage (fun _ => natC_writes 1 rBit1 _ rBit1 (by decide))
  exact Stage.seq copies (stableStage (.cp rAinS 2) (by decide +kernel)) (fun t => by
    simp only [queryCopies,repAppC,Code.writes,natC_writes_eq]; decide) l bound unit

end AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup
