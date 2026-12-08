import PE.RingBTVW.LayerRowBlockCost
import PE.RingBTVW.Prog.Pub3

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Five

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Lattices
open RingBTVW.Prog Fresh Family Matrix Cslib Cslib.Probability
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable {N K k : ℕ} (d : ℕ)
private abbrev publicPart := pubEnc (N := N) (K := K) (k := k) d
private abbrev rows := inst5Enc (N := N) (K := K) (k := k) d
local notation "row" => (matEnc (N := N) (K := K) (Fin 1) (Fin d))
local notation "part" => (publicPart (N := N) (K := K) (k := k) d)
local notation "both" => (rows (N := N) (K := K) (k := k) d)
local notation "instT" => (Pub (Fin d) (Rg N K) k × Pub (Fin d) (Rg N K) k)

variable (N K k) in
/-- Read B₀, its second-row value, and the sampled scalar from the sampler's
tagged buffer. Form the first ciphertext row on tape three. -/
def baseRow : XProg 82 :=
  (frame ⟨vGet 2 0,by decide⟩ (getB 1 (fD N K d))).seq <|
  (frame ⟨vGet 7 0,by decide⟩ (getB (fixLen both+1) (N*K))).seq <|
  (frame ⟨vGet 14 0,by decide⟩ (getB (fixLen part+1) (fD N K d))).seq <|
  (frame ⟨vMm 15 7 2,by decide⟩ (mmB 1 1 d N K)).seq
  (frame ⟨vAdd 3 15 14,by decide⟩ (addB (1*d) N K))

theorem baseRow_resources (S : ℕ) :
    RowBlock 20 (fun t => let m := parameterIndex S (t+1)
      baseRow (degree m) (modulusBits m) (digits m) (columns m)) := by
  have hn := (ring_upper S).succIndex
  have hk := (width_upper S).succIndex
  have hd := (digits_upper S).succIndex
  have hc := (columns_upper S).succIndex
  let k := PolyCost.const
  let word := hn.mul hk
  let D := (k 1).mul (hc.mul word)
  let C := (k 1).mul (((k 2).mul hd).mul word)
  let P := D.add (C.add (C.add word))
  simp only [baseRow,fixLen,fD,fencLen,Algo.len_fin,Algo.len_col]
  apply RowBlock.seq (RowBlock.embed _ (by decide) (RowBlock.get (k 1) D))
  apply RowBlock.seq (RowBlock.embed _ (by decide) (RowBlock.get ((P.add P).add (k 1)) word))
  apply RowBlock.seq (RowBlock.embed _ (by decide) (RowBlock.get (P.add (k 1)) D))
  exact (RowBlock.embed _ (by decide) (RowBlock.matMul (k 1) (k 1) hc hn hk)).seq
    (RowBlock.embed _ (by decide) (RowBlock.addRows ((k 1).mul hc) hn hk))

theorem baseRow_wf : (baseRow N K k d).WF :=
  ⟨wf_getB ..,wf_getB ..,wf_getB ..,wf_mmB ..,wf_addB ..⟩

private theorem field_reads (inst : instT) (u : Rg N K) (rest : List Bool) :
    let w := true :: ((both).enc inst ++ ((ringEnc N K).enc u ++ rest))
    takeD (fD N K d) (w.drop 1) = (row).enc inst.1.1 ∧
    takeD (N*K) (w.drop (fixLen both+1)) = (ringEnc N K).enc u ∧
    takeD (fD N K d) (w.drop (fixLen part+1)) = (row).enc inst.2.1 := by
  intro w
  let tail := (ringEnc N K).enc u ++ rest
  have front (p : Pub (Fin d) (Rg N K) k) (q : List Bool) :
      takeD (fD N K d) ((part).enc p ++ q) = (row).enc p.1 := by
    change takeD _ (((row).enc p.1 ++ _) ++ _) = _
    rw [List.append_assoc]
    exact takeD_enc_app _ _ _
  refine ⟨?_,?_,?_⟩
  · change takeD _ (((part).enc inst.1 ++ (part).enc inst.2) ++ tail) = _
    rw [List.append_assoc]; exact front ..
  · change takeD _ (((both).enc inst ++ tail).drop (fixLen both)) = _
    rw [List.drop_left' (show ((both).enc inst).length = fixLen both from (both).length inst)]
    exact takeD_enc_app _ _ _
  · change takeD _ ((((part).enc inst.1 ++ (part).enc inst.2) ++ tail).drop (fixLen part)) = _
    rw [List.append_assoc,List.drop_left' (show ((part).enc inst.1).length = fixLen part from (part).length inst.1)]
    exact front ..

/-- All unread input and output fields are preserved for the remaining ciphertext
and witness computations. Tape 15 also retains the intermediate product. -/
theorem baseRow_law (inst : instT) (u : Rg N K) (rest attr : List Bool) :
    let w := true :: ((both).enc inst ++ ((ringEnc N K).enc u ++ rest))
    let s := ioS (R := 80) w attr []
    (baseRow N K k d).law s = PMF.pure
      (Function.update (Function.update (Function.update (Function.update (Function.update s
        2 ((row).enc inst.1.1)) 7 ((ringEnc N K).enc u)) 14 ((row).enc inst.2.1))
        15 ((row).enc (scalar u * inst.1.1))) 3 ((row).enc (scalar u * inst.1.1 + inst.2.1))) := by
  intro w s
  obtain ⟨b,coin,value⟩ := field_reads d inst u rest
  have blank : Blank20 s := blank20_ioS _ _
  have raw : s 0 = w := rfl
  unfold baseRow
  rw [law_seq,plc_getB' _ _ _ _ _ _ blank raw b,PMF.pure_bind]
  rw [law_seq,plc_getB' _ _ _ _ _ _ (by bl20) (by simpa using raw) coin,PMF.pure_bind]
  rw [law_seq,plc_getB' _ _ _ _ _ _ (by bl20) (by simpa using raw) value,PMF.pure_bind]
  rw [law_seq,plc_mmB' _ _ _ _ _ _ _ _ (by bl20) (by simp) (by simp)
    (len_ring u) (by rw [len_row]; ring) (mm_scalar d u inst.1.1),PMF.pure_bind]
  exact plc_addB' _ _ _ _ _ _ (by bl20) (by simp) (by simp) (len_row ..) (len_row ..)
    (matAddW_matEnc' (Algo.len_fin 1) (Algo.len_fin d) (scalar u * inst.1.1) inst.2.1)

variable (hk : 2^K < 2^k) (c : Conf N K k) (n : ℕ)

noncomputable def drawBaseRow := (liftP (by decide : 5 ≤ 632) (sample c n)).seq
  (liftP (by decide : 80 ≤ 632) (baseRow N K k c.d))

/-- Tape three of the composed machine has exactly the first ciphertext row's law,
with the same sampled scalar that is retained on tape seven. -/
theorem drawBaseRow_law [NeZero c.d] (hN : 0 < N) (hK : 0 < K)
    (inst : Pub (Fin c.d) (Rg N K) k × Pub (Fin c.d) (Rg N K) k) (attr : List Bool) :
    let raw := true :: (inst5Enc (N := N) (K := K) (k := k) c.d).enc inst
    ((drawBaseRow c n).law (io2 (R := 632) raw attr [])).map (fun s => (s 7,s 3)) =
      (coins hk c n).map fun (r : CoinFields c n) => ((ringEnc N K).enc r.1,
        (matEnc (N := N) (K := K) (Fin 1) (Fin c.d)).enc (Fresh.scalar r.1 * inst.1.1 + inst.2.1)) := by
  intro raw
  rw [drawBaseRow,law_seq,draw_law hk c n hN hK,PMF.bind_map,PMF.map_bind,← PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext r
  let word := raw ++ (coinsCodec hk c n).enc r
  let tail := (tailCodec hk c n).enc r.2
  have run := baseRow_law c.d inst r.1 tail attr
  change ((liftP _ _).law (ioS (R := 632) word attr [])).map _ = _
  rw [law_liftP]
  change (((baseRow N K k c.d).law (ioS (R := 80) word attr [])).map _).map _ = _
  rw [show word = true :: ((inst5Enc (N := N) (K := K) (k := k) c.d).enc inst ++
      ((ringEnc N K).enc r.1 ++ tail)) from by simp only [word,raw,List.cons_append]; rfl,run,PMF.pure_map,PMF.pure_map]
  congr 1

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Five
