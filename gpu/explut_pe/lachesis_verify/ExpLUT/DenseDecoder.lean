import ExpLUT.DecoderSuccess

/-! Composition at the real prefix wait. Neither the decoder's execution,
its admission, nor an independent oracle for the four input rows is a
hypothesis of the two end-to-end implications. -/

namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace Checked

private theorem serialFresh {b : Batch} {h accept is m n}
    (ran : serial b h accept is m = some n) : Fresh n := by
  induction is generalizing m with
  | nil =>
    cases ran
    exact (replay_wait h m).1
  | cons i is ih =>
    rw [serial] at ran
    split at ran
    · dsimp only at ran
      split at ran
      · contradiction
      · exact ih ran
    · contradiction

private theorem lastWait {p : Dense.Plan} {s : Shape} {m : Bytes}
    (pass : executePrefix p s = some m) : heapOK p.heap ∧ Fresh m := by
  simp only [executePrefix,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at pass
  obtain ⟨_,_,_,_,u,fold,_,_,rfl⟩ := pass
  rw [Dense.beforeDecode,List.map_append,← List.append_assoc,List.foldlM_append] at fold
  simp only [List.map_cons,List.map_nil,List.foldlM_cons,List.foldlM_nil,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at fold
  obtain ⟨v,_,_,step,rfl⟩ := fold
  simp only [job,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
  obtain ⟨⟨k,ws⟩,_,_,ok,gridRun⟩ := step
  unfold guard at ok
  split at ok
  next good =>
    simp only [Bool.and_eq_true,Batch.accepted] at good
    exact ⟨good.1.2.1.1.1.2,serialFresh gridRun⟩
  · contradiction

def CompleteDecoder (p : Dense.Plan) (s : Shape) (m : Bytes)
    (d : KDecoded) (bit : Nat) :=
  ∃ n, run p s d = some (m,n) ∧
    Decoded (decoderBatch p s m d) p.heap m n (Dense.phase p.toLayout s m) (16*s.limbs) bit ∧
    ∀ (orders : Dense.Orders) (last : List Nat), (List.range 32).Perm last →
      ∃ x y, Dense.Permuted p s orders (Dense.beforeDecode s) {} x ∧
        Dense.phase p.toLayout s x = Dense.phase p.toLayout s m ∧
        Replay.Published (decoderBatch p s x d) p.heap last x y ∧
        stored p.heap y = stored p.heap n ∧ snapshot p.heap y = snapshot p.heap n ∧
        (stored p.heap y (p.result+80*(16*s.limbs))).map Fin.val = some bit

private theorem compose {p : Dense.Plan} {s : Shape} {m n : Bytes} {d bit}
    (profile : s.dense) (pass : executePrefix p s = some m)
    (dec : Decoded (decoderBatch p s m d) p.heap m n (Dense.phase p.toLayout s m)
      (16*s.limbs) bit) : CompleteDecoder p s m d bit := by
  have ok : run p s d = some (m,n) := by simp [run,pass,dec.1,dec.2.1,guard]
  refine ⟨n,ok,dec,?_⟩
  intro orders last perm
  obtain ⟨_,_,_,_,_,all⟩ := checked_full profile ok
  obtain ⟨x,y,seq,phase,pub,_,_,st,sn⟩ := all orders last perm
  refine ⟨x,y,seq,phase,pub,st,sn,?_⟩
  rw [st]
  exact dec.2.2.2.2.1.2.1

end Checked

variable {p : Dense.Plan} {r : Arena} {m : Bytes} {code : Code} {steps : Nat}
  {table : Int → Nat} {inv : Nat → Nat → Nat} {v : Nat → Nat}

theorem dense_small_decoder
    (bp : steps = 1 ∨ steps = 2)
    (pass : Checked.executePrefix p ⟨4,24,steps⟩ = some m)
    (t : DecodeTail) (data : DecodeData (Dense.phase p.toLayout ⟨4,24,steps⟩ m) 4 table inv v)
    (nz : ∀ k, table k % B ≠ 0)
    (body : code = phaseHead 4 1289 36864 74752 ++ t.body 793 795 5120)
    (size : code.length = 1291) (exit : code[1289]? = some (none,.exit))
    (ok : t.checked 793 795 (tailMarks 4)) (math : Formula.matchesDecision 4 t)
    (fit : (Dense.phase p.toLayout ⟨4,24,steps⟩ m).fits) (fuel : 12000000 ≤ p.fuel)
    (room : CoveredBytes p.heap (p.result+4096) 1025)
    (ready : Dense.ready r (Dense.phase p.toLayout ⟨4,24,steps⟩ m)
      64 36864 74752 (snapshot p.heap m) t table) :
    Checked.CompleteDecoder p ⟨4,24,steps⟩ m (decodeKernel 4 code) (crtByte data) := by
  have profile : Shape.dense ⟨4,24,steps⟩ := ⟨.inl ⟨rfl,rfl⟩,bp⟩
  obtain ⟨heaps,fresh⟩ := Checked.lastWait pass
  have rows := (dense_prefix (checked_prefix profile pass).1).2
  obtain ⟨n,h⟩ := decoder_small_success t data nz body size exit ok math fit fuel heaps fresh rows room ready
  exact Checked.compose (n := n) profile pass h

#print axioms dense_small_decoder

theorem dense_noisy_decoder
    (bp : steps = 1 ∨ steps = 2)
    (pass : Checked.executePrefix p ⟨7,126,steps⟩ = some m)
    (t : DecodeTail) (data : DecodeData (Dense.phase p.toLayout ⟨7,126,steps⟩ m) 7 table inv v)
    (nz : ∀ k, table k % B ≠ 0)
    (body : code = phaseHead 7 2652 263424 528640 ++ t.body 1373 8 8960)
    (size : code.length = 2654) (exit : code[2652]? = some (none,.exit))
    (ok : t.checked 1373 8 (tailMarks 7)) (math : Formula.matchesDecision 7 t)
    (fit : (Dense.phase p.toLayout ⟨7,126,steps⟩ m).fits) (fuel : 12000000 ≤ p.fuel)
    (room : CoveredBytes p.heap (p.result+7168) 1793)
    (ready : Dense.ready r (Dense.phase p.toLayout ⟨7,126,steps⟩ m)
      112 263424 528640 (snapshot p.heap m) t table) :
    Checked.CompleteDecoder p ⟨7,126,steps⟩ m (decodeKernel 7 code) (crtByte data) := by
  have profile : Shape.dense ⟨7,126,steps⟩ := ⟨.inr ⟨rfl,rfl⟩,bp⟩
  obtain ⟨heaps,fresh⟩ := Checked.lastWait pass
  have rows := (dense_prefix (checked_prefix profile pass).1).2
  obtain ⟨n,h⟩ := decoder_noisy_success t data nz body size exit ok math fit fuel heaps fresh rows room ready
  exact Checked.compose (n := n) profile pass h

#print axioms dense_noisy_decoder
end ExpLUT
