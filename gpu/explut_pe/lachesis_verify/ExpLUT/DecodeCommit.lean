import ExpLUT.DecodeEffect
import ExpLUT.DecodeRank

/-! Decode the parameter bytes and replay the decoder's ordered accesses
on the same allocation list and sparse overlay as its producers. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

namespace Checked

def decoding (p : PhaseInput) (L : Nat) (code : Code) (fuel : Nat) : Batch :=
  ⟨decodeKernel L code,[p.packed,1],1,32,List.range 32,fuel⟩

def allowDecoder (h : Heap) (i : Nat) :=
  Dense.checkEvent h 32 i (fun _ _ => i == 0) (fun _ _ => i == 0)

def Args (p : PhaseInput) (b : Batch) (h : Heap) :=
  ∀ (i : Nat) (m : Bytes), Fresh m → ∀ x ∈ p.args,
    x.backed (b.env h i) ∧ commit (allowDecoder h i) (b.env h i) (b.init h) m x = some m

variable {p : PhaseInput} {r : Arena} {m : Bytes} {h : Heap} {code : Code}
  {fuel L : Nat} {b : Batch} {tr : List Access}

private theorem read_commit {sp k a v ls i}
    (located : (b.env h i).elems sp k 1 a = some [ls])
    (allowed : ls.all (Dense.checkLoad h 32 i (fun _ _ => i == 0)) = true)
    (input : readLE (b.init h) m ls = some v) :
    commit (allowDecoder h i) (b.env h i) (b.init h) m (.read sp k a v) = some m := by
  simp [commit,Access.record,locations,located,allowDecoder,Dense.checkEvent,allowed,
    publish,event,input]

private theorem arg {k a v} {u w : ByteMemory} (i : Nat) (fresh : Fresh m)
    (resolved : DecodeResolved r u p (decodeKernel L code) 1 w (.read (.sp .param) k a v)) :
    let d := decoding p L code fuel
    (Access.read (.sp .param) k a v).backed (d.env h i) ∧
    commit (allowDecoder h i) (d.env h i) (d.init h) m (.read (.sp .param) k a v) = some m := by
  let d := decoding p L code fuel
  obtain ⟨bound,ls,loc,bytes,params⟩ := resolved
  have loc' : (d.env h i).elems (.sp .param) k 1 a = some [ls] := by
    unfold Env.elems at loc ⊢
    exact loc
  refine ⟨⟨bound,ls,loc'⟩,read_commit loc' ?_ (replay_read_bytes bound ?_)⟩
  · apply List.all_eq_true.mpr
    intro z hz
    obtain ⟨s,j,rfl⟩ := params rfl z hz
    rfl
  · let fromVal : Val → Option Nat := fun val => match val with
      | .num n => if n < 256 then some n else none
      | _ => none
    have mapped := congrArg (List.map fromVal) bytes
    rw [List.map_map,List.map_map] at mapped
    refine Eq.trans (List.map_congr_left ?_) (mapped.trans ?_)
    · intro z hz
      obtain ⟨s,j,rfl⟩ := params rfl z hz
      rw [getByte,fresh]
      rfl
    · apply List.map_congr_left
      intro j _
      exact ite_eq_left (byteOf v j).isLt

private theorem fromBlock {u addr bit}
    (block : DecodeBlock r u p (decodeKernel L code) tr addr bit) :
    Args p (decoding p L code fuel) h := by
  intro i m fresh x hx
  obtain ⟨pre,post,eq⟩ := List.append_of_mem hx
  have res := block.2.2.1 1 (by decide) pre x post eq
  simp only [PhaseInput.args,decodeArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> exact arg i fresh res

private theorem globalMap (al n : Nat) :
    ((decoding p L code fuel).env h 0).locate (.sp .global) al n =
      if n % al = 0 then location h n else none := by
  change ((decoding p L code fuel).launch h).allocLoc al n = _
  simp [KLaunch.allocLoc,location,Batch.launch,Nat.mod_one]

private theorem allBytes {a k} (ok : CoveredBytes h a k) :
    (span h a k).all (Dense.checkByte h 32 0 (fun _ _ => (0 : Nat) == 0)) = true :=
  replay_span_check ok (fun _ _ _ _ => rfl)

private theorem byteStore (u : ByteMemory) (a v : Nat) :
    storeAt u a 1 v = decodeStore u (.write8 a v) := by
  funext x
  simp only [storeAt,decodeStore]
  by_cases eq : x = a
  · subst x; simp
  · rw [ite_eq_right eq,ite_eq_right (by omega)]

private theorem atStep {x : Access} (fresh : Fresh m)
    (args : Args p (decoding p L code fuel) h)
    (res : DecodeAt r p (snapshot h m) x) (back : writable h x) :
    let b := decoding p L code fuel
    x.backed (b.env h 0) ∧ ∃ n,
      commit (allowDecoder h 0) (b.env h 0) (b.init h) m x = some n ∧
      Fresh n ∧ stored h n = decodeStore (stored h m) x ∧
      snapshot h n = decodeStore (snapshot h m) x := by
  let b := decoding p L code fuel
  have mapping := @globalMap p h code fuel L
  unfold DecodeAt at res
  split at res
  · rename_i a v
    obtain ⟨room,bound,bytes⟩ := res
    obtain ⟨cover,load⟩ := replay_read_span (a := a) (k := 8) b bound bytes
    have loc := replay_span mapping cover (by decide) room.1
    refine ⟨⟨bound,_,loc⟩,m,read_commit loc ?_ load,fresh,rfl,rfl⟩
    apply List.all_eq_true.mpr
    intro z hz
    simp only [Dense.checkLoad,Bool.or_eq_true]
    exact .inr (List.all_eq_true.mp (allBytes cover) z hz)
  · obtain ⟨backed,read⟩ := args 0 m fresh _ res
    exact ⟨backed,m,read,fresh,rfl,rfl⟩
  · rename_i a v
    have loc := replay_span mapping (show CoveredBytes h a 8 from back) (by decide) res.1
    obtain ⟨fr,st,sn⟩ := replay_write_span (k := 8) (a := a) back fresh v
    refine ⟨⟨_,loc⟩,_,?_,fr,st,sn⟩
    have ok := allBytes (a := a) (k := 8) back
    simp [commit,Access.record,locations,loc,allowDecoder,Dense.checkEvent,publish,event]
    exact List.all_eq_true.mp ok
  · rename_i a v
    have loc := replay_span mapping (show CoveredBytes h a 1 from back) (by decide) (Nat.mod_one _)
    obtain ⟨fr,st,sn⟩ := replay_write_span (k := 1) (a := a) back fresh v
    refine ⟨⟨_,loc⟩,_,?_,fr,st.trans (byteStore _ _ _),sn.trans (byteStore _ _ _)⟩
    have ok := allBytes (a := a) (k := 1) back
    simp [commit,Access.record,locations,loc,allowDecoder,Dense.checkEvent,publish,event]
    exact List.all_eq_true.mp ok
  · contradiction

private theorem traceSteps (fresh : Fresh m) (args : Args p (decoding p L code fuel) h)
    (res : DecodeResident r p (snapshot h m) tr) (room : ∀ x ∈ tr, writable h x) :
    let b := decoding p L code fuel
    (∀ x ∈ tr, Access.backed (b.env h 0) x) ∧ ∃ n,
      tr.foldlM (commit (allowDecoder h 0) (b.env h 0) (b.init h)) m = some n ∧
      Fresh n ∧ stored h n = tr.foldl decodeStore (stored h m) ∧
      snapshot h n = tr.foldl decodeStore (snapshot h m) := by
  induction tr generalizing m with
  | nil => exact ⟨by simp,m,rfl,fresh,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨ok,k,step,fr,st,sn⟩ :=
      atStep fresh args (res [] x xs rfl) (room x List.mem_cons_self)
    have rest : DecodeResident r p (snapshot h k) xs := by
      intro pre y post eq
      rw [sn]
      exact res (x::pre) y post (by rw [eq]; rfl)
    obtain ⟨oks,n,ran,fin,stored',snap'⟩ :=
      ih fr rest (fun z hz => room z (List.mem_cons_of_mem _ hz))
    refine ⟨?_,n,?_,fin,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ok
      · exact oks y hy
    · rw [List.foldlM_cons,step]
      exact ran
    · rw [stored',st,List.foldl_cons]
    · rw [snap',sn,List.foldl_cons]

end Checked
open Checked

theorem decoder_commits {p : PhaseInput} {r : Arena} {h : Heap} {m : Bytes}
    {code : Code} {L fuel addr bit : Nat} {tr : List Access}
    (block : DecodeBlock r (snapshot h m) p (decodeKernel L code) tr addr bit)
    (fresh : Fresh m) (res : DecodeResident r p (snapshot h m) tr)
    (room : ∀ x ∈ tr, writable h x) :
    let b := decoding p L code fuel
    Args p b h ∧ (∀ x ∈ tr, Access.backed (b.env h 0) x) ∧ ∃ n,
      tr.foldlM (commit (allowDecoder h 0) (b.env h 0) (b.init h)) m = some n ∧
      Fresh n ∧ stored h n = tr.foldl decodeStore (stored h m) ∧
      snapshot h n = tr.foldl decodeStore (snapshot h m) :=
  ⟨fromBlock block,traceSteps fresh (fromBlock block) res room⟩

#print axioms decoder_commits
end ExpLUT
