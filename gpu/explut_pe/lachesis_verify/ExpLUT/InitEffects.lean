import ExpLUT.InitRegions

/-! From the exact write trace to a pointwise result on both byte
views. All event addresses are owned by this lane, all planned stores
occur, and words read by another lane are unchanged. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify


theorem render_skip {p : Args} {u : ByteMemory} {log : List (Bank × Nat × Nat)} {x : Nat}
    (outside : ∀ b j v, (b,j,v) ∈ log → ¬(b.base p+j ≤ x ∧ x < b.base p+j+8)) :
    render p u log x = u x := by
  induction log with
  | nil => rfl
  | cons t log ih =>
    obtain ⟨b,j,v⟩ := t
    rw [render,storeAt,ite_eq_right (outside b j v List.mem_cons_self)]
    exact ih fun _ _ _ h => outside _ _ _ (List.mem_cons_of_mem _ h)

theorem render_in {p : Args} {u : ByteMemory} {log : List (Bank × Nat × Nat)}
    {b : Bank} {j k : Nat} (mem : (b,j) ∈ unvalue log) (hk : k < 8) :
    ∃ v, render p u log (b.base p+j+k) = some v := by
  induction log with
  | nil => simp [unvalue] at mem
  | cons t log ih =>
    obtain ⟨d,h,w⟩ := t
    rw [render,storeAt]
    split
    · exact ⟨_,rfl⟩
    next ne =>
      apply ih
      change (b,j) ∈ (d,h)::unvalue log at mem
      rcases List.mem_cons.mp mem with h|h
      · cases h;omega
      exact h

variable {l : Lane} {m u : Bytes} {c : Context} {y : Data} {x : Nat}

theorem Effect.outside (h : Effect l c m u y) (r : Region l c)
    (no : ¬ Dense.ownsByte l.out l.a.n l.i x) :
    stored l.h u x = stored l.h m x ∧ snapshot l.h u x = snapshot l.h m x := by
  have miss : ∀ b j v, (b,j,v) ∈ y.log → ¬(b.base l.p+j ≤ x ∧ x < b.base l.p+j+8) := by
    intro b j v hv hx
    obtain ⟨valid,own,_⟩ := h.writes _ _ _ hv
    exact no ((r.write _ _ valid own).1 x hx.1 hx.2)
  rw [h.stored_eq,h.snapshot_eq,render_skip miss,render_skip miss]
  exact ⟨rfl,rfl⟩

theorem Effect.written (h : Effect l c m u y)
    {b : Bank} {j k : Nat} (mem : (b,j) ∈ unvalue y.log) (hk : k < 8) :
    stored l.h u (b.base l.p+j+k) = some (byteOf (y.words b j) k) ∧
    snapshot l.h u (b.base l.p+j+k) = some (byteOf (y.words b j) k) := by
  obtain ⟨v,hv⟩ := render_in (p := l.p) (u := stored l.h m) mem hk
  rw [← h.stored_eq] at hv
  have hmem := mem
  unfold unvalue at hmem
  obtain ⟨⟨d,t,w⟩,hw,eq⟩ := List.mem_map.mp hmem
  change (d,t) = (b,j) at eq
  cases eq
  obtain ⟨valid,own,_⟩ := h.writes _ _ _ hw
  have read : c.readable b j := by simp [Context.readable,own]
  have val := (h.resident _ _ valid read k hk).resolve_right (by
    rintro ⟨_,none⟩
    rw [snapshot,hv] at none
    contradiction)
  refine ⟨?_,val⟩
  rw [snapshot,hv] at val
  rw [hv];exact val

theorem outside_conflict {d : PEArray} {i : Nat} (width : d.width ≤ d.stride)
    (out : Dense.outside d x) (own : d.owns i x) : False := by
  obtain ⟨count,lo,hi⟩ := own
  have le := Nat.mul_le_mul_right d.stride count
  rw [Nat.succ_mul] at le
  have mod : (x-d.base)%d.stride = x-d.base-i*d.stride := by
    have eq : x-d.base = (x-d.base-i*d.stride)+i*d.stride := by omega
    calc
      _ = ((x-d.base-i*d.stride)+i*d.stride)%d.stride := congrArg (· % d.stride) eq
      _ = _ := by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  have test := of_decide_eq_true out
  unfold PEArray.limit at test
  omega

theorem readable_sound {out : List PEArray} {n i : Nat} (alloc : PEAllocation Dense.world out)
    (ok : Dense.readsByte out n i x) : peRead out n i x := by
  simp only [Dense.readsByte,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,List.all_eq_true] at ok
  refine ⟨ok.1,?_⟩
  rcases ok.2 with own|ext
  · left;simpa [peOwn,Dense.ownsByte,PEArray.owns,List.any_eq_true] using own
  · right
    rintro j ⟨_,d,hd,slot⟩
    exact outside_conflict (alloc.room d hd).2.2 (ext d hd) slot

variable {a : Mode} {p : Dense.Layout} {steps : Nat} {st : Stage} {body : Code}
  {i j : Nat} {w : Words}

theorem disjoint_read (hs : steps = 1 ∨ steps = 2)
    (space : Spaces (context a (a.task.args p) steps 0) (a.task.args p) p.heap)
    (ne : i ≠ j) (read : Dense.readsByte (a.out p steps st) a.n j x) :
    ¬Dense.ownsByte (a.out p steps st) a.n i x := by
  intro own
  have hr : Dense.Room p (a.shape steps) st a.task.op a.n := room rfl space
  exact (different hs hr ne own).2.2 (readable_sound (a.disjoint hs hr) read)

theorem preserve_input (hs : steps = 1 ∨ steps = 2)
    (space : Spaces (context a (a.task.args p) steps 0) (a.task.args p) p.heap)
    (hi : i < a.n) (hj : j < a.n) (ne : i ≠ j)
    (eff : Effect (a.lane p steps st body i) (context a (a.task.args p) steps i) m u y)
    (before : Resident (a.lane p steps st body j) (context a (a.task.args p) steps j) m w) :
    Resident (a.lane p steps st body j) (context a (a.task.args p) steps j) u w := by
  intro b v valid read k hk
  have access := (region (st := st) (body := body) hs hj space).read b v valid read
  have permission := access _ (Nat.le_add_right _ k) (Nat.add_lt_add_left hk _)
  have same := (eff.outside (region hs hi space) (disjoint_read hs space ne permission)).2
  dsimp only [Mode.lane] at same ⊢
  rw [same]
  exact before b v valid read k hk

end Verify
end ExpLUT.InitPTX
