import VerifiedGate.Safety

/-! From the fourteen thread steps to the value of the global result after the launch. -/
namespace VerifiedGate
open Lachesis Lachesis.Front

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

variable {p : Packet} {a : Address} {rs : List (StepOut Loc)}

private theorem position {r : StepOut Loc} {fp : List Loc} {v : Nat}
    (hu : r.Plain) (hm : mark r = some (fp,v)) :
    r = ⟨[[.acc ⟨fp, .write .weak v⟩]], []⟩ := by
  rcases r with ⟨own,unit⟩
  obtain ⟨hu',_⟩ := hu
  change unit = [] at hu'
  subst unit
  unfold mark at hm
  change (match own with
    | [[.acc ⟨bytes,.write .weak n⟩]] => some (bytes,n)
    | _ => none) = _ at hm
  split at hm
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    rfl
  · contradiction

theorem stored (plain : ∀ r ∈ rs, r.Plain) (hm : rs.map mark = receipts p) :
    (12,0,0,.acc ⟨outputBytes,.write .weak p.answer⟩) ∈ positions rs := by
  have at12 : (rs.map mark)[12]? = some (some (outputBytes,p.answer)) := by
    rw [hm]; rfl
  rw [List.getElem?_map] at at12
  obtain ⟨r,hr,hv⟩ := Option.map_eq_some_iff.mp at12
  rw [position (plain r (List.mem_of_getElem? hr)) hv] at hr
  exact mem_positions hr

theorem unique (plain : ∀ r ∈ rs, r.Plain) (hm : rs.map mark = receipts p)
    (i : Nat) (fp : List Loc) (v : Nat)
    (hi : (i,0,0,.acc ⟨fp,.write .weak v⟩) ∈ positions rs) : i = 12 := by
  have hr := (pos_plain plain hi).2.2.2
  have he : (receipts p)[i]? = some (some (fp,v)) := by
    rw [← hm,List.getElem?_map,hr]
    rfl
  have hl := List.getElem?_eq_some_iff.mp he
  have hlt : i < 14 := hl.choose
  interval_cases i <;> first | rfl | (change some none = some (some (fp,v)) at he; cases he)

/-- The only noninitial write is also the last write in coherence order
of each byte in its footprint. -/
def Last {E : Type} (X : Executions a p E) (n : Nat) : Prop :=
  ∃ st, X.Writes st ∧ ¬X.IsInit st ∧ X.fp st = outputBytes ∧ X.wv st = .num n ∧
    (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧
    ∀ w, X.Writes w → ¬X.IsInit w → w = st

theorem Last.determined {E : Type} {X : Executions a p E} {m n : Nat}
    (hx : Last X m) (hy : Last X n) : m = n := by
  obtain ⟨x,_,_,_,he,_,all⟩ := hx
  obtain ⟨w,hw,hi,_,hv,_⟩ := hy
  rw [all w hw hi,he] at hv
  exact Val.num.inj hv

theorem readback {runs : Thread a p → List (StepOut Loc)} {E : Type}
    {X : Executions a p E} (hp : p.Valid)
    (hc : ((launch a p).prog kernel).Complete runs)
    (hx : ((launch a p).prog kernel).Executes runs X) (ha : X.Admitted) :
    Last X p.answer := by
  have h := completed hp hc hx ha
  have hs : Solo (ℓ := launch a p) runs (only a p) :=
    ⟨fun t => (h t).1,fun t ht => False.elim (ht (singleton t _))⟩
  obtain ⟨plain,hm⟩ := h (only a p)
  obtain ⟨w,_,rest⟩ := Solo.write_only hx hs ha (stored plain hm) (unique plain hm)
  exact ⟨w,rest⟩

#print axioms readback

end VerifiedGate
