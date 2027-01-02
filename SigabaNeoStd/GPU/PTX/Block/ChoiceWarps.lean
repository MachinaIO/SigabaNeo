import SigabaNeoStd.GPU.PTX.Block.ChoiceGroup
import SigabaNeoStd.GPU.PTX.Block.Warps

/-! # Schedule-dependent groups factored through physical warps

The `Choice.Run` counterparts of `warpLanes` and `blockWarps`. A lane may
take a number of steps that depends on the schedule and may end in any
local state of its postcondition. A member waiting at a larger rendezvous
cannot move below that level, so it still waits there in some result of
the group. Whole-group coverage is therefore needed only for local states
inside the postcondition. -/

namespace PtxSym.Block.Choice
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

section Lift

variable {T : Type} {P : Machine T} {g : T → Prop} {r : ℕ}
  {R W : Loc → Prop} {N : Mem} {x : State T} {H : T → Thread → Prop}

/-- A member waiting above the rank of a bounded run waits there, with the
same local state, in some result of the run. -/
private theorem waits {F : State T → Prop} {k : ℕ} {u : State T} {s : T} {sc : Scope}
    (h : (rule P g r R W).Bounded F k u) (hr : r < level (.meet sc))
    (at' : reached (P.env s) (u.thread s) sc) :
    ∃ v, F v ∧ v.thread s = u.thread s := by
  induction h with
  | @done _ u finish => exact ⟨u,finish u (Agreement.refl u),rfl⟩
  | @more _ u enabled _ _ ih =>
    obtain ⟨⟨t,a⟩,z,ha,hz⟩ := enabled u (Agreement.refl u)
    have same := Next.keeps (P := P) hz (Nat.lt_of_le_of_lt ha.2 hr) at'
    obtain ⟨v,fv,ev⟩ := ih u (Agreement.refl u) (t,a) z ha hz (same ▸ at')
    exact ⟨v,fv,ev.trans same⟩

/-- A larger rendezvous cannot pass a bounded run whose results cover the
whole group wherever a member waits there. -/
private theorem enlarge {F : State T → Prop} {k r' : ℕ} {u : State T}
    (h : (rule P g r R W).Bounded F k u) (le : r ≤ r')
    (whole : ∀ t sc, g t → r < level (.meet sc) → level (.meet sc) ≤ r' →
      ∀ v, F v → reached (P.env t) (v.thread t) sc → ∀ i, g i → part P sc t i) :
    (rule P g r' R W).Bounded F k u := by
  induction h with
  | done finish => exact .done finish
  | @more k u enabled safe go ih =>
    have busy : ∀ y, Agreement g (fun l => R l ∨ W l) u y → ∀ a z,
        (rule P g r' R W).permits a → Next P y a z → (rule P g r R W).permits a := by
      rintro y hy ⟨s,b⟩ z ⟨hs,hb⟩ hz
      refine ⟨hs,?_⟩
      change level b ≤ r
      by_contra! bad
      cases b with
      | single => exact Nat.not_lt_zero _ bad
      | meet sc =>
        have here := (hz.2.1 s (part_self _ _ _)).2.1
        have rest : (rule P g r R W).Bounded F (k+1) y :=
          (Rule.Bounded.more enabled safe go).stable hy fun _ _ _ => Agreement.trans
        obtain ⟨v,fv,ev⟩ := waits rest bad here
        have all := whole s sc hs bad hb v fv (ev ▸ here)
        obtain ⟨⟨t,a⟩,q,⟨ht,ha⟩,hn⟩ := enabled y hy
        have eq := Next.rank (t := t) (a := a) (x := y) (y := q) (P := P) hn
          (hz.2.1 t (all t ht)).2.1
        change level a ≤ r at ha
        rw [eq] at ha
        exact Nat.not_lt_of_le ha bad
    refine .more ?_ (fun y hy a z ha hz => safe y hy a z (busy y hy a z ha hz) hz)
      (fun y hy a z ha hz => ih y hy a z (busy y hy a z ha hz) hz)
    intro y hy
    obtain ⟨a,z,ha,hz⟩ := enabled y hy
    exact ⟨a,z,⟨ha.1,le_trans ha.2 le⟩,hz⟩

/-- `Run.lift` with whole-group coverage required only at local states of
the postcondition. The group may be any subset of a scope. -/
theorem Run.liftLast {r' : ℕ} (h : Run P g r R W x N H) (le : r ≤ r')
    (whole : ∀ t sc s, g t → r < level (.meet sc) → level (.meet sc) ≤ r' →
      H t s → reached (P.env t) s sc → ∀ u, g u → part P sc t u) :
    Run P g r' R W x N H := by
  obtain ⟨k,run⟩ := h
  exact ⟨k,fun u eq => enlarge (run u eq) le fun t sc ht lt hb v fv =>
    whole t sc _ ht lt hb (fv.1 t ht)⟩

/-- Lanes in a group run concurrently until each is waiting for a
collective or has halted. A lane can read back its own writes. -/
theorem Run.lanes [Fintype T] (rd wr : T → Loc → Prop)
    (inputs : ∀ t, g t → ∀ l, rd t l → R l)
    (outputs : ∀ l, W l ↔ ∃ t, g t ∧ wr t l)
    (free : ∀ t u, g t → g u → ∀ l, wr t l → rd u l ∨ wr u l → t = u)
    (go : ∀ t, g t → Run P (· = t) 0 (rd t) (wr t) x N H)
    (idle : ∀ t s, g t → H t s → Waiting P 0 t s) :
    Run P g 0 R W x N H := by
  classical
  let I := {t : T // g t}
  have parts : Partition g R W (fun (i : I) t => t = i.val)
      (fun i => rd i.val) (fun i => wr i.val) :=
    ⟨fun t => ⟨fun h => ⟨⟨t,h⟩,rfl⟩, by rintro ⟨i,rfl⟩;exact i.property⟩,
     fun _ _ _ a b => Subtype.ext (a.symm.trans b),
     fun i => inputs _ i.property,
     fun l => by rw [outputs];exact ⟨fun ⟨t,ht,h⟩ => ⟨⟨t,ht⟩,h⟩,
       fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩⟩,
     fun i j l a b => Subtype.ext (free _ _ i.property j.property l a b)⟩
  exact Run.parallel parts idle (fun i => go _ i.property)

end Lift

variable {n : ℕ} {P : Machine (Threads n)} {c : Fin n} {w : Fin 8}
  {R W : Loc → Prop} {x : State (Threads n)} {N : Mem} {H : Threads n → Thread → Prop}

/-- Lanes of one warp whose step counts depend on the schedule. Each lane
ends at a barrier or a full-warp exchange, in any local state of `H`. -/
theorem Run.warpLanes (d : Geometry P) (rd wr : Threads n → Loc → Prop)
    (inputs : ∀ t, warpOf c w t → ∀ l, rd t l → R l)
    (outputs : ∀ l, W l ↔ ∃ t, warpOf c w t ∧ wr t l)
    (free : ∀ t u, warpOf c w t → warpOf c w u →
      ∀ l, wr t l → rd u l ∨ wr u l → t = u)
    (go : ∀ t, warpOf c w t → Run P (· = t) 0 (rd t) (wr t) x N H)
    (idle : ∀ t s, warpOf c w t → H t s → WarpWaiting P t s) :
    Run P (warpOf c w) 1 R W x N H := by
  have wait : ∀ t s, warpOf c w t → H t s → Waiting P 0 t s := by
    intro t s ht hs
    rcases idle t s ht hs with h | ⟨a,_,r⟩
    · exact .inl h
    · exact .inr ⟨a,by cases a <;> simp [level],r⟩
  refine (Run.lanes rd wr inputs outputs free go wait).liftLast (Nat.zero_le 1) ?_
  intro t sc s ht _ le hs at' u hu
  cases sc with
  | cta => exact False.elim (by revert le;decide)
  | warp => exact (d.warpMember ht u).mpr hu
  | exchange span =>
    cases span with
    | warp => exact (d.exchangeMember ht u).mpr hu
    | octet =>
      rcases idle t s ht hs with halt | ⟨a,ha,r⟩
      · simp [reached,List.getElem?_eq_none halt.ge] at at'
      · exact (ha (r.unique at')).elim

/-- Warps of one block whose step counts depend on the schedule. -/
theorem Run.blockWarps (d : Geometry P) (rd wr : Fin 8 → Loc → Prop)
    (inputs : ∀ i l, rd i l → R l)
    (outputs : ∀ l, W l ↔ ∃ i, wr i l)
    (free : ∀ i j l, wr i l → rd j l ∨ wr j l → i = j)
    (go : ∀ i, Run P (warpOf c i) 1 (rd i) (wr i) x N H)
    (idle : ∀ t s, blockOf c t → H t s → Waiting P 1 t s) :
    Run P (blockOf c) 2 R W x N H := by
  have parts : Partition (blockOf c) R W (warpOf c) rd wr :=
    ⟨fun t => ⟨fun h => ⟨warpId t.2,h,rfl⟩, fun ⟨_,h⟩ => h.1⟩,
     fun _ _ _ a b => Fin.ext (a.2.symm.trans b.2), inputs,outputs,free⟩
  apply (Run.parallel parts idle go).lift (by decide)
  intro t sc ht le _ _ _ u hu
  cases sc with
  | cta => exact (d.blockMember ht u).mpr hu
  | warp | exchange _ => simp [level] at le

end PtxSym.Block.Choice
