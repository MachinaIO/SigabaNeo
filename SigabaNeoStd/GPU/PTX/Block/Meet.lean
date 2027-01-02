import SigabaNeoStd.GPU.PTX.Block.Exchange

/-! # Simultaneous CTA barriers, warp barriers and lane exchanges

The roster enumerates one block, even in a large grid. The offers, including
the source lane of a shuffle, come from the state before the meeting. -/

namespace PtxSym.Block.Eval

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T : Type} {P : Machine T} {x y : State T} {t u : T} {w : Span}
  {e : Env Reg Loc} {s z : Thread} {sc : Block.Scope} {o : Offers}

def ready (e : Env Reg Loc) (s : Thread) : Block.Scope → Bool
  | .cta =>
    match e.code[s.pc]? with
    | some (none, .bar (.imm 0) (.imm 0) .sync) => true
    | _ => false
  | .warp =>
    match e.code[s.pc]? with
    | some (none, .barWarp (.imm 4294967295)) => true
    | _ => false
  | .exchange span =>
    match e.code[s.pc]? with
    | some (none, .shfl _ _ _ _ _ _ m) | some (none, .vote _ _ _ _ m) =>
      (s.val e m).map (· % 2^32) == some (span.mask e.lane)
    | _ => false

theorem ready_iff : ready e s sc = true ↔ reached e s sc := by
  cases sc <;> simp only [ready,reached] <;> split <;> simp_all

/-- The roster contains precisely the lanes sharing a CTA with `t`. -/
structure Roster (P : Machine T) where
  block : T → List T
  exact : ∀ t u, u ∈ block t ↔ P.cta u = P.cta t

def roster (ℓ : KLaunch) (d : KDecoded) : Roster (ℓ.prog d) where
  block t := (List.finRange ℓ.nthreads).map (t.1,·)
  exact := by
    rintro ⟨i,j⟩ ⟨k,l⟩
    change _ ↔ k.val = i.val
    simp [Fin.ext_iff,eq_comm]

instance partDecidable (P : Machine T) (sc : Block.Scope) (t u : T) :
    Decidable (part P sc t u) := by unfold part; infer_instance

instance includesDecidable (w : Span) (i k : Fin 32) : Decidable (w.includes i k) := by
  cases w <;> simp only [Span.includes] <;> infer_instance

namespace Roster
variable (r : Roster P)

def members (sc : Block.Scope) (t : T) := (r.block t).filter (fun u => decide (part P sc t u))

@[simp] theorem member : u ∈ r.members sc t ↔ part P sc t u := by
  rw [members,List.mem_filter,r.exact,decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨h.1,h⟩⟩

def sender (t : T) (w : Span) (k : Fin 32) :=
  (r.members (.exchange w) t).find? fun u => (P.env u).lane == k

theorem sender_ok {k : Fin 32} (h : r.sender t w k = some u) :
    part P (.exchange w) t u ∧ (P.env u).lane = k :=
  ⟨r.member.mp (List.mem_of_find?_eq_some h),beq_iff_eq.mp (List.find?_some (p := fun u => (P.env u).lane == k) h)⟩

theorem missing {k : Fin 32} (h : r.sender t w k = none) (hu : part P (.exchange w) t u) :
    (P.env u).lane ≠ k :=
  fun eq => List.find?_eq_none.mp h _ (r.member.mpr hu) (beq_iff_eq.mpr eq)

/-- Also check the offers of any repeated lanes. This makes the equivalence
valid without any geometry premise beyond the roster itself. -/
def offers (x : State T) (t : T) (w : Span) : Offers :=
  fun k => if w.includes (P.env t).lane k then
    (r.sender t w k).bind fun u => offered (P.env u) (x.thread u)
  else none

private theorem covers (h : collected P x t w o) (k : Fin 32)
    (hk : w.includes (P.env t).lane k) : ∃ u, r.sender t w k = some u := by
  obtain ⟨u,hu,eq⟩ := h.1 k hk
  cases hs : r.sender t w k with
  | some => exact ⟨_,rfl⟩
  | none => exact (r.missing hs hu eq).elim

theorem offers_eq (h : collected P x t w o) : r.offers x t w = o := by
  funext k
  unfold offers
  split
  · rename_i hk
    obtain ⟨u,hu⟩ := r.covers h _ hk
    obtain ⟨part,eq⟩ := r.sender_ok hu
    obtain ⟨a,ha,ho⟩ := h.2.2 _ part
    rw [hu,Option.bind_some,ha,← eq,ho]
  · exact (h.2.1 _ (by assumption)).symm

def check (x : State T) (t : T) (w : Span) (o : Offers) : Bool :=
  (List.finRange 32).all (fun k =>
    if w.includes (P.env t).lane k then (r.sender t w k).isSome else (o k).isNone) &&
  (r.members (.exchange w) t).all fun u =>
    match offered (P.env u) (x.thread u) with
    | none => false
    | some a => o (P.env u).lane == some a

theorem check_iff : r.check x t w o = true ↔ collected P x t w o := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,member,forall_const]
  constructor
  · rintro ⟨lanes,ok⟩
    refine ⟨?_,?_,?_⟩
    · intro k hk
      specialize lanes k
      rw [ite_eq_left hk,Option.isSome_iff_exists] at lanes
      obtain ⟨u,hu⟩ := lanes
      exact ⟨u,r.sender_ok hu⟩
    · intro k hk
      simpa [hk] using lanes k
    · intro u hu
      specialize ok u hu
      split at ok <;> first | contradiction | exact ⟨_,by assumption,beq_iff_eq.mp ok⟩
  · intro h
    constructor
    · intro k
      split
      · exact Option.isSome_iff_exists.mpr (r.covers h k (by assumption))
      · simp [h.2.1 k (by assumption)]
    · intro u hu
      obtain ⟨a,ha,ho⟩ := h.2.2 _ hu
      simp [ha,ho]

def resumeOne (x : State T) (u : T) : Block.Scope → Option Thread
  | .exchange w => do
    let o := r.offers x u w
    guard (r.check x u w o)
    exchangeStep w (P.env u) (x.thread u) o
  | _ => some (resume (x.thread u))

theorem resumeOne_iff : r.resumeOne x u sc = some z ↔ resumeAt P x u sc z := by
  cases sc with
  | warp | cta => exact Option.some.injEq _ _ |>.to_iff |>.trans eq_comm
  | exchange span =>
    simp only [resumeOne,resumeAt,Bind.bind,Option.bind_eq_some_iff,Option.guard_eq_some',check_iff]
    constructor
    · rintro ⟨_,h,hz⟩
      exact ⟨_,h,hz⟩
    · rintro ⟨o,h,hz⟩
      rw [r.offers_eq h]
      exact ⟨(),h,hz⟩

def meet (x : State T) (t : T) (sc : Block.Scope) : Option (State T) := do
  let next := fun u => r.resumeOne x u sc
  guard ((r.members sc t).all fun u =>
    !(x.thread u).fault && ready (P.env u) (x.thread u) sc && (next u).isSome)
  return ⟨fun u => if part P sc t u then (next u).getD (x.thread u) else x.thread u, x.mem⟩

theorem meet_iff : r.meet x t sc = some y ↔ Next P x (t,.meet sc) y := by
  simp only [meet,Bind.bind,Option.bind_eq_some_iff,Option.guard_eq_some',Option.pure_def,
    Option.some.injEq,List.all_eq_true,member,Bool.and_eq_true,Bool.not_eq_true',ready_iff,
    Option.isSome_iff_exists]
  constructor
  · rintro ⟨_,h,rfl⟩
    refine ⟨rfl,fun u hu => ?_,fun u hu => ite_eq_right hu⟩
    obtain ⟨⟨hf,hs⟩,z,hz⟩ := h u hu
    refine ⟨hf,hs,?_⟩
    simpa only [ite_eq_left hu,hz,Option.getD_some] using (r.resumeOne_iff.mp hz)
  · rintro ⟨mem,step,rest⟩
    refine ⟨(),fun u hu => ?_,?_⟩
    · obtain ⟨hf,hs,hz⟩ := step _ hu
      exact ⟨⟨hf,hs⟩,_,r.resumeOne_iff.mpr hz⟩
    · have ht : (fun u => if part P sc t u then
            (r.resumeOne x u sc).getD (x.thread u) else x.thread u) = y.thread := by
        funext u
        split
        · rename_i hu
          rw [r.resumeOne_iff.mpr (step _ hu).2.2]
          rfl
        · exact (rest _ (by assumption)).symm
      rw [ht,← mem]

end Roster

end PtxSym.Block.Eval
