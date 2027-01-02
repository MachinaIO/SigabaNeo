import SigabaNeoStd.GPU.PTX.Block.VectorRead

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 800000

variable {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop} {M N m m' : Mem}
  {s : Thread} {e : Env Reg Loc} {sp : Win} {w addr : ℕ}
  {xs : List (Src Reg)} {a : Src Reg} {ls : List (List Loc)} {vs : List UInt64}

inductive Writes (N : Mem) (w : ℕ) : List (List Loc) → List UInt64 → Prop
  | nil : Writes N w [] []
  | cons {l ls v vs} (width : List.length l = w) (nd : l.Nodup)
      (value : ∀ j p, l[j]? = some p → N p = .num (bits (UInt64.toNat v % 2^(8*w)) (8*j) 8))
      (tail : Writes N w ls vs) : Writes N w (l::ls) (v::vs)

def WriteVector (e : Env Reg Loc) (N : Mem) (sp : Win)
    (w addr : ℕ) (vs : List UInt64) (W : Loc → Prop) : Prop :=
  ∃ ls, e.elems sp w vs.length addr = some ls ∧ Writes N w ls vs ∧
    ∀ p, W p ↔ p ∈ ls.flatten

def puts (w : ℕ) (ls : List (List Loc)) (vs : List UInt64) : List (Ev Loc) :=
  (ls.zip (vs.map UInt64.toNat)).map fun (l,v) => .acc ⟨l,.write .weak (v % 2^(8*w))⟩

namespace Writes

theorem moves (h : Writes N w ls vs) (m : Mem) : ∃ b, Access m (puts w ls vs) b := by
  induction h generalizing m with
  | nil => exact ⟨_,.nil⟩
  | cons _ nd _ _ ih => exact ⟨_,.store nd (ih _).choose_spec⟩

theorem within_set (h : Writes N w ls vs) (ok : ∀ p ∈ ls.flatten, W p) :
    ∀ e ∈ puts w ls vs, within R W e := by
  induction h with
  | nil => simp [puts]
  | cons _ _ _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl|h
    · exact fun p hp => ok p (List.mem_append_left _ hp)
    · exact ih (fun p hp => ok p (List.mem_append_right _ hp)) _ h

theorem result (h : Writes N w ls vs) (wr : Access m (puts w ls vs) m') :
    (∀ p, p ∉ ls.flatten → m p = m' p) ∧ (∀ p ∈ ls.flatten, N p = m' p) := by
  induction h generalizing m with
  | nil =>
    cases wr
    exact ⟨fun _ _ => rfl, by simp⟩
  | @cons l ls v vs _ nd put tail ih =>
    cases wr with
    | store _ more =>
      obtain ⟨skip,write⟩ := ih more
      simp only [List.flatten_cons, List.mem_append]
      constructor
      · intro p hp
        rw [← skip p (fun h => hp (.inr h)),upd,ite_eq_right (fun h => hp (.inl h))]
      · intro p hp
        by_cases he : p ∈ ls.flatten
        · exact write p he
        have h := hp.resolve_right he
        rw [← skip p he, upd,ite_eq_left h]
        exact put _ _ (List.getElem?_idxOf h)

end Writes

theorem Lane.storeVector (hf : s.fault = false)
    (hc : (P.env t).code[s.pc]? = some (none, .st .weak sp w a xs))
    (ha : s.val (P.env t) a = some addr)
    (hs : xs.mapM (s.val (P.env t)) = some (vs.map UInt64.toNat))
    (hlen : xs.length = vs.length)
    (hw : WriteVector (P.env t) N sp w addr vs W) :
    Lane P t R M N s s.adv W := by
  obtain ⟨ls,he,wr,ok⟩ := hw
  have step' : step (P.env t) s none (.st .weak sp w a xs) () =
      some (⟨[puts w ls vs],[]⟩,s.adv) := by
    unfold step Instr.step
    simp [hf, Guard.eval, ha, hlen, he, hs, puts]
  have valid : Valid (P.env t) s ⟨[puts w ls vs],[]⟩ s.adv := by
    unfold Valid; rw [hc]; exact ⟨(),step'⟩
  refine Lane.single (fun sc => by cases sc <;> simp [reached,hc]) valid
    (by simpa [fits] using wr.within_set (R := R) (fun p => (ok p).mpr)) fun m _ => ?_
  obtain ⟨b,hb⟩ := wr.moves m
  refine ⟨⟨_,.memory hb⟩, ?_⟩
  intro r z v hz hv
  unfold Valid at hz
  rw [hc] at hz
  obtain ⟨⟨⟩,run⟩ := hz
  rw [step'] at run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj run)
  have hx := hv.list (by unfold puts; cases ls.zip (vs.map UInt64.toNat) <;> simp)
  obtain ⟨skip,write⟩ := wr.result hx
  exact ⟨rfl,rfl,fun l h => skip l (mt (ok l).mpr h),fun l h => write l ((ok l).mp h)⟩

end PtxSym.Block
