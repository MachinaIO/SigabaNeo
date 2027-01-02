import SigabaNeoStd.GPU.PTX.Block.Atomic

/-! # Returning a complete resident memory after concurrent maxima -/

namespace PtxSym.Block

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T : Type} {P : Machine T} {x : State T} {n k : ℕ}
  {R W : Loc → Prop} {M N : Mem}

theorem Rule.Bounded.total {post : State T → Prop}
    (run : (rule P (fun _ => True) 2 (fun _ => True) W).Bounded post k x)
    (writes : ∀ l, W l → writable P n l) : Total P n post x := by
  have all (a : Event T) : level a.2 ≤ 2 := by
    rcases a with ⟨_,_ | (_|_|_)⟩ <;> simp [level]
  induction run with
  | done finish => exact .done (finish _ (.refl _))
  | more enabled safe go ih =>
    obtain ⟨a,y,_,edge⟩ := enabled _ (.refl _)
    refine .more ⟨a,y,edge⟩ ?_ (fun b z hb => ih _ (.refl _) b z ⟨trivial,all b⟩ hb)
    exact fun b z hb => (safe _ (.refl _) b z ⟨trivial,all b⟩ hb).mono
      (fun _ => id) (fun _ => id) writes

namespace Maximum

variable {w : Word} {seed cap : ℕ} {result : T → ℕ}

theorem Run.terminal {α : Type} [SemilatticeSup α] {w : Target α} {seed cap : α}
    {result : T → α} (run : Run P (fun _ => True) 2 w cap result R W (initial P) N)
    (start : w.Has P.init seed) (bound : seed ≤ cap)
    (exactMax : ∃ t, seed ⊔ result t = cap)
    (writes : ∀ l, W l ∨ w.owns l → writable P n l)
    (final : w.Has N cap)
    (frame : ∀ l, ¬W l → ¬w.owns l → N l = P.init l) :
    Total P n (fun z => Ended P z ∧ z.mem = N) (initial P) := by
  obtain ⟨_,go⟩ := run.finishFrom start bound exactMax
  apply Total.mono (go.total writes)
  rintro y ⟨halt,⟨hi,same⟩,untouched⟩
  refine ⟨halt,funext fun l => ?_⟩
  by_cases h : w.owns l
  · exact w.bytes hi final l h
  by_cases hw : W l
  · exact same _ hw
  · exact (untouched l (not_or.mpr ⟨hw,h⟩)).trans (frame l hw h).symm

variable {C : List PInstr} {read write : T → Loc → Prop}

theorem grid [Fintype T] (code : ∀ t, (P.env t).code = C) (free : independent C)
    (start : w.Has P.init seed) (bound : seed ≤ cap)
    (le : ∀ t, result t ≤ cap) (exactMax : ∃ t, max seed (result t) = cap)
    (runs : ∀ t, ∃ m, Local P t w (read t) (write t) m (halt P t) P.init (P.env t).start
      (result t) ∧ ∀ l, write t l → N l = m l)
    (owned : ∀ t l, write t l → read t l)
    (apart : ∀ t l, w.owns l → ¬read t l)
    (disjoint : ∀ t u l, write t l → read u l → t = u)
    (writes : ∀ l, (∃ t, write t l) ∨ w.owns l → writable P n l)
    (final : w.Has N cap)
    (frame : ∀ l, (∀ t, ¬write t l) → ¬w.owns l → N l = P.init l) :
    Total P n (fun x => Ended P x ∧ x.mem = N) (initial P) := by
  let W := fun l => ∃ t, write t l
  let R := fun l => ∃ t, read t l
  have parts : Partition (fun _ => True) R W (fun i t => t = i) read write :=
    ⟨fun _ => ⟨fun _ => ⟨_,rfl⟩,fun _ => trivial⟩,fun _ _ _ a b => a.symm.trans b,
     fun i l h => ⟨i,h⟩,fun _ => Iff.rfl,
     fun t u l h a => disjoint t u l h (a.elim id (owned _ _))⟩
  have run : Run P (fun _ => True) 0 w cap result R W (initial P) N := by
    refine Run.parallel parts ?_ ?_
    · rintro l hw (⟨t,h⟩|⟨t,h⟩)
      · exact apart t l hw h
      · exact apart t l hw (owned _ _ h)
    · intro t
      obtain ⟨m,go,same⟩ := runs t
      exact go.run (apart t) (owned t) (le t) same
  have full := run.lift (r':=2) (by decide)
    (fun t _ _ _ _ _ hs _ _ => (independent.not_reached free (code t) hs).elim)
  exact full.terminal start bound exactMax writes final (fun l miss => frame l (not_exists.mp miss))

end Maximum

namespace Word

variable {b w a o : ℕ} {l : Loc} {e : Env Reg Loc} {sp : Win}

def target (k b w : ℕ) (h : w = 4 ∨ w = 8) : Maximum.Word :=
  ⟨w,h,(List.range w).map (fun j => .heap k (b+j)), by simp,
    List.nodup_range.map (by intro i j eq; exact Nat.add_left_cancel (Loc.heap.inj eq).2)⟩

theorem target_owns (h : w = 4 ∨ w = 8) :
    (target k b w h).owns l ↔ bytes k b w l := by
  simp only [Maximum.Word.owns,target,List.mem_map,List.mem_range,bytes,eq_comm]

theorem At.target_has {h : w = 4 ∨ w = 8} (v : At M k b w a) :
    (target k b w h).Has M a := by
  refine ⟨v.1,?_⟩
  intro j l get
  rw [target] at get
  dsimp only at get
  rw [List.getElem?_map] at get
  obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp get
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hi
  rw [List.getElem_range]
  exact v.2 _ (by simpa using lt)

theorem single_bytes {ls : List Loc} (h : e.elems sp w 1 a = some [ls]) :
    e.bytes sp w w a = some ls := by
  simp only [Env.elems,Nat.mul_one,List.range_succ,List.range_zero,List.nil_append,
    List.mapM_cons,List.mapM_nil,Nat.zero_mul,Nat.add_zero] at h
  unfold Env.bytes
  cases eq : (e.locate sp w a).isSome <;> simp [eq] at h ⊢
  cases h' : (List.range w).mapM (fun j => e.locate sp 1 (a+j)) <;> simp_all

end Word
end PtxSym.Block
