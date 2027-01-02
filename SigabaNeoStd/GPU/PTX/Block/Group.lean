import SigabaNeoStd.GPU.PTX.Sym
import SigabaNeoStd.GPU.PTX.Block.Lane

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T I : Type} {P : Machine T} {g : T → Prop} {r : ℕ}
  {R W S U : Loc → Prop} {x y z : State T}

theorem Rule.Runs.total {n k : ℕ} {post : State T → Prop}
    (run : (rule P (fun _ => True) 2 (fun _ => True) (writable P n)).Runs post k x) :
    Total P n post x := by
  induction k generalizing x with
  | zero => exact .done (run x (Agreement.refl x))
  | succ k ih =>
    obtain ⟨⟨a,y,_,ha⟩,step⟩ := run x (Agreement.refl x)
    have le (b : Event T) : level b.2 ≤ 2 := by
      rcases b with ⟨_,_ | (_|_|_)⟩ <;> simp [level]
    exact .more ⟨a,y,ha⟩ (fun b z hb => (step b z ⟨trivial,le b⟩ hb).1)
      (fun b z hb => ih (step b z ⟨trivial,le b⟩ hb).2)

theorem Spec.executes {n : ℕ} {sizes : Fin n → ℕ} {status : UInt32}
    {views : Fin n → ByteArray}
    (h : Spec P (fun _ => True) 2 R W (initial P) y)
    (writes : ∀ l, W l → writable P n l)
    (done : Ended P y)
    (outputs : ∀ v, (∀ l, W l → y.mem l = v l) →
      Readback ⟨y.thread,v⟩ sizes status views) :
    Executes P sizes status views := by
  obtain ⟨k,hk⟩ := h
  apply Rule.Runs.total (k := k)
  have run := hk _ (.refl _)
  have finish : (rule P (fun _ => True) 2 R W).Runs
      (fun x => Ended P x ∧ Readback x sizes status views) k (initial P) := by
    apply run.map
    intro v hv
    refine ⟨fun t => ?_, outputs v.mem hv.bytes⟩
    rw [← hv.threads _ trivial]
    exact done t
  exact finish.enlarge rfl (fun _ => id) (fun _ _ _ _ a _ => a)
    (fun _ _ a => Agreement.restrict a (fun _ => id)
      (fun _ _ => .inl trivial)) (fun _ _ _ e =>
        effect.mono e (fun _ => id) (fun _ _ => trivial) writes)

theorem Spec.sync (h : Spec P g r R W x y) (sc : Scope) (simple : sc = .warp ∨ sc = .cta) (member : ∃ t, g t)
    (members : ∀ t, g t → ∀ u, part P sc t u ↔ g u)
    (hr : level (.meet sc) ≤ r)
    (ready : ∀ t, g t → (y.thread t).fault = false ∧ reached (P.env t) (y.thread t) sc) :
    Spec P g r R W x (advance y) := by
  simpa only [or_false] using
    h.seq (barrier sc simple member members hr ready) (fun _ h => h.elim) (fun _ _ _ => rfl)

theorem Spec.phases (p : Spec P g r R W x y) (q : Spec P g r S U y z)
    (init : ∀ l, S l → ¬ W l → x.mem l = y.mem l)
    (final : ∀ l, W l → ¬ U l → y.mem l = z.mem l)
    (inputs : ∀ l, R l → S l) :
    Spec P g r S (fun l => W l ∨ U l) x z :=
  (p.seq q init final).inputs fun l h => h.elim (inputs l) id

/-- Distribute an interval with no synchronizations over the participating lanes.
No write by a lane can overlap the read set or a write by another lane. -/
theorem lanes [Fintype I] (atLane : I → T) (wr : I → Loc → Prop)
    (member : ∀ t, g t ↔ ∃ i, t = atLane i)
    (inj : Function.Injective atLane)
    (outputs : ∀ l, W l ↔ ∃ i, wr i l)
    (free : ∀ i l, wr i l → ¬ R l)
    (unique : ∀ i j l, wr i l → wr j l → i = j)
    (run : ∀ i, Lane P (atLane i) R x.mem y.mem
      (x.thread (atLane i)) (y.thread (atLane i)) (wr i))
    (idle : ∀ t, g t → Waiting P 0 t (y.thread t)) :
    Spec P g 0 R W x y := by
  let split : Partition g R W (fun i t => t = atLane i) (fun _ => R) wr :=
    ⟨member, fun _ _ _ a b => inj (a.symm.trans b), fun _ _ => id, outputs,
     fun i j l hi hj => unique i j l hi (hj.resolve_left (free i l hi))⟩
  exact Spec.parallel split (fun i => (run i).toSpec rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl)) idle

/-- A static check on *every* instruction, including branches not taken. -/
def noWarp (C : List PInstr) : Bool :=
  C.all fun i => match i.2 with
    | .barWarp _ | .shfl .. | .vote .. => false
    | _ => true

theorem noWarp.part {C : List PInstr} {t u : T} {s : Thread} {sc : Scope}
    (code : (P.env t).code = C) (nw : noWarp C = true)
    (hs : reached (P.env t) s sc) (same : P.cta u = P.cta t) : Block.part P sc t u := by
  cases sc with
  | cta => exact ⟨same,.inl rfl⟩
  | warp =>
    simp only [reached,code] at hs
    unfold noWarp at nw
    have contra := List.all_eq_true.mp nw _ (List.mem_of_getElem? hs)
    cases contra
  | exchange _ =>
    simp only [reached,code] at hs
    unfold noWarp at nw
    split at hs <;> first
    | contradiction
    | rename_i eq;have := List.all_eq_true.mp nw _ (List.mem_of_getElem? eq);cases this

theorem Spec.cta {C : List PInstr} (h : Spec P g 0 R W x y)
    (code : ∀ t, g t → (P.env t).code = C)
    (nw : noWarp C = true) (same : ∀ t u, g t → g u → P.cta u = P.cta t) :
    Spec P g 2 R W x y := by
  refine h.lift (by decide) ?_
  intro t sc ht _ _ s hs u hu
  exact noWarp.part (code t ht) nw hs (same t u ht hu)

end PtxSym.Block
