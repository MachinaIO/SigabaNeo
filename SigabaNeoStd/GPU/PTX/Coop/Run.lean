import SigabaNeoStd.GPU.PTX.Coop.Job

namespace PtxSym.Block.Coop
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


/-! A software barrier cycle with all warp and block interleavings,
including overlapping arrival and previous release code. -/
variable {n O : ℕ} [NeZero n] {P : Machine (Threads n)} {x y z : State (Threads n)}
  {h live b : Bool} {c d : Fin n} {v i j : ℕ} {e : Event (Threads n)}

def Held (g : Gate P h) (x : State (Threads n)) := ∀ c, ∃ k, Queue P c g.after k x

namespace Job

variable {J : Job P h} {k : ℕ} {post : State (Threads n) → Prop}

private theorem ordinary {R W : Loc → Prop} (eff : effect (blockOf c) R W x e y)
    (sub : ∀ l, W l → J.write c l) (sep : Separate P O J.read J.write) (hm : Has x.mem v) :
    Touch J.write c x e y ∧ Has y.mem v :=
  ⟨eff.mono (fun _ => id) (fun _ _ => trivial) (fun l h => .inl (sub l h)),
    hm.same fun l st => eff.1.bytes _ (fun w => sep.free c l (.inr (sub l w)) st)⟩

omit [NeZero n] in
private theorem noWrite {R : Loc → Prop} (eff : effect (blockOf c) R blank x e y) :
    x.mem = y.mem := funext fun l => eff.1.bytes l id

private theorem mark {a : Bool} (flag : a = false ∨ live = false)
    (hm : Has y.mem v) (c : Fin n) :
    a = false ∧ Has y.mem v ∨ false = false ∧ a = true ∧
      Has y.mem (if live then (v + delta c) % 2^32 else v) := by
  cases a
  · exact .inl ⟨rfl,hm⟩
  · rw [flag.resolve_left (by decide)];exact .inr ⟨rfl,rfl,hm⟩

theorem Task.step (a : J.Task c b i j x) (full : Geometry P) (sep : Separate P O J.read J.write)
    (res : J.Resume) (hv : Sense h v) (hm : Has x.mem v)
    (hc : blockOf c e.1) (he : Next P x e y) :
    Touch J.write c x e y ∧ Advances J.live J.Task c b i j v y := by
  cases a with
  | wake mem q =>
    rcases J.prev.pollStep q full hv hm hc he with ⟨eff,k,lt,after⟩|⟨_,eff,z,go,eq,ready⟩
    · obtain ⟨f,w⟩ := ordinary eff (fun _ h => h.elim) sep hm
      rw [noWrite eff] at mem
      exact ⟨f,_,_,_,.wake mem after,.inr ⟨rfl,lt⟩,.inl ⟨rfl,w⟩⟩
    · obtain ⟨f,w⟩ := ordinary eff (fun _ h => h.elim) sep hm
      rw [noWrite eff] at mem
      obtain ⟨_,r⟩ := (res.start full mem go eq ready).run mem
      obtain ⟨b,i,j,t,small,flag⟩ := r.first
      exact ⟨f,b,i,j,t,.inl (by omega),mark flag w c⟩
  | work run =>
    have le : level e.2 ≤ 2 := by rcases e with ⟨_,_|(_|_)⟩ <;> simp [level]
    obtain ⟨eff,next⟩ := (run x (Agreement.refl _)).2 e y ⟨hc,le⟩ he
    obtain ⟨f,w⟩ := ordinary eff (fun _ => id) sep hm
    obtain ⟨b,i,j,t,small,flag⟩ := Running.first (J := J) next
    exact ⟨f,b,i,j,t,by omega,mark flag w c⟩
  | send active out q =>
    rcases J.next.addStep q full hv hm hc he with ⟨eff,k,lt,after⟩|⟨eff,sense,k,after⟩
    · obtain ⟨f,w⟩ := ordinary eff (fun _ h => h.elim) sep hm
      rw [noWrite eff] at out
      exact ⟨f,_,_,_,.send active out after,.inr ⟨rfl,lt⟩,.inl ⟨rfl,w⟩⟩
    · have out' := out.keep (m' := y.mem) (fun l h => eff.1.bytes _ (sep.free c l h))
      exact ⟨eff.mono (fun _ => id) (fun _ => id) (fun _ => Or.inr),_,_,_,.wait active out' after,
        .inl (by decide),.inr ⟨rfl,rfl,by rw [active];exact sense⟩⟩
  | wait active out q =>
    rcases J.next.pollStep q full hv hm hc he with ⟨eff,k,lt,after⟩|⟨ne,_⟩
    · obtain ⟨f,w⟩ := ordinary eff (fun _ h => h.elim) sep hm
      rw [noWrite eff] at out
      exact ⟨f,_,_,_,.wait active out after,.inr ⟨rfl,lt⟩,.inl ⟨rfl,w⟩⟩
    · exact (ne rfl).elim
  | done _ _ stop => exact (stop.idle hc he).elim

theorem phase (full : Geometry P) (sep : Separate P O J.read J.write) (res : J.Resume) :
    Phase P h J.live J.read J.write J.Task :=
  ⟨fun a => a.keep,fun a => a.can,fun a => a.step full sep res⟩

theorem activeEnd (active : J.live = true)
    (after : ∀ y, Has y.mem (base (!h)) → (∀ c, J.Output c y.mem) → Held J.next y → Total P O post y)
    (s : Has x.mem (base (advance J.live h))) (q : ∀ c, ∃ i j, J.Task c true i j x) :
    Total P O post x := by
  rw [active] at s
  have endOfPhase (c : Fin n) : J.Output c x.mem ∧ ∃ k, Queue P c J.next.after k x := by
    obtain ⟨_,_,t⟩ := q c
    cases t with
    | wait _ out q => exact ⟨out,_,q⟩
    | done done _ _ => simp [active] at done
  exact after x s (fun c => (endOfPhase c).1) (fun c => (endOfPhase c).2)

theorem beginRun (full : Geometry P) (max : n < 2^31) (sep : Separate P O J.read J.write)
    (empty : J.prev = Gate.empty P (!h)) (active : J.live = true)
    (s : Has x.mem (base h)) (pre : ∀ c, J.Input c x.mem) (run : ∀ c, J.Body c x)
    (after : ∀ y, Has y.mem (base (!h)) → (∀ c, J.Output c y.mem) → Held J.next y → Total P O post y) :
    Total P O post x := by
  have res : J.Resume := by
    intro c z _ ready
    rw [empty] at ready
    exact (ready (c,0) rfl).elim
  refine (phase full sep res).run max sep s ?_ (fun _ => activeEnd active after)
  intro c
  obtain ⟨_,r⟩ := (run c).run (pre c)
  obtain ⟨b,i,j,t,_,flag⟩ := r.first
  rw [flag.resolve_right (by simp [active])] at t
  exact ⟨i,j,t⟩

theorem middle (full : Geometry P) (max : n < 2^31) (sep : Separate P O J.read J.write)
    (active : J.live = true) (s : Has x.mem (base h)) (pre : ∀ c, J.Input c x.mem)
    (before : Held J.prev x) (res : J.Resume)
    (after : ∀ y, Has y.mem (base (!h)) → (∀ c, J.Output c y.mem) → Held J.next y → Total P O post y) :
    Total P O post x := by
  refine (phase full sep res).run max sep s ?_ (fun _ => activeEnd active after)
  intro c;obtain ⟨_,q⟩ := before c
  exact ⟨_,_,.wake (pre c) q⟩

theorem finish (full : Geometry P) (max : n < 2^31) (sep : Separate P O J.read J.write)
    (active : J.live = false) (s : Has x.mem (base h)) (pre : ∀ c, J.Input c x.mem)
    (before : Held J.prev x) (res : J.Resume)
    (after : ∀ y, Has y.mem (base h) → (∀ c, J.Output c y.mem) → Ended P y → post y) :
    Total P O post x := by
  refine (phase full sep res).run max sep s ?_ ?_
  · intro c;obtain ⟨_,q⟩ := before c
    exact ⟨_,_,.wake (pre c) q⟩
  · intro y status done
    rw [active] at status
    have ended (c : Fin n) : J.Output c y.mem ∧ EndBlock P c y := by
      obtain ⟨_,_,t⟩ := done c
      cases t with
      | done _ out he => exact ⟨out,he⟩
      | wait running _ _ => simp [active] at running
    exact .done (after y status (fun c => (ended c).1) (fun t => (ended t.1).2 t rfl))

end Job

end PtxSym.Block.Coop
