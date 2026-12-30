import SigabaNeoStd.GPU.PTX.Block.Join

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T : Type} {P : Machine T} {t : T} {R W U : Loc → Prop} {M N : Mem}
  {s z a : Thread}

def blank : Loc → Prop := fun _ => False

def Lane (P : Machine T) (t : T) (R : Loc → Prop) (M N : Mem)
    (s z : Thread) (W : Loc → Prop) : Prop :=
  Spec P (· = t) 0 R W ⟨fun _ => s, M⟩ ⟨fun _ => z, N⟩

theorem Lane.toSpec (h : Lane P t R M N s z W) {x y : State T}
    (hs : x.thread t = s) (hz : y.thread t = z)
    (hm : ∀ l, R l → x.mem l = M l) (hn : ∀ l, W l → y.mem l = N l) :
    Spec P (· = t) 0 R W x y := by
  exact Spec.change h ⟨by rintro _ rfl; exact hs.symm,fun _ hr => (hm _ hr).symm⟩
    ⟨by rintro _ rfl; exact hz.symm,fun _ hw => (hn _ hw).symm⟩

theorem Lane.nil (s : Thread) : Lane P t R M N s s blank := by
  refine ⟨0, fun v hv u hu => ?_⟩
  exact ⟨fun i hi => (hv.threads i hi).trans (hu.threads i hi),fun _ h => h.elim⟩

theorem Lane.follow {S : Loc → Prop} (h : Lane P t R M N s a W) (k : Lane P t S M N a z U)
    (subset : ∀ l, S l → R l) (free : ∀ l, W l → ¬ S l) : Lane P t R M N s z (fun l => W l ∨ U l) := by
  classical
  let mid : State T := ⟨fun _ => a, fun l => if W l then N l else M l⟩
  have one : Spec P (· = t) 0 R W ⟨fun _ => s, M⟩ mid :=
    h.toSpec rfl rfl (fun _ _ => rfl) (fun _ hw => ite_eq_left hw)
  have two : Spec P (· = t) 0 S U mid ⟨fun _ => z, N⟩ :=
    k.toSpec rfl rfl (fun l hr => ite_eq_right (fun hw => free _ hw hr)) (fun _ _ => rfl)
  have both := one.seq two (fun _ _ hn => (ite_eq_right hn).symm) (fun _ hw _ => ite_eq_left hw)
  exact both.inputs (fun l hr => hr.elim id (subset l))

theorem Lane.append (h : Lane P t R M N s a W) (k : Lane P t R M N a z U)
    (free : ∀ l, W l → ¬ R l) : Lane P t R M N s z (fun l => W l ∨ U l) :=
  h.follow k (fun _ => id) free

theorem Lane.before (h : Lane P t R M N s a blank) (k : Lane P t R M N a z W) :
    Lane P t R M N s z W := by
  simpa only [blank, false_or] using h.append k (fun _ h => h.elim)

theorem Lane.after (h : Lane P t R M N s a W) (k : Lane P t R M N a z blank)
    (free : ∀ l, W l → ¬ R l) : Lane P t R M N s z W := by
  simpa only [blank, or_false] using h.append k free

theorem Lane.loop {n : ℕ} (I : ℕ → Thread → Prop)
    (step : ∀ j < n, ∀ a, I j a → ∃ b, Lane P t R M N a b blank ∧ I (j+1) b)
    (start : I 0 s) : ∃ z, Lane P t R M N s z blank ∧ I n z := by
  induction n with
  | zero => exact ⟨s,.nil _,start⟩
  | succ k ih =>
    obtain ⟨u,first,hu⟩ := ih (fun j hj => step j (by omega))
    obtain ⟨v,last,hv⟩ := step k (by omega) u hu
    exact ⟨v,first.before last,hv⟩

/-- A total, deterministic transition from a single lane. The postcondition
mentions every changed byte and every possible choice of the PTX step. -/
theorem Lane.single {rec : StepOut Loc}
    (ready : ∀ sc, ¬ reached (P.env t) s sc)
    (valid : Valid (P.env t) s rec z) (touch : fits R W rec)
    (check : ∀ m : Mem, (∀ l, R l → M l = m l) →
      (∃ m', Transfer m rec m') ∧
      ∀ r v m', Valid (P.env t) s r v → Transfer m r m' →
        r = rec ∧ v = z ∧ (∀ l, ¬ W l → m l = m' l) ∧ (∀ l, W l → N l = m' l)) :
    Lane P t R M N s z W := by
  classical
  refine ⟨1, fun v hv u hu => ?_⟩
  have ht : u.thread t = s := ((hv.threads t rfl).trans (hu.threads t rfl)).symm
  obtain ⟨⟨m',hm⟩,det⟩ := check u.mem (fun l hl =>
    (hv.bytes _ hl).trans (hu.bytes l (.inl hl)))
  constructor
  · let w : State T := ⟨Function.update u.thread t z, m'⟩
    refine ⟨(t,.single rec),w,⟨rfl,le_rfl⟩,?_,?_,hm,?_⟩
    · exact ht.symm ▸ ready
    · simpa only [w, ht, Function.update_self] using valid
    · exact fun i hi => Function.update_of_ne hi _ _
  · rintro ⟨i,op⟩ y ⟨hi,ha⟩ hn
    change i = t at hi
    subst i
    cases op with
    | meet sc => cases sc <;> cases ha
    | single r =>
      obtain ⟨_,hstep,hmem,hother⟩ := hn
      rw [ht] at hstep
      obtain ⟨rfl,hz,preserve,written⟩ := det r _ _ hstep hmem
      refine ⟨⟨⟨fun i hi => (hother i hi).symm, preserve⟩,touch⟩,?_⟩
      intro w hw
      constructor
      · rintro _ rfl
        exact hz.symm.trans (hw.threads _ rfl)
      · exact fun l hl => (written l hl).trans (hw.bytes _ (.inr hl))

theorem Lane.pure
    (ready : ∀ sc, ¬ reached (P.env t) s sc)
    (step : Valid (P.env t) s recPure z ∧
      ∀ r v, Valid (P.env t) s r v → r = recPure ∧ v = z) :
    Lane P t R M N s z blank := by
  refine Lane.single ready step.1 (by simp [fits,recPure]) fun m _ => ⟨⟨_,.pure⟩,?_⟩
  intro r v b hv h
  obtain ⟨rfl,rfl⟩ := step.2 _ _ hv
  cases h
  exact ⟨rfl,rfl,fun _ _ => rfl,fun _ h => h.elim⟩

theorem Lane.exit (hf : s.fault = false) (hc : (P.env t).code[s.pc]? = some (none, .exit)) :
    Lane P t R M N s {s with pc := (P.env t).code.length} blank := by
  have step := ptx_step_exit hf hc
  refine Lane.single (fun sc => by cases sc <;> simp [reached,hc]) step.1
    (by simp [fits,recExit,within]) fun m _ => ⟨⟨_,.exit⟩,?_⟩
  intro r v b hv h
  obtain ⟨rfl,rfl⟩ := step.2 _ _ hv
  cases h with
  | exit => exact ⟨rfl,rfl,fun _ _ => rfl,fun _ h => h.elim⟩
  | memory h => cases h

end PtxSym.Block
