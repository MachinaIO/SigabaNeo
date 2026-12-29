import SigabaNeoStd.Circuit.Direct.Compiler.Store
import SigabaNeoStd.Circuit.Direct.Compiler.Nodes

/-! Copies are static wiring. Each selected bit comes from a NAND mux.
Only a missing selected source rejects, even on ill-addressed programs. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Block
set_option autoImplicit false
variable {g : Implementation} {κ ops : Nat} {e : WiringEnv} {s : Store} {R : Locks}

theorem copy_ok (hs : Bounded g κ e R s) (dst src : Ref) (n : Size)
    (hr : ∀ v, R dst.buf v) (hw : wired g (.copy dst src n) = true) :
    Related (ops := ops) (Bounded g κ e R)
      (Phase.run g κ Program.handler s (.copy e dst src (n.eval κ e)))
      ((Node.copy dst src n).run g κ Program.handler e s) := by
  simp only [wired,decide_eq_true_eq] at hw
  rw [Phase.run,Node.run]
  refine (read_ok hs src (n.eval κ e)).bind (fun xs hx => write_ok hs dst hr ?_)
  rw [← width_eq,hw,width_eq]
  exact hx.2

theorem probe_bit {w a : Nat} (ha : a < 2^w) :
    (probe w).run a.testBit 0 = decide (a ≠ 0) := by
  rw [probe]
  split
  · subst w
    rw [wire_id]
    change a < 2 at ha
    interval_cases a <;> rfl
  · exact any_bit _ ha (fun _ _ => rfl)

theorem selected_ok (t : Bool) (w : Nat) (a b : Option (List Nat))
    (h : ∀ y, (if t then a else b) = some y → y.length = 1 ∧ Fits w y) :
    selected t w (mux w) a b = (if t then a else b) := by
  cases t
  · cases b with
    | none => rfl
    | some y =>
      obtain ⟨hl,hf⟩ := h y rfl
      obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp hl
      simp only [selected,Bool.false_eq_true,↓reduceIte,Option.isSome_some,
        Option.some.injEq,List.cons.injEq,and_true]
      apply bits_nat (hf u List.mem_cons_self)
      intro i hi
      rw [mux_bit _ _ hi,append_left (by decide : 0 < 1), Nat.add_assoc,
        append_right,append_right,append_right]
      rfl
  · cases a with
    | none => rfl
    | some y =>
      obtain ⟨hl,hf⟩ := h y rfl
      obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp hl
      simp only [selected,↓reduceIte,Option.isSome_some,Option.some.injEq,List.cons.injEq,and_true]
      apply bits_nat (hf u List.mem_cons_self)
      intro i hi
      rw [mux_bit _ _ hi,append_left (by decide : 0 < 1),append_right,append_left hi]
      rfl

theorem select_ok (hs : Bounded g κ e R s) (dst c a b : Ref)
    (free : ∀ v, R dst.buf v) (hw : wired g (.select dst c a b) = true) :
    let w := (width g dst).eval κ e
    Related (ops := ops) (Bounded g κ e R)
      (Phase.run g κ Program.handler s
        (.select e dst c a b w (probe ((width g c).eval κ e)) (mux w)))
      ((Node.select dst c a b).run g κ Program.handler e s) := by
  simp only [wired,decide_eq_true_eq] at hw
  intro w
  rw [Phase.run,Node.run]
  refine (read_ok hs c 1).bind (fun v hv => ?_)
  have hl := hv.1
  obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp hl
  have hu := hv.2 u List.mem_cons_self
  dsimp only [List.headD]
  rw [width_eq,probe_bit hu]
  let t := decide (u ≠ 0)
  let r := if t then a else b
  have hr : (if u ≠ 0 then a else b) = r := by simp [r,t]
  change Related (ops := ops) (Bounded g κ e R) _ (readRef κ s e (if u ≠ 0 then a else b) 1 >>=
    writeRef g κ s e dst)
  rw [hr]
  have hw' : widthAt g κ e r = w := by
    rw [← width_eq]
    unfold r w
    split
    · rw [hw.1]
    · rw [hw.2]
  have read := read_option (ops := ops) hs r 1
  have hport : (if t then readRef (m := Option) κ s e a 1 else readRef κ s e b 1) =
      readRef κ s e r 1 := by unfold r; split <;> rfl
  have shape : ∀ y, (if t then readRef (m := Option) κ s e a 1 else readRef κ s e b 1) =
      some y → y.length = 1 ∧ Fits w y := by
    intro y hy
    rw [hport] at hy
    rw [hy] at read
    rw [← hw']
    exact read.2
  rw [selected_ok t w _ _ shape,hport]
  cases ho : readRef (m := Option) κ s e r 1 with
  | none =>
    rw [ho] at read
    rw [show readRef (m := Exec ops) κ s e r 1 = failure from read,failure_bind]
    exact .fail
  | some y =>
    rw [ho] at read
    obtain ⟨he,hf⟩ := read
    rw [he,pure_bind]
    exact write_ok hs dst free (by rw [← width_eq,← show widthAt g κ e r = (width g dst).eval κ e from hw']; exact hf.2)

end SigabaNeo.Circuit.Direct.Compiler
