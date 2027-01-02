import SigabaNeoStd.GPU.PTX.Block.MaximumPath
import SigabaNeoStd.GPU.PTX.Block.MaximumTarget
import SigabaNeoStd.GPU.PTX.Block.Bounded

/-!
# Rely and guarantee conditions for concurrent maxima

Other lanes may raise the value at any instruction boundary. They must
keep it under the common upper bound and leave this lane's payload alone.
-/

namespace PtxSym.Block.Maximum
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {T : Type} {P : Machine T} {t : T} {s z : Thread} {α : Type} [SemilatticeSup α] {w : Target α}
  {R W U V : Loc → Prop} {M N : Mem} {i k : ℕ} {a b v cap : α} {H J : Thread → Prop}

def Target.Grows (w : Target α) (cap : α) (m m' : Mem) :=
  ∀ a, w.Has m a → a ≤ cap → ∃ b, w.Has m' b ∧ a ≤ b ∧ b ≤ cap

theorem Target.Grows.same {m m' : Mem} (eq : ∀ l, w.owns l → m l = m' l) :
    w.Grows cap m m' :=
  fun a ha h => ⟨a,w.same ha eq,le_rfl,h⟩

theorem Target.Grows.trans {m₁ m₂ m₃ : Mem}
    (p : w.Grows cap m₁ m₂) (q : w.Grows cap m₂ m₃) : w.Grows cap m₁ m₃ := by
  intro a ha h
  obtain ⟨b,hb,le,hb'⟩ := p a ha h
  obtain ⟨c,hc,le',hc'⟩ := q b hb hb'
  exact ⟨c,hc,le.trans le',hc'⟩

def group (P : Machine T) (g : T → Prop) (r : ℕ) (w : Target α) (R W : Loc → Prop) (cap : α) :
    Rule (State T) (Event T) where
  edge := Next P
  permits := fun e => g e.1 ∧ level e.2 ≤ r
  rely := fun x y => Agreement g (fun l => R l ∨ W l) x y ∧ w.Grows cap x.mem y.mem
  effect := fun x e y => effect g (fun _ => True)
    (fun l => W l ∨ w.owns l) x e y ∧ w.Grows cap x.mem y.mem

abbrev task (P : Machine T) (t : T) (w : Target α) := group P (· = t) 0 w

structure Check (t : T) (w : Target α) (R U : Loc → Prop) (M N : Mem)
    (H : Thread → Prop) (b cap : α) (x : State T) : Prop where
  lane : H (x.thread t)
  input : ∀ l, R l → M l = x.mem l
  output : ∀ l, U l → N l = x.mem l
  value : ∃ a, w.Has x.mem a ∧ b ≤ a ∧ a ≤ cap

variable {x y : State T}

theorem Check.stable (start : Check t w R U M N H b cap x) (sub : ∀ l, U l → W l)
    (agree : (task P t w R W cap).rely x y) :
    Check t w R U M N H b cap y := by
  obtain ⟨a,ha,lo,hi⟩ := start.value
  obtain ⟨v,hv,lo',hi'⟩ := agree.2 a ha hi
  exact ⟨agree.1.threads t rfl ▸ start.lane,
    fun l h => (start.input _ h).trans (agree.1.bytes l (.inl h)),
    fun l h => (start.output _ h).trans (agree.1.bytes l (.inr (sub l h))),
    v,hv,lo.trans lo',hi'⟩

theorem plain {g : T → Prop} {r : ℕ} {F K : State T → Prop}
    (h : (rule P g r R V).Runs F k x)
    (sub : ∀ l, V l → W l)
    (free : ∀ l, W l → ¬w.owns l) (start : K x)
    (stable : ∀ x y, (group P g r w R W cap).rely x y → K x → K y)
    (keep : ∀ x e y, effect g R V x e y → K x → K y) :
    (group P g r w R W cap).Bounded (fun y => F y ∧ K y) k x := by
  have env : ∀ x y, (group P g r w R W cap).rely x y →
      (rule P g r R V).rely x y :=
    fun _ _ a => a.1.restrict (fun _ => id) (fun l h => h.imp id (sub l))
  induction k generalizing x with
  | zero => exact .done fun y hy => ⟨h y (env _ _ hy),stable x y hy start⟩
  | succ k ih =>
    refine .step fun y hy => ?_
    obtain ⟨can,go⟩ := h y (env _ _ hy)
    refine ⟨can,fun e z he hz => ?_⟩
    obtain ⟨good,hz'⟩ := go e z he hz
    refine ⟨⟨good.mono (fun _ => id) (fun _ _ => trivial) (fun l hl => .inl (sub l hl)),
      Target.Grows.same ?_⟩,ih hz' (keep _ _ _ good (stable _ _ hy start))⟩
    exact fun l hl => good.1.bytes _ (fun hv => free _ (sub _ hv) hl)

theorem regular (h : Lane P t R M N s z V)
    (sub : ∀ l, V l → W l) (old : ∀ l, U l → W l)
    (free : ∀ l, W l → ¬R l) (sep : ∀ l, W l → ¬w.owns l) (cap b : α) :
    ∃ k, ∀ x, Check t w R U M N (· = s) b cap x →
      (task P t w R W cap).Bounded
        (Check t w R (fun l => U l ∨ V l) M N (· = z) b cap) k x := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,fun x start => ?_⟩
  have beginAt : Agreement (· = t) R ⟨fun _ => s,M⟩ x :=
    ⟨by rintro _ rfl; exact start.lane.symm,start.input⟩
  let preserve (x : State T) := Check t w R (fun l => U l ∧ ¬V l) M N (fun _ => True) b cap x
  have first : preserve x :=
    ⟨trivial,start.input,fun l hl => start.output l hl.1,start.value⟩
  apply (plain (cap := cap) (hk x beginAt) sub sep first
    (fun _ _ agree g => g.stable (P := P) (W := W) (fun l hl => old l hl.1) agree) ?_).map
  · rintro y ⟨ey,gy⟩
    refine ⟨(ey.threads _ rfl).symm,gy.input,?_,gy.value⟩
    intro l hl
    by_cases h : V l
    · exact ey.bytes _ h
    · exact gy.output _ ⟨hl.resolve_right h,h⟩
  · intro x e y he g
    obtain ⟨a,ha,lo,hi⟩ := g.value
    exact ⟨trivial,fun l hl => (g.input l hl).trans
      (he.1.bytes l fun hv => free l (sub l hv) hl),
      fun l hl => (g.output l hl).trans (he.1.bytes l hl.2),
      a,w.same ha (fun l hl => he.1.bytes l fun hv => sep l (sub l hv) hl),lo,hi⟩

end PtxSym.Block.Maximum
