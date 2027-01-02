import SigabaNeoStd.GPU.PTX.Block.Lane
import SigabaNeoStd.GPU.PTX.Block.Bounded
import SigabaNeoStd.GPU.PTX.Block.Reciprocal

/-!
# Lane paths with finitely many possible register values

Both approximate reciprocals and call-clobbered carry bits have more
than one allowed result. Every result must reach the postcondition.
The intervening ordinary lane segments write disjoint private bytes.
-/

namespace PtxSym.Block.Choice
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T : Type} {P : Machine T} {t : T} {s z : Thread}
  {R W U V : Loc → Prop} {M N : Mem} {k : ℕ} {H J : Thread → Prop}

/-- An unguarded local step with a finite range. `exactly` covers every
possible successor and `progress` excludes a blocked step. -/
structure Local (e : Env Reg Loc) (s : Thread) (d : Reg) (n : ℕ) (Q : ℕ → Prop) : Prop where
  ready : ∀ sc, ¬reached e s sc
  progress : ∃ y, Q y
  small : ∀ y, Q y → y < n
  exactly : ∀ {o z}, Valid e s o z ↔
    ∃ y, Q y ∧ o = recPure ∧ z = (s.set d y).adv

/-- A successful path to a local postcondition with private writes `W`. -/
inductive Path (P : Machine T) (t : T) (R : Loc → Prop) (M N : Mem)
    (H : Thread → Prop) : Thread → (Loc → Prop) → Prop
  | done {s : Thread} (finish : H s) : Path P t R M N H s blank
  | segment {s z : Thread} {U W : Loc → Prop}
      (lane : Lane P t R M N s z U) (rest : Path P t R M N H z W) :
      Path P t R M N H s (fun l => U l ∨ W l)
  | choose {s : Thread} {d : Reg} {n : ℕ} {Q : ℕ → Prop} {W : Loc → Prop}
      (step : Local (P.env t) s d n Q)
      (rest : ∀ y, Q y → Path P t R M N H (s.set d y).adv W) :
      Path P t R M N H s W

theorem Path.rcp {d : Reg} {src : Src Reg} {x : ℕ}
    (ok : s.fault = false)
    (pc : (P.env t).code[s.pc]? = some (none,.approx .rcp false d [src]))
    (hv : s.val (P.env t) src = some x)
    (valid : ∃ y, Lachesis.Float.Holds .rcp false [x] y)
    (rest : ∀ y, Lachesis.Float.Holds .rcp false [x] y → Path P t R M N H (s.set d y).adv W) :
    Path P t R M N H s W :=
  .choose (n := 2^32) (Q := Lachesis.Float.Holds .rcp false [x])
    ⟨fun sc => by cases sc <;> simp [reached,pc],valid,fun _ h => h.1,rcp_step ok pc hv⟩ rest

/-- Device calls invalidate the PTX carry bit. The continuation must not
rely on a particular value. -/
theorem Path.clobber {d : Reg}
    (ok : s.fault = false)
    (pc : (P.env t).code[s.pc]? = some (none,.havoc 1 d []))
    (rest : ∀ y, y < 2 → Path P t R M N H (s.set d y).adv W) :
    Path P t R M N H s W := by
  refine .choose (n := 2) (Q := (· < 2))
    ⟨fun sc => by cases sc <;> simp [reached,pc],⟨0,by decide⟩,fun _ h => h,?_⟩ rest
  intro o z
  unfold Valid
  rw [pc]
  constructor
  · rintro ⟨n,hn⟩
    change ℕ at n
    by_cases bound : n ≤ 1
    · simp [step,Instr.step,ok,Guard.eval,bound] at hn
      exact ⟨n,Nat.lt_succ_of_le bound,hn.1.symm,hn.2.symm⟩
    · simp [step,Instr.step,ok,Guard.eval,bound] at hn
  · rintro ⟨n,hn,rfl,rfl⟩
    exact ⟨n,by simp [step,Instr.step,ok,Guard.eval,hn,recPure]⟩

theorem Path.plain (lane : Lane P t R M N s z U) (finish : H z) :
    Path P t R M N H s U := by
  simpa only [blank,or_false] using Path.segment lane (.done finish)

theorem Path.before (lane : Lane P t R M N s z blank) (rest : Path P t R M N H z W) :
    Path P t R M N H s W := by
  simpa only [blank,false_or] using Path.segment lane rest

theorem Path.bind (h : Path P t R M N H s U)
    (rest : ∀ z, H z → Path P t R M N J z W) :
    Path P t R M N J s (fun l => U l ∨ W l) := by
  induction h with
  | done finish => simpa only [blank,false_or] using rest _ finish
  | segment lane _ ih => simpa only [or_assoc] using Path.segment lane ih
  | choose st _ ih => exact .choose st ih

theorem Path.thenDo (h : Path P t R M N H s blank)
    (rest : ∀ z, H z → Path P t R M N J z W) :
    Path P t R M N J s W := by
  simpa only [blank,false_or] using h.bind rest

theorem Path.map (h : Path P t R M N H s W) (f : ∀ z, H z → J z) :
    Path P t R M N J s W := by
  simpa only [blank,or_false] using
    h.bind (W := blank) (J := J) fun z hz => .done (f z hz)

/-- The lane is at `H`, its inputs are intact and the bytes `V` are final. -/
private structure Check (t : T) (R V : Loc → Prop) (M N : Mem)
    (H : Thread → Prop) (x : State T) : Prop where
  lane : H (x.thread t)
  input : ∀ l, R l → M l = x.mem l
  output : ∀ l, V l → N l = x.mem l

private theorem Check.stable {x y : State T} (start : Check t R V M N H x)
    (old : ∀ l, V l → W l) (agree : (rule P (· = t) 0 R W).rely x y) :
    Check t R V M N H y :=
  ⟨agree.threads t rfl ▸ start.lane,
    fun l h => (start.input l h).trans (agree.bytes l (.inl h)),
    fun l h => (start.output l h).trans (agree.bytes l (.inr (old l h)))⟩

private theorem regular (h : Lane P t R M N s z U)
    (sub : ∀ l, U l → W l) (old : ∀ l, V l → W l) (free : ∀ l, W l → ¬R l) :
    ∃ k, ∀ x, Check t R V M N (· = s) x →
      (rule P (· = t) 0 R W).Bounded (Check t R (fun l => V l ∨ U l) M N (· = z)) k x := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,fun x start => ?_⟩
  have beginAt : Agreement (· = t) R ⟨fun _ => s,M⟩ x :=
    ⟨by rintro _ rfl; exact start.lane.symm,start.input⟩
  let keep (x : State T) := Check t R (fun l => V l ∧ ¬U l) M N (fun _ => True) x
  have first : keep x := ⟨trivial,start.input,fun l hl => start.output l hl.1⟩
  have run := (hk x beginAt).protect (S := R) (U := W) (H := keep) first (fun _ => id) sub
    (fun _ _ agree g => g.stable (P := P) (W := W) (fun l hl => old l hl.1) agree)
    (fun u _ v he g => ⟨trivial,
      fun l hl => (g.input l hl).trans (he.1.bytes l fun hu => free l (sub l hu) hl),
      fun l hl => (g.output l hl).trans (he.1.bytes l hl.2)⟩)
  refine run.bounded.map ?_
  rintro y ⟨ey,gy⟩
  refine ⟨(ey.threads _ rfl).symm,gy.input,fun l hl => ?_⟩
  by_cases hu : U l
  · exact ey.bytes _ hu
  · exact gy.output _ ⟨hl.resolve_right hu,hu⟩

private theorem issue {F : State T → Prop} {d : Reg} {n : ℕ} {Q : ℕ → Prop}
    (act : Local (P.env t) s d n Q)
    (old : ∀ l, V l → W l)
    (later : ∀ y, Q y →
      ∀ x, Check t R V M N (· = (s.set d y).adv) x → (rule P (· = t) 0 R W).Bounded F k x)
    (x : State T) (hx : Check t R V M N (· = s) x) :
    (rule P (· = t) 0 R W).Bounded F (k+1) x := by
  classical
  refine .step fun y hy => ?_
  have start := hx.stable (P := P) old hy
  have ht : y.thread t = s := start.lane
  constructor
  · obtain ⟨r,hr⟩ := act.progress
    let z : State T := ⟨Function.update y.thread t (s.set d r).adv,y.mem⟩
    refine ⟨(t,.single recPure),z,⟨rfl,le_rfl⟩,?_,?_,.pure,?_⟩
    · intro sc
      rw [ht];exact act.ready sc
    · simpa only [z,ht,Function.update_self] using
        act.exactly.mpr ⟨r,hr,rfl,rfl⟩
    · exact fun i h => Function.update_of_ne h _ _
  · rintro ⟨j,m⟩ z ⟨hj,hm⟩ hn
    change j = t at hj
    subst j
    cases m with
    | meet sc => cases sc <;> cases hm
    | single rec =>
      obtain ⟨_,step,tr,other⟩ := hn
      rw [ht] at step
      obtain ⟨r,hr,rfl,reg⟩ := act.exactly.mp step
      have same : ∀ m' : Mem, Transfer y.mem recPure m' → m' = y.mem := by
        intro m' h
        cases h
        rfl
      have mem : z.mem = y.mem := same _ tr
      refine ⟨⟨⟨fun i h => (other i h).symm,fun l _ => (congrFun mem l).symm⟩,?_⟩,
        later r hr z ⟨reg,?_,?_⟩⟩
      · change fits _ _ recPure
        simp [fits,recPure]
      · exact fun l hl => (start.input l hl).trans (congrFun mem l).symm
      · exact fun l hl => (start.output l hl).trans (congrFun mem l).symm

private theorem Path.check (path : Path P t R M N H s U) (sub : ∀ l, U l → W l)
    (free : ∀ l, W l → ¬R l) (V : Loc → Prop) (old : ∀ l, V l → W l) :
    ∃ k, ∀ x, Check t R V M N (· = s) x →
      (rule P (· = t) 0 R W).Bounded (Check t R (fun l => V l ∨ U l) M N H) k x := by
  classical
  induction path generalizing V with
  | done finish =>
    refine ⟨0,fun x hx => .done fun y hy => ?_⟩
    have now := hx.stable (P := P) old hy
    simp only [blank,or_false]
    exact ⟨now.lane.symm ▸ finish,now.input,now.output⟩
  | @segment s z U W' lane _ ih =>
    have uv : ∀ l, U l → W l := fun l h => sub _ (.inl h)
    have uw : ∀ l, W' l → W l := fun l h => sub _ (.inr h)
    obtain ⟨k,hk⟩ := regular lane uv old free
    obtain ⟨j,hj⟩ := ih uw (fun l => V l ∨ U l) (fun l => Or.rec (old l) (uv l))
    refine ⟨j+k,fun x hx => ?_⟩
    have h := (hk x hx).chain hj fun y => Agreement.refl y
    simpa only [or_assoc] using h
  | @choose s d n Q U act _ ih =>
    have each : ∀ y : Fin n, ∃ k, Q y.val →
        ∀ x, Check t R V M N (· = (s.set d y.val).adv) x →
          (rule P (· = t) 0 R W).Bounded (Check t R (fun l => V l ∨ U l) M N H) k x := by
      intro y
      by_cases h : Q y.val
      · obtain ⟨k,hk⟩ := ih y.val h sub V old
        exact ⟨k,fun _ => hk⟩
      · exact ⟨0,fun h' => absurd h' h⟩
    choose budget later using each
    refine ⟨Finset.univ.sup budget+1,issue act old fun y hy x hx => ?_⟩
    exact (later ⟨y,act.small _ hy⟩ hy x hx).grow
      (Finset.le_sup (s := Finset.univ) (f := budget) (Finset.mem_univ _))

/-- Under any schedule the lane reaches its postcondition within a finite
budget, for every admitted choice of its local instructions. -/
theorem Path.sound (h : Path P t R M N H s W) (free : ∀ l, W l → ¬R l) :
    ∃ k, ∀ x : State T, x.thread t = s → (∀ l, R l → M l = x.mem l) →
      (rule P (· = t) 0 R W).Bounded
        (fun y => H (y.thread t) ∧ ∀ l, W l → y.mem l = N l) k x := by
  obtain ⟨k,hk⟩ := h.check (fun _ => id) free blank (fun _ e => e.elim)
  refine ⟨k,fun x hs hm => (hk x ⟨hs,hm,fun _ e => e.elim⟩).map fun y hy => ?_⟩
  exact ⟨hy.lane,fun l hl => (hy.output l (.inr hl)).symm⟩

end PtxSym.Block.Choice
