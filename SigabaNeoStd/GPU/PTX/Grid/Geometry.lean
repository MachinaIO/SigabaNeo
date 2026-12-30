import SigabaNeoStd.GPU.PTX.Grid.Path
import SigabaNeoStd.GPU.PTX.Launch

namespace PtxSym.Grid
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T E : Type} {P : Prog T Nat Nat Loc Reg} {n : ℕ}

/-- One-dimensional x-fastest launches, as used by the ABI's elementwise kernels. -/
def config (blocks : UInt32) : PtxLaunchConfig := ⟨blocks, 1, 1, 256, 1, 1, 0, false⟩

def blocksFor (N : ℕ) := UInt32.ofNat ((N + 255) / 256)

def resize (ℓ : KLaunch) (blocks : UInt32) : KLaunch :=
  { ℓ with grid := (blocks.toNat, 1, 1), block := (256, 1, 1), cluster := (1, 1, 1) }

@[simp] theorem nctas_resize (ℓ : KLaunch) (b : UInt32) : (resize ℓ b).nctas = b.toNat := by
  simp [resize, KLaunch.nctas, Lachesis.PTX.vol]

@[simp] theorem threads_resize (ℓ : KLaunch) (b : UInt32) :
    (resize ℓ b).nthreads = 256 := by simp [KLaunch.nthreads, resize]

abbrev Threads (ℓ : KLaunch) := Fin ℓ.nctas × Fin ℓ.nthreads

def index {ℓ : KLaunch} (t : Threads ℓ) : ℕ := t.1.val * 256 + t.2.val

theorem index_injective {ℓ : KLaunch} {b : UInt32} :
    Function.Injective (index (ℓ := resize ℓ b)) := by
  rintro ⟨⟨c,hc⟩, ⟨t,ht⟩⟩ ⟨⟨c',hc'⟩, ⟨t',ht'⟩⟩ he
  change c * 256 + t = c' * 256 + t' at he
  rw [threads_resize] at ht ht'
  obtain rfl : c = c' := by omega
  obtain rfl : t = t' := by omega
  rfl

theorem index_cover (ℓ : KLaunch) {b : UInt32} {i : ℕ} (hi : i < b.toNat * 256) :
    ∃ t : Threads (resize ℓ b), index t = i := by
  refine ⟨(⟨i / 256, by rw [nctas_resize]; omega⟩, ⟨i % 256, by rw [threads_resize]; omega⟩), ?_⟩
  change i / 256 * 256 + i % 256 = i
  omega

private theorem locate_outside {V : Vars} (hp : ∀ v ∈ V.vars, v.space = .param)
    (c t : ℕ) (sp : Space) (hne : sp ≠ .param) (k a : ℕ) : V.locate c t sp k a = none := by
  have hf : V.vars.filter (·.space == sp) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    simp [hp v hv, Ne.symm hne]
  unfold Vars.locate
  rw [hf]
  rfl

private theorem locate_param {V : Vars} (hp : ∀ v ∈ V.vars, v.space = .param)
    (c t c' t' k a : ℕ) : V.locate c t .param k a = V.locate c' t' .param k a := by
  cases V with | mk vs =>
    change ∀ v ∈ vs, v.space = .param at hp
    unfold Vars.locate
    dsimp only
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      specialize ih (fun w h => hp w (List.mem_cons_of_mem v h))
      simp only [List.filter_cons, hp v List.mem_cons_self, beq_self_eq_true, ↓reduceIte,
        List.findSome?_cons, ih]

private theorem vars_eq {d : KDecoded} (he : d.ext = none) (dyn : ℕ) : d.vars dyn = d.V := by
  cases hv : d.V with | mk vs => simp [KDecoded.vars, he, hv]

private theorem checked (g : ℕ) (hg : 0 < g) :
    (Lachesis.PTX.checkLaunchDirectives [] ⟨(g,1,1), (256,1,1), some (1,1,1)⟩).toOption = some (1,1,1) := by
  simp [Lachesis.PTX.checkLaunchDirectives, hg.ne', Lachesis.PTX.vol]
  rw [Nat.mod_one]
  rfl

theorem admits_resize {ℓ : KLaunch} {b : UInt32} {d : KDecoded}
    (h : ℓ.Admits d) (hp : ∀ v ∈ d.V.vars, v.space = .param) (he : d.ext = none)
    (hd : d.dirs = []) (hpeer : d.peers = false)
    (hb : 0 < b.toNat) (hmax : b.toNat < 2^31) : (resize ℓ b).Admits d := by
  obtain ⟨_, _, ha, hbnd, hall, hdj, _, hm, hok, _, _⟩ := h
  refine ⟨⟨hmax, by simp [resize], by simp [resize]⟩, by simp [resize], ha, hbnd, hall, hdj, ?_, hm, hok, ?_, ?_⟩
  · intro A hA c t a _ _
    rw [vars_eq he]
    simp only [Vars.locateIn]
    split
    · exact locate_outside hp _ _ _ (by decide) _ _
    · split <;> exact locate_outside hp _ _ _ (by decide) _ _
  · rw [hd]; exact checked b.toNat hb
  · rw [hpeer]; rfl

/-- Memory facts do not depend on a thread's position. The instruction
stream and special register values always come from the resized launch. -/
private theorem same_elems {d : KDecoded} (hp : ∀ v ∈ d.V.vars, v.space = .param)
    (he : d.ext = none) (ℓ : KLaunch) (b : UInt32) (c t c' t' : ℕ)
    {s : Space} (hs : s = .param ∨ s = .global) :
    ((resize ℓ b).env d c t).elems (.sp s) = (ℓ.env d c' t').elems (.sp s) := by
  have hloc : ((resize ℓ b).env d c t).locate (.sp s) = (ℓ.env d c' t').locate (.sp s) := by
    funext w a
    change (resize ℓ b).locate d c t (.sp s) w a = ℓ.locate d c' t' (.sp s) w a
    rcases hs with rfl | rfl
    · simp only [KLaunch.locate, Vars.locateIn, vars_eq he]
      exact locate_param hp _ _ _ _ _ _
    · simp only [KLaunch.locate, Vars.locateIn, vars_eq he, locate_outside hp _ _ .global (by decide)]
      rfl
  funext k m a
  unfold Env.elems
  rw [hloc]

structure Context {U : Type} [Inhabited U] (Q : Prog U Nat Nat Loc Reg) (WL : Loc → Prop)
    (C : List PInstr) (N : ℕ) (params : List UInt64) {a : ℕ} (M : Fin a → ℕ)
    (ins : Fin a → ByteArray) (pA iD oD : UInt64) (inA : Fin a → UInt64) (outA sA : UInt64) : Prop
    extends Ctx Q WL C N params M ins pA iD oD inA outA where
  p5 : RdP Q WL (UInt64.ofNat 1572864) sA
  status : (Q.env default).elems (.sp .global) 4 1 sA.toNat =
    some [(List.range 4).map fun j => .heap 5 j]
  statusWrites : ∀ j < 4, WL (.heap 5 j)

theorem context_resize {d : KDecoded} (hp : ∀ v ∈ d.V.vars, v.space = .param) (he : d.ext = none)
    {ℓ : KLaunch} [Inhabited (Threads ℓ)] {b : UInt32} {WL : Loc → Prop}
    {C : List PInstr} {N : ℕ} {params : List UInt64} {a : ℕ} {M : Fin a → ℕ}
    {ins : Fin a → ByteArray} {pA iD oD : UInt64} {inA : Fin a → UInt64} {outA sA : UInt64}
    (h : Context (ℓ.prog d) WL C N params M ins pA iD oD inA outA sA)
    (t : Threads (resize ℓ b)) :
    Context (lane ((resize ℓ b).prog d) t) WL C N params M ins pA iD oD inA outA sA := by
  let Q := lane ((resize ℓ b).prog d) t
  let R := ℓ.prog d
  have pe : (Q.env default).elems (.sp .param) = (R.env default).elems (.sp .param) :=
    same_elems hp he ℓ b t.1 t.2 (default : Threads ℓ).1 (default : Threads ℓ).2 (.inl rfl)
  have ge : (Q.env default).elems (.sp .global) = (R.env default).elems (.sp .global) :=
    same_elems hp he ℓ b t.1 t.2 (default : Threads ℓ).1 (default : Threads ℓ).2 (.inr rfl)
  have rp : ∀ {x y}, RdP R WL x y → RdP Q WL x y := by
    rintro x y ⟨u, h1, h2, h3⟩
    exact ⟨u, by rw [pe]; exact h1, h2, h3⟩
  have rg : ∀ {w x y}, RdHeap w R WL x y → RdHeap w Q WL x y := by
    rintro w x y ⟨u, o, h1, h2, h3⟩
    exact ⟨u, o, by rw [ge]; exact h1, h2, h3⟩
  have wg : ∀ {x i}, WrG R WL x i → WrG Q WL x i := by
    rintro x i ⟨h1, h2⟩
    exact ⟨by rw [ge]; exact h1, h2⟩
  refine ⟨⟨h.code, rp h.p0, rp h.p1, rp h.p2, fun i hi => rg (h.prm i hi),
    fun i hi => rg (h.prm32 i hi),
    fun i => rg (h.inD i), rg h.outD, fun i j hj => rg (h.rd i j hj), fun i hi => wg (h.wr i hi)⟩,
    rp h.p5, ?_, h.statusWrites⟩
  rw [ge]; exact h.status

def entryRegs (blockSizeFirst : Bool) (c t : ℕ) : SymRegs :=
  if blockSizeFirst then [(0, 256), (1, UInt64.ofNat c), (2, UInt64.ofNat t)]
  else [(0, UInt64.ofNat c), (1, 256), (2, UInt64.ofNat t)]

abbrev initial := entryRegs false

def entryOrder (blockSizeFirst : Bool) : List Lachesis.PTX.SReg :=
  if blockSizeFirst then [.ntid .x, .ctaid .x, .tid .x]
  else [.ctaid .x, .ntid .x, .tid .x]

theorem starts {d : KDecoded} {rev : Bool} (hs : d.sregs = entryOrder rev)
    {ℓ : KLaunch} {b : UInt32} (t : Threads (resize ℓ b)) :
    Abs (((resize ℓ b).prog d).env t).start 0 (entryRegs rev t.1 t.2) := by
  have hc : t.1.val < b.toNat := lt_of_lt_of_eq t.1.isLt (nctas_resize ℓ b)
  have ht : t.2.val < 256 := lt_of_lt_of_eq t.2.isLt (threads_resize ℓ b)
  have hb : b.toNat < 2^32 := b.toNat_lt
  refine ⟨rfl, rfl, ?_⟩
  intro r v hv
  match r with
  | 0 | 1 =>
    all_goals
      cases rev
      all_goals
        first
        | have hv' : (256 : UInt64) = v := Option.some.inj hv
          subst v
          simp only [KLaunch.prog, KLaunch.env, threadEnv, Env.start, hs]; rfl
        | have hv' : UInt64.ofNat t.1.val = v := Option.some.inj hv
          subst v
          simp only [KLaunch.prog, KLaunch.env, threadEnv, Env.start, hs]
          change some (t.1.val % b.toNat) = some (UInt64.ofNat t.1.val).toNat
          rw [Nat.mod_eq_of_lt hc, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  | 2 =>
    have hv' : UInt64.ofNat t.2.val = v := by cases rev <;> exact Option.some.inj hv
    subst v
    simp only [KLaunch.prog, KLaunch.env, threadEnv, Env.start, hs]
    cases rev <;> change some (t.2.val % 256) = some (UInt64.ofNat t.2.val).toNat
    all_goals rw [Nat.mod_eq_of_lt ht, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  | _ + 3 => cases rev <;> cases hv

end PtxSym.Grid
