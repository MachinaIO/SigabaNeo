import SigabaNeoStd.GPU.PTX.Block.MaximumGroup

/-!
# A final in-place loop after a maximum

A lane can overwrite the cells it read while publishing the final result.
Only the common word must stay disjoint. The maximum can return any prior
word, so the suffix budget is uniform over its full finite range.
-/

namespace PtxSym.Block.Maximum
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

variable {T : Type} {P : Machine T} {t : T} {s z : Thread} {w : Word}
  {R W : Loc → Prop} {M N : Mem} {cap : ℕ} {result : T → ℕ}

private theorem suffix (lane : Lane P t R M N s z W) (endAt : halt P t z)
    (sep : ∀ l, W l → ¬w.owns l) (result : T → ℕ) (cap : ℕ) :
    ∃ k, ∀ u, Check t w.target R blank M N (· = s) (result t) cap u →
      (task P t w.target R W cap).Bounded (Outcome P (· = t) w.target cap result W N) k u := by
  obtain ⟨k,hk⟩ := lane
  refine ⟨k,fun u h => ?_⟩
  have start : Agreement (· = t) R ⟨fun _ => s,M⟩ u :=
    ⟨by rintro _ rfl;exact h.lane.symm,h.input⟩
  let K (v : State T) := ∃ a, w.target.Has v.mem a ∧ result t ≤ a ∧ a ≤ cap
  have grow {x y : State T} (g : w.target.Grows cap x.mem y.mem) (a : K x) : K y := by
    obtain ⟨b,hb,lo,hi⟩ := a
    obtain ⟨c,hc,e,lt⟩ := g _ hb hi
    exact ⟨_,hc,lo.trans e,lt⟩
  apply (plain (K:=K) (cap:=cap) (w:=w.target) (hk u start) (fun _ => id) sep h.value
    (fun _ _ a => grow a.2)
    (fun _ _ _ a => grow (Target.Grows.same fun l hl =>
      a.1.bytes l (fun written => sep l written hl)))).map
  rintro v ⟨eq,b⟩
  exact ⟨by rintro _ rfl;exact eq.threads _ rfl ▸ endAt,
    by rintro _ rfl;exact b,fun l m => (eq.bytes l m).symm⟩

theorem Run.singleLane (lane : Lane P t R M N s z W) (endAt : halt P t z)
    (sep : ∀ l, W l → ¬w.owns l) (zero : result t = 0) :
    Run P (· = t) 0 w cap result R W ⟨fun _ => s,M⟩ N := by
  obtain ⟨k,hk⟩ := suffix lane endAt sep result cap
  refine ⟨k,?_⟩
  rintro u eq ⟨b,hb,hi⟩
  exact hk u ⟨(eq.threads _ rfl).symm,eq.bytes,fun _ a => a.elim,
    b,hb,zero.symm ▸ Nat.zero_le b,hi⟩

theorem Run.afterMax {a i : ℕ} {dest : Reg} {ptr src : Src Reg} {sp : Win}
    (pre : Lane P t R M M s z blank) (ok : z.fault = false)
    (pc : (P.env t).code[z.pc]? = some (none,w.instr dest ptr src sp))
    (hp : z.val (P.env t) ptr = some i) (hs : z.val (P.env t) src = some a)
    (hv : a < 2^(8*w.n)) (addr : (P.env t).bytes sp w.n w.n i = some w.locs)
    (sep : ∀ l, W l → ¬w.owns l) (free : ∀ l, w.owns l → ¬R l)
    (val : result t = a) (le : a ≤ cap)
    (post : ∀ old : Fin (2^(8*w.n)), ∃ y,
      Lane P t R M N (z.set dest old.val).adv y W ∧ halt P t y) :
    Run P (· = t) 0 w cap result R W ⟨fun _ => s,M⟩ N := by
  choose last tail finish using post
  choose budget run using fun old => suffix (tail old) (finish old) sep result cap
  let k := Finset.univ.sup budget
  obtain ⟨j,hj⟩ := pre
  refine ⟨k+1+j,?_⟩
  rintro u eq ⟨b,hb,hi⟩
  let K := Check t w.target R blank M N (fun _ => True) 0 cap
  have start : K u := ⟨trivial,eq.bytes,fun _ h => h.elim,b,hb,Nat.zero_le _,hi⟩
  have first := plain (cap:=cap) (w:=w.target) (K:=K) (hj _ eq)
    (fun _ h => h.elim) sep start
    (fun _ _ e h => h.stable (P:=P) (fun _ m => m.elim) e)
    (fun _ _ _ e h => ⟨trivial,fun l m => (h.input l m).trans
      (e.1.bytes l (fun v => v.elim)),fun _ m => m.elim,
      by
        obtain ⟨d,hd,lo,lim⟩ := h.value
        exact ⟨d,w.target.same hd (fun l _ => e.1.bytes l (fun v => v.elim)),lo,lim⟩⟩)
  refine first.chain ?_ (fun _ => ⟨.refl _,Target.Grows.same fun _ _ => rfl⟩)
  rintro x ⟨ez,now⟩
  refine issue (b:=0) (U:=blank) (M:=M) (N:=N) w.field ok pc hp hs hv addr le
    (fun _ m => m.elim) free sep ?_ x
    ⟨(ez.threads t rfl).symm,now.input,now.output,now.value⟩
  intro old v h
  have e : (0:ℕ) ⊔ w.field.value a = result t := (Nat.zero_max a).trans val.symm
  rw [e] at h
  exact (run old v h).grow (Finset.le_sup (s:=Finset.univ) (f:=budget) (Finset.mem_univ _))

end PtxSym.Block.Maximum
