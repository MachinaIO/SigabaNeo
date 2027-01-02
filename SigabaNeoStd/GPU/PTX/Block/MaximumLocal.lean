import SigabaNeoStd.GPU.PTX.Block.MaximumGrid
import SigabaNeoStd.GPU.PTX.Block.Cuts

/-! # Ordinary writes interleaved with updates of a shared maximum

A lane may read its own earlier writes. The old word returned by an
atomic instruction is universally quantified. The private memory image
on either side of an atomic instruction is unchanged. -/

namespace PtxSym.Block.Maximum

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Scalar

variable {T : Type} {P : Machine T} {t : T} {s z : Thread} {α : Type} [SemilatticeSup α] [OrderBot α] {w : Target α}
  {R W : Loc → Prop} {M N L : Mem} {a b v cap : α} {H J : Thread → Prop}

inductive Local (P : Machine T) (t : T) (w : Target α) (R W : Loc → Prop)
    (N : Mem) (H : Thread → Prop) : Mem → Thread → α → Prop
  | done {s : Thread} (finish : H s) : Local P t w R W N H N s ⊥
  | step {s z : Thread} {M L : Mem} {v : α}
      (go : Segment P t R W M s L z) (rest : Local P t w R W N H L z v) :
      Local P t w R W N H M s v
  | atom (p : Field w) {s : Thread} {M : Mem} {dest : Reg} {ptr src : Src Reg} {sp : Win} {i a : ℕ} {v : α}
      (ok : s.fault = false)
      (pc : (P.env t).code[s.pc]? = some (none,p.word.instr dest ptr src sp))
      (hp : s.val (P.env t) ptr = some i) (hs : s.val (P.env t) src = some a)
      (hv : a < 2^(8*p.word.n))
      (addr : (P.env t).bytes sp p.word.n p.word.n i = some p.word.locs)
      (rest : ∀ old : Fin (2^(8*p.word.n)), Local P t w R W N H M (s.set dest old.val).adv v) :
      Local P t w R W N H M s (p.value a ⊔ v)

theorem Local.bind (h : Local P t w R W L H M s a)
    (rest : ∀ z, H z → Local P t w R W N J L z b) :
    Local P t w R W N J M s (a ⊔ b) := by
  induction h with
  | done finish => simpa only [bot_sup_eq] using rest _ finish
  | step go _ ih => exact .step go ih
  | atom p ok pc hp hs hv addr _ ih =>
    rw [sup_assoc]
    exact .atom p ok pc hp hs hv addr ih

omit [OrderBot α] in
private theorem regularStep (h : Segment P t R W M s L z)
    (apart : ∀ l, w.owns l → ¬R l) (own : ∀ l, W l → R l) (cap b : α) :
    ∃ k, ∀ x, Check t w R blank M N (· = s) b cap x →
      (task P t w R W cap).Bounded (Check t w R blank L N (· = z) b cap) k x := by
  obtain ⟨U,⟨k,hk⟩,sub,frame⟩ := h
  have sep : ∀ l, W l → ¬w.owns l := fun l hw hm => apart l hm (own l hw)
  let K (x : State T) := (∀ l, R l → ¬U l → M l = x.mem l) ∧
    ∃ a, w.Has x.mem a ∧ b ≤ a ∧ a ≤ cap
  refine ⟨k,fun x hx => ?_⟩
  have start : Agreement (· = t) R ⟨fun _ => s,M⟩ x :=
    ⟨by rintro _ rfl; exact hx.lane.symm,hx.input⟩
  have first : K x := ⟨fun l hr _ => hx.input l hr,hx.value⟩
  refine (plain (cap:=cap) (hk x start) sub sep first ?_ ?_).map ?_
  · rintro x y eq ⟨f,a,ha,lo,hi⟩
    obtain ⟨u,hu,up,lim⟩ := eq.2 a ha hi
    exact ⟨fun l hr hn => (f l hr hn).trans (eq.1.bytes _ (.inl hr)),u,hu,lo.trans up,lim⟩
  · rintro x e y he ⟨f,a,ha,lo,hi⟩
    exact ⟨fun l hr hn => (f l hr hn).trans (he.1.bytes _ hn),
      a,w.same ha (fun l hl => he.1.bytes _ (fun h => sep _ (sub l h) hl)),lo,hi⟩
  · rintro y ⟨agree,f,word⟩
    refine ⟨(agree.threads t rfl).symm,fun l hr => ?_,fun _ h => h.elim,word⟩
    by_cases hu : U l
    · exact agree.bytes _ hu
    · exact (frame _ hu).symm.trans (f _ hr hu)

theorem Local.sound (h : Local P t w R W N H M s v)
    (apart : ∀ l, w.owns l → ¬R l) (own : ∀ l, W l → R l) (le : v ≤ cap) (b : α) :
    ∃ k, ∀ x, Check t w R blank M N (· = s) b cap x →
      (task P t w R W cap).Bounded (Check t w R blank N N H (b ⊔ v) cap) k x := by
  have none : ∀ l, blank l → W l := fun _ a => a.elim
  induction h generalizing b with
  | done finish =>
    refine ⟨0,fun x hx => .done fun y hy => ?_⟩
    have now := hx.stable (P:=P) none hy
    rw [sup_bot_eq]
    exact ⟨now.lane.symm ▸ finish,now.input,now.output,now.value⟩
  | step go _ ih =>
    obtain ⟨k,hk⟩ := regularStep (N:=N) go apart own cap b
    obtain ⟨j,hj⟩ := ih le b
    exact ⟨j+k,fun x hx => (hk x hx).chain hj fun y => ⟨.refl _,Target.Grows.same fun _ _ => rfl⟩⟩
  | @atom p s m dest ptr src sp i a v ok pc hp hs hv addr _ ih =>
    have sep : ∀ l, W l → ¬w.owns l := fun l hw hm => apart l hm (own l hw)
    choose budget later using fun old => ih old ((le_sup_right (a:=p.value a) (b:=v)).trans le) (b ⊔ p.value a)
    refine ⟨Finset.univ.sup budget+1,?_⟩
    rw [← sup_assoc]
    exact issue p ok pc hp hs hv addr ((le_sup_left (a:=p.value a) (b:=v)).trans le) none apart sep fun old x hx =>
      (later old x hx).grow (Finset.le_sup (s:=Finset.univ) (f:=budget) (Finset.mem_univ _))

theorem Local.run {x : State T} {result : T → α}
    (h : Local P t w R W N (halt P t) x.mem (x.thread t) (result t))
    (apart : ∀ l, w.owns l → ¬R l) (own : ∀ l, W l → R l) (le : result t ≤ cap)
    (post : ∀ l, W l → L l = N l) :
    Run P (· = t) 0 w cap result R W x L := by
  obtain ⟨k,hk⟩ := h.sound apart own le ⊥
  refine ⟨k,?_⟩
  rintro u eq ⟨a,ha,hi⟩
  refine (hk u ⟨(eq.threads _ rfl).symm,eq.bytes,fun _ a => a.elim,
    a,ha,bot_le,hi⟩).map ?_
  intro z hz
  refine ⟨by rintro _ rfl; exact hz.lane,?_,fun l hl => ((post l hl).trans (hz.input _ (own _ hl))).symm⟩
  rintro _ rfl
  simpa only [bot_sup_eq] using hz.value

end PtxSym.Block.Maximum
