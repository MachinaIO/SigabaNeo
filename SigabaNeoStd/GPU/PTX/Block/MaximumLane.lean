import SigabaNeoStd.GPU.PTX.Block.MaximumTask

/-!
# Soundness of a lane with atomic updates

After any segment the private writes persist, the common word has at
least the observed maximum, and the remaining code has a finite budget.
-/

namespace PtxSym.Block.Maximum
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {T : Type} {P : Machine T} {t : T} {s z : Thread} {w : Word}
  {R W U V : Loc → Prop} {M N : Mem} {a b i k v cap : ℕ} {H J : Thread → Prop}

theorem issue {α : Type} [SemilatticeSup α] {w : Target α} {b cap : α} (p : Field w)
    {F : State T → Prop} {dest : Reg} {ptr src : Src Reg} {sp : Win}
    (ok : s.fault = false) (pc : (P.env t).code[s.pc]? = some (none,p.word.instr dest ptr src sp))
    (hp : s.val (P.env t) ptr = some i) (hs : s.val (P.env t) src = some a)
    (hv : a < 2^(8*p.word.n)) (addr : (P.env t).bytes sp p.word.n p.word.n i = some p.word.locs)
    (le : p.value a ≤ cap) (sub : ∀ l, U l → W l)
    (free : ∀ l, w.owns l → ¬R l) (sep : ∀ l, W l → ¬w.owns l)
    (later : ∀ old : Fin (2^(8*p.word.n)), ∀ x,
      Check t w R U M N (· = (s.set dest old.val).adv) (b ⊔ p.value a) cap x →
      (task P t w R W cap).Bounded F k x)
    (x : State T) (hx : Check t w R U M N (· = s) b cap x) :
    (task P t w R W cap).Bounded F (k+1) x := by
  classical
  refine .step fun y hy => ?_
  have start := hx.stable (P := P) sub hy
  have ht : y.thread t = s := start.lane
  obtain ⟨v,hv₀,lo,hi⟩ := start.value
  obtain ⟨old,hold⟩ := p.read hv₀
  obtain ⟨valid,det⟩ := Word.execute ok pc hp hs hv addr hold
  constructor
  · let z : State T :=
      ⟨Function.update y.thread t (s.set dest old).adv,upd y.mem p.word.locs (max old a)⟩
    refine ⟨(t,.single (p.word.event a (.num old))),z,⟨rfl,le_rfl⟩,?_,?_,Word.transfer hold hv,?_⟩
    · intro sc
      cases sc <;> simp [reached,ht,pc,Word.instr]
    · simpa only [z,ht,Function.update_self] using valid
    · exact fun i h => Function.update_of_ne h _ _
  · rintro ⟨j,m⟩ z ⟨hj,hm⟩ hn
    change j = t at hj
    subst j
    cases m with
    | meet sc => cases sc <;> cases hm
    | single r =>
      obtain ⟨_,step,tr,other⟩ := hn
      rw [ht] at step
      obtain ⟨rfl,reg,mem⟩ := det _ _ _ step tr
      have same (l : Loc) (hl : ¬w.owns l) : y.mem l = z.mem l := by
        rw [mem,upd,ite_eq_right (show l ∉ p.word.locs from mt (p.inside l) hl)]
      have val : w.Has z.mem (v ⊔ p.value a) := mem.symm ▸ p.update hv₀ hold hv
      refine ⟨⟨⟨⟨fun i h => (other i h).symm,fun l h => same _ (fun hl => h (.inr hl))⟩,?_⟩,
        ?_⟩,later ⟨old,hold.1⟩ z ?_⟩
      · change fits _ _ (p.word.event a (.num old))
        simp only [fits,Word.event,List.mem_singleton,forall_eq,within]
        exact fun l hl => ⟨trivial,.inr (p.inside l hl)⟩
      · intro a' ha' _
        rw [w.only ha' hv₀]
        exact ⟨_,val,le_sup_left,sup_le hi le⟩
      · exact ⟨reg,fun l hl => (start.input l hl).trans (same _ fun e => free _ e hl),
          fun l hl => (start.output l hl).trans (same _ (sep _ (sub _ hl))),
          _,val,sup_le_sup_right lo _,sup_le hi le⟩

theorem Path.sound (path : Path P t w R M N H s U v) (sub : ∀ l, U l → W l)
    (free : ∀ l, W l → ¬R l) (sep : ∀ l, W l → ¬w.owns l)
    (apart : ∀ l, w.owns l → ¬R l) (cap : ℕ) (le : v ≤ cap)
    (V : Loc → Prop) (old : ∀ l, V l → W l) (b : ℕ) :
    ∃ k, ∀ x, Check t w R V M N (· = s) b cap x →
      (task P t w R W cap).Bounded
        (Check t w R (fun l => V l ∨ U l) M N H (max b v) cap) k x := by
  induction path generalizing V b with
  | done finish =>
    refine ⟨0,fun x hx => .done fun y hy => ?_⟩
    have now := hx.stable (P := P) old hy
    simp only [blank,or_false,Nat.max_zero]
    exact ⟨now.lane.symm ▸ finish,now.input,now.output,now.value⟩
  | @segment s z U W' v lane _ ih =>
    have uv : ∀ l, U l → W l := fun l h => sub _ (.inl h)
    have uw : ∀ l, W' l → W l := fun l h => sub _ (.inr h)
    obtain ⟨k,hk⟩ := regular (w:=w.target) lane uv old free sep cap b
    obtain ⟨j,hj⟩ := ih uw le (fun l => V l ∨ U l) (fun l => Or.rec (old l) (uv l)) b
    refine ⟨j+k,fun x hx => ?_⟩
    have h := (hk x hx).chain hj fun y => ⟨Agreement.refl _,Target.Grows.same fun _ _ => rfl⟩
    simpa only [or_assoc] using h
  | @update s dest ptr src sp i a v U ok pc hp hs hv addr _ ih =>
    have ha := le_trans (le_max_left a v) le
    have hv' := le_trans (le_max_right a v) le
    choose budget later using fun oldVal => ih oldVal sub hv' V old (max b a)
    let k := Finset.univ.sup budget
    refine ⟨k+1,?_⟩
    rw [← max_assoc]
    exact issue w.field ok pc hp hs hv addr ha old apart sep fun oldVal x hx =>
      (later oldVal x hx).grow (Finset.le_sup (s := Finset.univ) (f := budget) (Finset.mem_univ _))

end PtxSym.Block.Maximum
