import SigabaNeoStd.GPU.PTX.Block.ChoiceBarrier
import SigabaNeoStd.GPU.PTX.Block.ChoiceSequence

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Choice

/-! Lanes with approximate reciprocals that meet at a CTA barrier and then
finish with an ordinary phase. After the barrier each lane is deterministic,
and it may update its own record in place. -/

set_option maxHeartbeats 450000
set_option maxRecDepth 8192

/-- One CTA whose lanes choose among finitely many local states before a
common barrier, and then run to completion. A lane may read the bytes it
overwrites in the second phase. No other lane reads or writes them. -/
theorem Choice.cta {T : Type} [Fintype T] {P : Machine T} {g : T → Prop}
    {S R W U : Loc → Prop} {wr rd dst : T → Loc → Prop} {x : State T} {M N : Mem}
    {H : T → Thread → Prop} {C : List PInstr}
    (member : ∃ t, g t)
    (members : ∀ t, g t → ∀ u, part P .cta t u ↔ g u)
    (code : ∀ t, g t → (P.env t).code = C)
    (nw : noWarp C = true)
    (all : ∀ t, g t → Path P t S x.mem M (H t) (x.thread t) (wr t))
    (sub : ∀ l, S l → R l)
    (output : ∀ l, W l ↔ ∃ t, g t ∧ wr t l)
    (free : ∀ t, g t → ∀ l, wr t l → ¬S l)
    (unique : ∀ i j, g i → g j → ∀ l, wr i l → wr j l → i = j)
    (ready : ∀ t s, g t → H t s → s.fault = false ∧ reached (P.env t) s .cta)
    (start : ∀ l, R l → ¬W l → x.mem l = M l)
    (keep : ∀ l, W l → ¬U l → M l = N l)
    (tail : ∀ t, g t → ∀ s, H t s →
      ∃ z, Lane P t (rd t) M N (resume s) z (dst t) ∧ Maximum.halt P t z)
    (inputs : ∀ t, g t → ∀ l, rd t l → R l)
    (stores : ∀ l, U l ↔ ∃ t, g t ∧ dst t l)
    (apart : ∀ i j, g i → g j → ∀ l, dst i l → rd j l ∨ dst j l → i = j) :
    Choice.Run P g 2 R (fun l => W l ∨ U l) x N (Maximum.halt P) := by
  classical
  have same : ∀ t u, g t → g u → P.cta u = P.cta t :=
    fun t u ht hu => ((members t ht u).mpr hu).1
  obtain ⟨F,finite,within,head⟩ := Choice.prefix all sub output free unique
    (fun t s ht hs => .inr ⟨.cta,by decide,(ready t s ht hs).2⟩) code nw same
  refine head.then finite ?_ start keep
  intro v hv
  have post : ∀ t, g t → H t (v t) := fun t ht => within t _ ht (hv t ht)
  choose z lane halts using fun t (ht : g t) => tail t ht (v t) (post t ht)
  let y : State T := ⟨fun t => if ht : g t then z t ht else v t,N⟩
  have at' (t : T) (ht : g t) : y.thread t = z t ht := by simp only [y,ht,↓reduceDIte]
  have parts : Partition g R U (fun (i : {t // g t}) t => t = i.val)
      (fun i => rd i.val) (fun i => dst i.val) :=
    ⟨fun t => ⟨fun ht => ⟨⟨t,ht⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.property⟩,
     fun _ _ _ a b => Subtype.ext (a.symm.trans b),
     fun i => inputs _ i.property,
     fun l => (stores l).trans
       ⟨fun ⟨t,ht,hl⟩ => ⟨⟨t,ht⟩,hl⟩,fun ⟨i,hl⟩ => ⟨i.val,i.property,hl⟩⟩,
     fun i j l a b => Subtype.ext (apart _ _ i.property j.property l a b)⟩
  have local' : Spec P g 0 R U (advance ⟨v,M⟩) y :=
    Spec.parallel parts (fun i => (lane i.val i.property).toSpec rfl (at' _ i.property)
      (fun _ _ => rfl) (fun _ _ => rfl))
      (fun t ht => .inl ((at' t ht).symm ▸ (halts t ht).1))
  have sync : Spec P g 2 (fun _ => False) (fun _ => False) ⟨v,M⟩ (advance ⟨v,M⟩) :=
    barrier .cta (by decide) member members (by decide)
      (fun t ht => ready t _ ht (post t ht))
  have run := sync.phases (local'.cta code nw same) (fun _ _ _ => rfl)
    (fun _ h => h.elim) (fun _ h => h.elim)
  simp only [false_or] at run
  exact Run.ofSpec run (fun t ht => (at' t ht).symm ▸ halts t ht) (fun _ _ => rfl)

end PtxSym.Block
