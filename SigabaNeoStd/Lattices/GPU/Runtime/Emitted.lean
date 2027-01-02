import SigabaNeoStd.Lattices.GPU.Runtime.Cycle

namespace SigabaNeo.Lattices.GPU.Runtime
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

/-! Multiple output words per job. The owner is recovered directly
from an output index. A single lane may emit these words in any order. -/
variable {a : ℕ} {p : Invocation a} {P : Machine p.Id} {L : PtxHeapLayout a 1}
  {C : List PInstr} {t : p.Id} {f : ℕ → ℕ} {i k : ℕ}
  {A M N : Mem} {R W : Loc → Prop} {S U : ℕ → Prop}

namespace Jobs

def gather (owner : ℕ → ℕ) (bound : ∀ k < p.count, owner k < p.work) : Jobs p where
  owns i l := ∃ k < p.count, owner k = i ∧ bytes 6 (p.width*k) p.width l
  writable _ _ _ h := by
    obtain ⟨_,_,_,_,_,rfl⟩ := h
    exact .inl ⟨_,rfl⟩
  separate i _ j _ l h g := by
    obtain ⟨k,_,rfl,h⟩ := h
    obtain ⟨k',_,rfl,g⟩ := g
    exact congrArg owner (bytes.unique h g)
  cover j hj := by
    have pos : 0 < p.width := by by_contra! h;simp [Nat.eq_zero_of_le_zero h] at hj
    have b : j/p.width < p.count := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm])
    exact ⟨_,bound _ b,_,b,rfl,j%p.width,Nat.mod_lt _ pos,by rw [Nat.div_add_mod]⟩

end Jobs

/-- The frame is local to one job. The set S describes how much of the
result has been published, independently of the register state. -/
structure Emitted (p : Invocation a) (f : ℕ → ℕ) (A M : Mem) (R own : Loc → Prop)
    (S : ℕ → Prop) (N : Mem) : Prop where
  access : Accesses A N R
  frame : ∀ l, ¬own l → M l = N l
  hit : ∀ k, S k → ∀ l, bytes 6 (p.width*k) p.width l → Jobs.Goal p f 0 l (N l)

namespace Emitted

variable {own : Loc → Prop}

theorem empty (r : Accesses A M R) (e : ∀ k, ¬ S k) :
    Emitted p f A M R own S M :=
  ⟨r,fun _ _ => rfl,fun k h => (e k h).elim⟩

theorem shrink (h : Emitted p f A M R own S N) (u : ∀ k, U k → S k) :
    Emitted p f A M R own U N :=
  ⟨h.access,h.frame,fun k s => h.hit k (u k s)⟩

theorem put {x : ℕ} (h : Emitted p f A M R own S N) (b : k < p.count)
    (allow : ∀ l, bytes 6 (p.width*k) p.width l → own l)
    (value : x%2^(8*p.width) = (p.output f).get k)
    (extend : ∀ j, U j → j = k ∨ S j) :
    Emitted p f A M R own U (Word.put N 6 (p.width*k) p.width x) := by
  refine ⟨h.access.put (k:=6) rfl _ _ _,?_,?_⟩
  · intro l outside
    exact (h.frame l outside).trans (Word.frame _ (fun a => outside (allow l a)))
  · intro j hj l y
    rcases extend j hj with rfl|old
    · exact Jobs.publish b value N _ y
    by_cases e : j = k
    · subst j;exact Jobs.publish b value N _ y
    rw [← Word.frame _ (fun w => e (bytes.unique y w))]
    exact h.hit j old _ y

end Emitted

namespace Cycle
variable {c : Cycle} {owner : ℕ → ℕ}

theorem gather (d : Device p P L C) (free : independent C) (valid : c.Valid p C)
    (pos : 0 < p.work) (limit : p.work < 2^62)
    (bound : ∀ k < p.count, owner k < p.work)
    (boot : ∀ t R W, Accesses P.init P.init R →
      Through P t R W P.init (p.start t) P.init (c.head p (p.index t)))
    (body : ∀ t i, i < p.work → ∀ M R W, Accesses P.init M R →
      (∀ l, (Jobs.gather owner bound).owns i l → W l) →
      ∃ N, Through P t R W M (c.body i) N (c.test p (DoubleWord.plus i p.step)) ∧
        Emitted p f P.init M R ((Jobs.gather owner bound).owns i)
          (fun k => k < p.count ∧ owner k = i) N) :
    Executes P p.call.outputBytes 0 (fun _ => (p.output f).encode) := by
  let g := Jobs.gather owner bound
  refine Jobs.grid (g:=g) d free pos (.inl rfl) (fun t => ?_)
  refine Jobs.loop (head:=c.head p) d pos valid.stop
    (boot t _ _ (g.initialAccess _ _)) (fun _ h => ite_eq_right (Nat.not_lt_of_le h)) ?_
  intro i hi M r done
  obtain ⟨N,run,out⟩ := body t i hi.1 M _ (g.write t) r (fun l w => ⟨i,hi,w⟩)
  refine ⟨N,?_,out.access,g.advance hi done ?_ out.frame⟩
  · rw [Regs.succ hi.1 limit] at run
    rw [head,ite_eq_left hi.1]
    have := p.step_lt
    have := hi.1
    exact run.chain (back valid (d.code t) limit (by omega))
  · rintro l ⟨k,hk,e,w⟩
    exact out.hit k ⟨hk,e⟩ l w

end Cycle
end SigabaNeo.Lattices.GPU.Runtime
