import SigabaNeoStd.Lattices.GPU.Runtime.Traverse
import SigabaNeoStd.Lattices.GPU.Runtime.Transfers
import SigabaNeoStd.GPU.PTX.Block.Preserve

namespace SigabaNeo.Lattices.GPU.Runtime.Storage
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

/-! Jobs that consume one or more private scratch words and publish a
group of output words. Each iteration has its own footprint. Its through
proof supplies the frame, so the scratch need not be initialized. -/
variable {a : ℕ} {p : Invocation a} {P : Machine p.Id} {L : PtxHeapLayout a 1}
  {t : p.Id} {C : List PInstr} {R W : Loc → Prop} {s z : Thread} {A M N : Mem}
  {f owner : ℕ → ℕ} {temp : ℕ → ℕ → Prop} {i j n k x y : ℕ} {l : Loc}

def own (p : Invocation a) (owner : ℕ → ℕ) (temp : ℕ → ℕ → Prop) (i : ℕ) (l : Loc) :=
  (∃ k < p.count, owner k = i ∧ bytes 6 (p.width*k) p.width l) ∨
    (∃ k, temp i k ∧ bytes 3 (8*k) 8 l)

def access (W : Loc → Prop) (l : Loc) := ro 1 l ∨ W l

def jobs (bound : ∀ k < p.count, owner k < p.work)
    (safe : ∀ i, i < p.work → ∀ j, j < p.work → ∀ k, temp i k → temp j k → i = j) :
    Jobs p where
  owns := own p owner temp
  writable i h l u := by
    rcases u with out | ⟨_,_,_,_,rfl⟩
    · exact (Jobs.gather owner bound).writable i h l out
    · exact .inr (.inl ⟨_,rfl⟩)
  separate i hi j hj l u v := by
    rcases u with out|⟨k,hk,b⟩ <;> rcases v with out'|⟨m,hm,c⟩
    · exact (Jobs.gather owner bound).separate i hi j hj l out out'
    · obtain ⟨_,_,_,_,_,rfl⟩ := out
      obtain ⟨_,_,e⟩ := c;have := (Loc.heap.inj e).1;omega
    · obtain ⟨_,_,_,_,_,rfl⟩ := out'
      obtain ⟨_,_,e⟩ := b;have := (Loc.heap.inj e).1;omega
    · obtain rfl := bytes.unique b c
      exact safe i hi j hj k hk hm
  cover j hj := by
    obtain ⟨i,hi,u⟩ := (Jobs.gather owner bound).cover j hj
    exact ⟨i,hi,.inl u⟩

theorem frame (run : Through P t R W M s N z) (ok : s.fault = false) :
    ∀ l, ¬W l → M l = N l := by
  obtain ⟨_,g,_⟩ := run s (Live.refl ok)
  exact g.frame

theorem fresh (run : Through P t R (own p owner temp i) M s N z) (ok : s.fault = false)
    (r : Accesses A M R) : Accesses A N R := by
  refine ⟨r.reads,fun l hl => (r.eq l hl).trans (frame run ok l ?_)⟩
  rintro (⟨_,_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩) <;> cases hl

theorem within {g : Jobs p} (hi : Jobs.Active t i)
    (run : Through P t (access (g.owns i)) (g.owns i) M s N z) :
    Through P t (g.read t) (g.write t) M s N z := by
  intro f live
  obtain ⟨b,⟨U,h,sub,free⟩,done⟩ := run f live
  exact ⟨b,⟨U,Spec.inputs h (fun _ u => u.imp id (fun w => ⟨i,hi,w⟩)),
    fun _ u => ⟨i,hi,sub _ u⟩,free⟩,done⟩

def Outputs (p : Invocation a) (owner f : ℕ → ℕ) (i : ℕ) (N : Mem) :=
  ∀ k < p.count, owner k = i → Word.At N 6 (p.width*k) p.width ((p.output f).get k)

theorem complete {c : Cycle} (d : Device p P L C) (free : independent C)
    (valid : c.Valid p C) (pos : 0 < p.work) (limit : p.work < 2^62)
    (bound : ∀ k < p.count, owner k < p.work)
    (safe : ∀ i, i < p.work → ∀ j, j < p.work → ∀ k, temp i k → temp j k → i = j)
    (boot : ∀ t R W, Accesses P.init P.init R →
      Through P t R W P.init (p.start t) P.init (c.head p (p.index t)))
    (body : ∀ t i, i < p.work → ∀ M, Accesses P.init M (access (own p owner temp i)) →
      ∃ N, Through P t (access (own p owner temp i)) (own p owner temp i) M
        (c.body i) N (c.test p (DoubleWord.plus i p.step)) ∧ Outputs p owner f i N) :
    Executes P p.call.outputBytes 0 (fun _ => (p.output f).encode) := by
  let g := jobs bound safe
  refine Jobs.grid (g:=g) d free pos (.inl rfl) (fun t => ?_)
  refine Jobs.loop (head:=c.head p) d pos valid.stop
    (boot t _ _ (g.initialAccess _ _)) (fun _ h => ite_eq_right (Nat.not_lt_of_le h)) ?_
  intro i hi M r done
  obtain ⟨N,run,out⟩ := body t i hi.1 M ⟨fun _ => Or.inl,r.eq⟩
  have keep := frame run rfl
  have updated : Accesses P.init N (g.read t) :=
    ⟨r.reads,(fresh run rfl (A:=P.init) ⟨fun _ => Or.inl,r.eq⟩).eq⟩
  refine ⟨N,?_,updated,g.advance hi done ?_ keep⟩
  · rw [Regs.succ hi.1 limit] at run
    rw [Cycle.head,ite_eq_left hi.1]
    have := p.step_lt
    have := hi.1
    exact (within (g:=g) hi run).chain (Cycle.back valid (d.code t) limit (by omega))
  · rintro l (⟨k,hk,eq,b,hb,rfl⟩|⟨_,_,b,hb,rfl⟩) changed
    · rw [(out k hk eq).2 b hb,← Buffer.byte (v:=p.output f) hk hb]
      rfl
    · rcases changed with ⟨_,_,e⟩|⟨_,_,_,e⟩ <;> have := (Loc.heap.inj e).1 <;> omega

end SigabaNeo.Lattices.GPU.Runtime.Storage
