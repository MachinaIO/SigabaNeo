import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetEnter

/-! # Composing the entry, validation and positional phases -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Octet

set_option maxRecDepth 54000
set_option maxHeartbeats 6800000


namespace Plan
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}

def outcome (p : Plan) (tape : WordTape) (k x y flag : ℕ) :=
  if p.prime ≤ x then none else if flag = 0 then p.sample tape k x y else none

def finalSite (p : Plan) (k x : ℕ) (r : Option (ℕ → ℕ)) :=
  if p.prime ≤ x then (fun i => p.returnPoint k i 1 1) else p.returned k r

def Finish {p : Plan} {k : ℕ} (g : Goal p k) (M : Mem) (x : ℕ) (r : Option (ℕ → ℕ)) :=
  ∀ N, p.stable M N → p.resultAt N k r →
    Complete g N (Octet.At p (p.finalSite k x r))

variable {g : Goal p k} {flag : ℕ}

theorem proceed (access : Access g) (f : Source p g.heap tape (p.prog g.heap).init)
    (hk : k < p.s.n) (hx : x < 2^64)
    (ap : Word.At (p.prog g.heap).init 3 (p.s.ap+8*p.slot k) 8 y)
    (draw : Word.At (p.prog g.heap).init 3 p.s.drawStatus 4 flag)
    (tail : Finish g (p.prog g.heap).init x (p.outcome tape k x y flag)) :
    Complete g (p.prog g.heap).init (Octet.At p (fun i => p.target k i x)) := by
  by_cases bad : p.prime ≤ x
  · simp only [Finish,finalSite,outcome,ite_eq_left bad] at tail
    have done := tail _ (.refl _ _) (fun _ e => by contradiction)
    exact done.pure fun _ => invalid f.valid hx bad _
  simp only [Finish,finalSite,outcome,ite_eq_right bad] at tail
  have pass := lt_of_not_ge bad
  have via : Complete g (p.prog g.heap).init
      (Octet.At p (fun i => p.flagged k i x flag)) := by
    by_cases pos : flag = 0
    · subst flag
      rw [ite_eq_left rfl] at tail
      exact (sampleFrom access f hk pass ap tail).pure fun _ => isReady _
    rw [ite_eq_right pos] at tail
    exact (Tail.failed tail).pure fun _ => notReady pos draw.1 _
  exact via.read access.toAllows fun t => checkFlag f t hk pass draw _

theorem startAt (access : Access g) (f : Source p g.heap tape (p.prog g.heap).init)
    (hk : k < p.s.n)
    (target : Word.At (p.prog g.heap).init 8 (0+8*p.slot k) 8 x)
    (ap : Word.At (p.prog g.heap).init 3 (p.s.ap+8*p.slot k) 8 y)
    (draw : Word.At (p.prog g.heap).init 3 p.s.drawStatus 4 flag)
    (tail : Finish g (p.prog g.heap).init x (p.outcome tape k x y flag)) :
    Complete g (p.prog g.heap).init (fun t s => s = ((p.prog g.heap).env t).start) := by
  apply (proceed access f hk target.1 ap draw tail).plain
  intro t s ht e
  subst s
  let P := p.prog g.heap
  have l := boot (heap:=g.heap) (R:=p.common) (W:=blank) f.valid (u:=t) (k:=k) ht
    (fun _ v => .inl v) (arguments f.valid f.placed f.regions t)
  have next := fetchTarget (W:=blank) (u:=t) f ht hk target
  have safe : Live (P.env t).start (P.env t).start := Live.refl rfl
  obtain ⟨a,lp,live⟩ := l.receive safe P.init
  obtain ⟨z,lz,hz⟩ := next.receive live P.init
  have incl : ∀ l, p.common l → g.read t l := fun l h => access.read _ ht l (.inl h)
  exact ⟨z,(lp.read incl).before (lz.read incl),hz⟩

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
