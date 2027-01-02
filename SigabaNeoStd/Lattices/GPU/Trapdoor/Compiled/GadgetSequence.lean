import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCycle
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRoot

/-! # Completing a coefficient after the runtime number of stages -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plan Octet

set_option maxRecDepth 57000
set_option maxHeartbeats 7800000

variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


namespace Plan
def returned (p : Plan) (k : ℕ) : Option (ℕ → ℕ) → ℕ → Thread
  | none => p.failed k
  | some _ => p.success k

def resultAt (p : Plan) (N : Mem) (k : ℕ) (out : Option (ℕ → ℕ)) :=
  ∀ v, out = some v → p.blockAt N k v

def Tail {p : Plan} {k : ℕ} (g : Goal p k) (M : Mem) (out : Option (ℕ → ℕ)) :=
  ∀ N, p.stable M N → p.resultAt N k out →
    Complete g N (Octet.At p (p.returned k out))

theorem Tail.carry {g : Goal p k} {out} (tail : Tail g M out) (keep : p.stable M N) :
    Tail g N out := fun L same => tail L (keep.trans same)

theorem Tail.failed {g : Goal p k} (tail : Tail g M none) :
    Complete g M (Octet.At p (p.failed k)) :=
  tail M (.refl _ _) (fun _ e => by contradiction)

theorem root {g : Goal p k} (access : Access g) (f : Source p g.heap tape M)
    (hk : k < p.s.n) (hx : x < 2^128) {v : ℕ → ℕ}
    (data : ∀ j < p.digits, Stage.written p p.digits j → p.valueAt M k j (v j))
    (tail : Tail g M (p.publish x v)) :
    Complete g M (Octet.At p (fun i => p.rootPoint k i x)) := by
  have test (t : p.Id) (i : ℕ) := rootGuard f t k i hx
  by_cases fit : p.fitsRoot x
  · simp only [publish,ite_eq_left fit] at tail test
    have column := finalColumn hk data x
    have done : Complete g (p.put M k 0 (x%2^64)) (Octet.At p (p.success k)) :=
      tail _ (.put _ _ _ _ _) fun z eq => (Option.some.inj eq) ▸ column
    have store : Complete g M (Octet.At p (fun i => p.rootStore k i x)) := by
      refine done.before (put_change (access.columns _ f.valid.digits.1) M _) ?_
      intro t s _ hs
      obtain ⟨z,l,hz⟩ := writeRoot f t hk x s hs
      exact ⟨z,l.read (fun _ e => e.elim),hz⟩
    exact store.read access.toAllows fun t => test t _
  · simp only [publish,ite_eq_right fit] at tail test
    exact tail.failed.read access.toAllows fun t => test t _

end Plan

namespace Stage

/-- A failure discards every preceding digit. The leader clears the whole
column on that path before the public proposal is added. -/
def run (tape : WordTape) : ℕ → Stage p → ℕ → (ℕ → ℕ) → Option (ℕ → ℕ)
  | 0,b,_,v => p.publish b.height v
  | n+1,b,pos,v =>
    match b.digit tape pos with
    | none => none
    | some d =>
      if b.allowed d.value then run tape n (b.next d.value) d.pos (b.save d.value v)
      else none

def location (b : Stage p) (pos i : ℕ) :=
  if b.i < p.digits then b.enter i pos else p.rootPoint b.row i b.height

theorem resume_eq (b : Stage p) (d : Digit) : b.resume d.value d.pos =
    (b.next d.value).location d.pos := by
  funext i
  rw [resume,location,next_i,next_row]

theorem execute {g : Goal p k} {v : ℕ → ℕ}
    (access : Access g) (f : Source p g.heap tape M) (row : b.row = k)
    (hk : k < p.s.n) (remaining : b.i+n = p.digits)
    (valid : b.i < p.digits → b.Valid) (hx : b.height < 2^128)
    (hp : pos < 2^38) (record : b.Recorded M v)
    (tail : Tail g M (run tape n b pos v)) :
    Complete g M (Octet.At p (b.location pos)) := by
  induction n generalizing b pos M v with
  | zero =>
    have endAt : b.i = p.digits := by omega
    have here : b.location pos = fun i => p.rootPoint k i b.height := by
      funext i;rw [location,endAt,ite_eq_right (lt_irrefl _),row]
    rw [here]
    refine Plan.root access f hk hx (v:=v) ?_ tail
    intro j hj w
    rw [← row]
    exact record _ hj (endAt.symm ▸ w)
  | succ n ih =>
    have lt : b.i < p.digits := by omega
    have h := valid lt
    have here : b.location pos = fun i => b.enter i pos := by
      funext i;exact ite_eq_left lt
    rw [here]
    subst k
    refine h.obtainDigit access.toAllows f hp ?_
    intro N eq
    have keep := stable.scratch eq
    have nt := tail.carry keep
    rw [run] at nt
    unfold outcome
    have hc (t : p.Id) : Screen.At .gadget (p.prog g.heap) t := rfl
    cases e : b.digit tape pos with
    | none =>
      simp only [e] at nt
      exact nt.failed.pure fun t => missing b (hc t) _
    | some d =>
      have bounds := h.digit_bounds e
      simp only [e] at nt
      by_cases ok : b.allowed d.value
      · rw [ite_eq_left ok] at nt
        refine h.advance access (f.update keep) (record.kept eq) bounds.1 ok ?_
        intro K same data
        rw [resume_eq]
        refine ih (f.update (keep.trans same)) (next_row b d.value) ?_ ?_
          (h.next_height d.value) bounds.2 data (nt.carry same)
        · rw [next_i];omega
        · intro more
          rw [next_i] at more
          exact h.next_stage more d.value
      · rw [ite_eq_right ok] at nt
        exact nt.failed.pure fun t => h.rejected (hc t) ok _

end Stage

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
