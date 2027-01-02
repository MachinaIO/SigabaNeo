import SigabaNeoStd.Lattices.GPU.Runtime.Addresses
import SigabaNeoStd.Lattices.GPU.Runtime.Correction

namespace SigabaNeo.Lattices.GPU.Runtime
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

/-! A grid-stride loop with a conditional back edge and an optional
unconditional branch to the return instruction. The register list is
precisely the loop-carried part of the invariant. -/

structure Cycle where
  first : ℕ
  last : ℕ
  guard : ℕ
  pred : ℕ
  regs : ℕ → Bindings

namespace Cycle
variable {a : ℕ} {p : Invocation a} {P : Machine p.Id} {L : PtxHeapLayout a 1}
  {C : List PInstr} {t : p.Id} {R W : Loc → Prop} {M : Mem}
  {f v dst : ℕ → ℕ} {i : ℕ} {c : Cycle}

def body (c : Cycle) (i : ℕ) := point c.first (c.regs i)

def head (c : Cycle) (p : Invocation a) (i : ℕ) :=
  if i < p.work then c.body i else point c.last []

def test (c : Cycle) (p : Invocation a) (i : ℕ) :=
  point c.guard ((c.pred,IntOp.ltU 64 i p.work)::c.regs i)

structure Valid (c : Cycle) (p : Invocation a) (C : List PInstr) : Prop where
  stop : C[c.last]? = some (none,.exit)
  jump : C[c.guard]? = some (some (c.pred,true),.bra c.first)
  leave : c.guard+1 = c.last ∨ C[c.guard+1]? = some (none,.bra c.last)
  kept : ∀ i, Scalar.holds {c.test p i with pc := c.first} (c.regs i)

theorem back (valid : c.Valid p C) (code : (P.env t).code = C)
    (bound : p.work < 2^62) (hi : i < 2^64) :
    Through P t R W M (c.test p i) M (c.head p i) := by
  have cmp : Guard.eval (P.env t) (c.test p i) (some (c.pred,true)) =
      some (decide (i < p.work)) := by
    simp only [Guard.eval,test,point,TState.val,readReg,ite_true,Option.map_some]
    exact congrArg some (IntOp.lt_branch hi (by omega))
  rw [head]
  split
  · rename_i yes
    refine through (path:=.branch true .stop) code ?_
    change (match C[c.guard]? with
      | some (g,.bra dst) => g.eval (P.env t) (c.test p i) = some true ∧
        M = M ∧ dst = c.first ∧ Scalar.holds {c.test p i with pc := dst} (c.regs i)
      | _ => False)
    rw [valid.jump]
    exact ⟨cmp.trans (congrArg some (decide_eq_true yes)),rfl,rfl,valid.kept i⟩
  · rename_i no
    rw [decide_eq_false no] at cmp
    rcases valid.leave with endAt|extra
    · refine through (path:=.branch false .stop) code ?_
      simp only [follow,show (c.test p i).pc = c.guard from rfl,valid.jump]
      exact ⟨cmp,trivial,endAt,True.intro⟩
    · refine through (path:=.branch false (.branch true .stop)) code ?_
      simp only [follow,show (c.test p i).pc = c.guard from rfl,valid.jump,
        show (Scalar.jump (c.test p i) false c.first).pc = c.guard+1 from rfl,extra]
      exact ⟨cmp,rfl,trivial,rfl,True.intro⟩

/-- One store per job. The destination may be a permutation of the input
indices. Only the low bytes of a stored value are observable. -/
theorem map (d : Device p P L C) (free : independent C) (valid : c.Valid p C)
    (pos : 0 < p.work) (bound : p.work < 2^62)
    (dest : ∀ i < p.work, dst i < p.count)
    (inj : ∀ {i j}, i < p.work → j < p.work → dst i = dst j → i = j)
    (sur : ∀ j < p.count, ∃ i < p.work, dst i = j)
    (val : ∀ i < p.work, v i % 2^(8*p.width) = (p.output f).get (dst i))
    (boot : ∀ t R W, Accesses P.init P.init R →
      Through P t R W P.init (p.start t) P.init (c.head p (p.index t)))
    (run : ∀ t i, i < p.work → ∀ M R W, Accesses P.init M R →
      (∀ l, bytes 6 (p.width*dst i) p.width l → W l) →
      Through P t R W M (c.body i) (Word.put M 6 (p.width*dst i) p.width (v i))
        (c.test p (DoubleWord.plus i p.step))) :
    Executes P p.call.outputBytes 0 (fun _ => (p.output f).encode) := by
  let g := Jobs.permute (p:=p) dst inj sur
  refine Jobs.grid (g:=g) d free pos (.inl rfl) (fun t => ?_)
  refine Jobs.loop (head:=c.head p) d pos valid.stop
    (boot t _ _ (g.initialAccess _ _)) (fun i hi => ite_eq_right (Nat.not_lt_of_le hi)) ?_
  intro i hi
  refine Jobs.single hi (dest i hi.1) rfl (val i hi.1) ?_
  intro M r own
  have path := run t i hi.1 M _ _ r own
  rw [Regs.succ hi.1 bound] at path
  rw [head,ite_eq_left hi.1]
  have b := hi.1
  have := p.step_lt
  exact path.chain (back valid (d.code t) bound (by omega))

theorem linear (d : Device p P L C) (free : independent C) (valid : c.Valid p C)
    (pos : 0 < p.work) (bound : p.work < 2^62) (same : p.work = p.count)
    (val : ∀ i < p.work, v i = f i)
    (boot : ∀ t R W, Accesses P.init P.init R →
      Through P t R W P.init (p.start t) P.init (c.head p (p.index t)))
    (run : ∀ t i, i < p.work → ∀ M R W, Accesses P.init M R →
      (∀ l, bytes 6 (p.width*i) p.width l → W l) →
      Through P t R W M (c.body i) (Word.put M 6 (p.width*i) p.width (v i))
        (c.test p (DoubleWord.plus i p.step))) :
    Executes P p.call.outputBytes 0 (fun _ => (p.output f).encode) :=
  map (v:=v) (dst:=id) d free valid pos bound (fun _ h => h.trans_eq same)
    (fun _ _ => id) (fun j hj => ⟨j,same.symm ▸ hj,rfl⟩)
    (fun i hi => by rw [val i hi];rfl) boot run

end Cycle

namespace Regs
open DoubleWord
local notation "B" => (2^64 : ℕ)

variable {a : ℕ} {p : Invocation a} {s : Shape} {t : p.Id} {x y j : ℕ}
  {e : Env Reg Loc} {L : PtxHeapLayout a 1} {M : Mem} {R : Loc → Prop}
  {args : List ℕ}

def argAddr (param limbs j : ℕ) := offset (plus param (low limbs 24)) (72+8*j)

theorem argAddr_eq (param limbs j : ℕ) :
    argAddr param limbs j = offset param (8*(9+3*limbs+j)) := by
  simp only [argAddr,offset_eq,plus_eq,low_eq,base,Nat.mod_add_mod,Nat.add_mod_mod]
  congr 1; ring

theorem Source.fixed (u : Source p L e M R) (eq : p.params = s.params args)
    (v : args[j]? = some x) (lim : x < B) :
    Load e R M (.sp .global) 8 (argAddr L.paramsAddr s.limbs j) x :=
  move (u.arg eq v lim) (argAddr_eq ..)

theorem guard (t : p.Id) (size : y = p.work) (bound : p.work < 2^62) :
    IntOp.taken (IntOp.geU 64 (plus (IntOp.wide t.1 256) (IntOp.extend t.2)) y) =
      decide (p.work ≤ p.index t) := by
  rw [Regs.index,size,IntOp.geU_eq ((p.index_lt t).trans (p.step_lt.trans
    (by decide : 2^39 < B))) (by omega),IntOp.taken_bit]

theorem isFour (h : x < B) :
    IntOp.taken (AluOp.apply (.setp .eq 64 true) [x,4]) = decide (x=4) := by
  rw [Reduction.eq64 h (by decide),IntOp.taken_bit]

end Regs
end SigabaNeo.Lattices.GPU.Runtime
