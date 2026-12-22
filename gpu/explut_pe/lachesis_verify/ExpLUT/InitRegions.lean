import ExpLUT.InitCertified

/-! Concrete layout translation. Only the four allocations actually
passed to the kernel need alignment, coverage and pairwise separation.
The permission checks and the destination-array room bound are derived. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify


def addBase (n : Nat) (d : PEArray) : PEArray := { d with base := n+d.base }

theorem shiftLimit (n : Nat) (d : PEArray) : (addBase n d).limit = n+d.limit := by
  simp [PEArray.limit,addBase,Nat.add_assoc]

theorem translate {a : Mode} {c : Context} (p : Dense.Layout) (st : Stage) (steps : Nat)
    (ha : c.a = a) :
    a.out p steps st = c.ranges.map (addBase (c.dest.base (a.task.args p))) := by
  subst a
  rcases c with ⟨⟨t,b⟩,i,x,y,g,k⟩
  cases t <;> cases b <;>
    simp [Mode.out,Mode.shape,Dense.targets,peArrays,denseArray,Dense.destination,Task.op,
      Context.ranges,Mode.n,Mode.L,Mode.rows,Mode.stride,Context.dest,Bank.base,Task.args,
      Dense.poly,Dense.ctInit,Dense.anchor,Dense.row,addBase,Nat.add_assoc,List.range_succ]

/-- PEArray.limit includes the unused suffix after the last ordinary
stride, even when the field starts inside the sampler input. This slack
is required for the arithmetic no-wrap test only. -/
def reserve (c : Context) :=
  c.span c.dest +
    if c.a.task = .key then 8*c.a.L + 128*c.a.L*(c.a.rows+3*c.a.L) else 0

theorem ranges_end (c : Context) : ∀ d ∈ c.ranges,
    d.limit ≤ reserve c ∧ d.limit-d.base ≤ c.span c.dest := by
  rcases c with ⟨⟨t,b⟩,i,x,y,g,k⟩
  cases t <;> cases b <;> simp [Context.ranges,Context.span,Context.dest,Mode.stride,
    Mode.n,Mode.L,Mode.rows,List.range_succ,PEArray.limit,reserve]

structure Spaces (c : Context) (p : Args) (h : Heap) : Prop where
  fits : p.fits
  align : ∀ b : Bank, b.base p % 8 = 0
  limit : ∀ b : Bank, b.base p + c.span b ≤ B
  separate : ∀ b d : Bank, b ≠ d →
    b.base p + (if b = c.dest then reserve c else c.span b) ≤ d.base p ∨
    d.base p + (if d = c.dest then reserve c else c.span d) ≤ b.base p
  spare : c.dest.base p + reserve c ≤ B
  covered : CoveredBytes h (c.dest.base p) (c.span c.dest)

variable {p : Dense.Layout} {st : Stage} {a : Mode} {steps i : Nat} {body : Code}
  {c : Context} {l : Lane}

theorem room (ha : c.a = a) (space : Spaces c (a.task.args p) p.heap) :
    Dense.Room p (a.shape steps) st a.task.op a.n := by
  refine ⟨?_,?_⟩
  · change ∀ d ∈ a.out p steps st, d.limit ≤ B
    rw [translate p st steps ha]
    intro d hd
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
    rw [shiftLimit]
    exact (Nat.add_le_add_left (ranges_end _ _ hr).1 _).trans space.spare
  cases ht : a.task <;> simp [Task.op]

theorem owns (ha : c.a = a) (idx : c.i = i) (hi : i < a.n)
    {b u} (own : c.owned b u) :
    (a.lane p steps st body i).writable (b.base (a.task.args p) + u) := by
  simp only [Context.owned,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,decide_eq_true_eq] at own
  obtain ⟨rfl,d,hd,valid,lo,up⟩ := own
  intro y lwr upr
  change Dense.ownsByte (a.out p steps st) a.n i y
  rw [translate p st steps ha]
  simp only [Dense.ownsByte,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq]
  refine ⟨hi,_,List.mem_map.mpr ⟨d,hd,rfl⟩,idx ▸ valid,?_,?_⟩
  all_goals simp only [addBase]; subst i;omega

theorem readOK (ha : c.a = a) (idx : c.i = i) (hi : i < a.n)
    (space : Spaces c (a.task.args p) p.heap) {b u}
    (valid : c.valid b u) (read : c.readable b u) :
    (a.lane p steps st body i).readable (b.base (a.task.args p) + u) := by
  intro y lwr upr
  change Dense.readsByte (a.out p steps st) a.n i y
  simp only [Dense.readsByte,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨hi,?_⟩
  by_cases own : c.owned b u
  · exact Or.inl (owns (p := p) (st := st) (steps := steps) (body := body) ha idx hi own y lwr upr)
  right
  rw [translate p st steps ha]
  intro d hd
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
  apply decide_eq_true
  rw [shiftLimit]
  have last := (ranges_end _ _ hr).1

  have h := (of_decide_eq_true valid).2
  by_cases same : b = c.dest
  · subst b
    simp only [Context.readable,bne_self_eq_false,own,
      Bool.false_or,List.all_eq_true,decide_eq_true_eq] at read
    have := read _ hr
    simp only [addBase]
    omega
  have sep := space.separate _ _ same
  rw [ite_eq_right same,ite_eq_left rfl] at sep
  simp only [addBase]
  unfold PEArray.limit at *
  omega

theorem region (hs : steps = 1 ∨ steps = 2) (hi : i < a.n)
    (space : Spaces (context a (a.task.args p) steps 0) (a.task.args p) p.heap) :
    Region (a.lane p steps st body i) (context a (a.task.args p) steps i) := by
  let c := context a (a.task.args p) steps i
  have space' : Spaces c (a.task.args p) p.heap :=
    ⟨space.fits,space.align,space.limit,space.separate,space.spare,space.covered⟩
  change Region _ c
  refine ⟨rfl,rfl,(ranks (p := a.task.args p) i hs).2.1,space.fits,?_,?_,?_,?_⟩
  · intro b u ok
    obtain ⟨al,lim⟩ := of_decide_eq_true ok
    change (b.base (a.task.args p)+u)%8 = 0 ∧ b.base (a.task.args p)+u+8 ≤ B
    exact ⟨by rw [Nat.add_mod,al,space.align],by have := space'.limit b;omega⟩
  · intro b u ok d v good eq
    change b.base (a.task.args p) + u = d.base (a.task.args p) + v at eq
    by_cases same : b = d
    · subst b; exact ⟨rfl,by omega⟩
    have sep := space'.separate _ _ same
    have more (t : Bank) : c.span t ≤ (if t = c.dest then reserve c else c.span t) := by
      split
      next h => subst t; exact Nat.le_add_right ..
      exact le_rfl
    have := more b
    have := more d
    have := (of_decide_eq_true ok).2
    have := (of_decide_eq_true good).2
    omega
  · intro b u ok read
    exact readOK rfl rfl hi space' ok read
  intro b u ok own
  refine ⟨owns rfl rfl hi own,?_⟩
  have he : b = c.dest := by simpa using (Bool.and_eq_true_iff.mp own).1
  subst b
  have := (of_decide_eq_true ok).2
  intro j hj
  rw [Nat.add_assoc]
  exact space'.covered (u+j) (by omega)

end Verify
end ExpLUT.InitPTX
