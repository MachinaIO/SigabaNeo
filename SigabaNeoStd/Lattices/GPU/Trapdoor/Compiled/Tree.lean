import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ShuffleAdd

/-!
# Verifying both warp trees of the compiled block reductions

Register allocation varies across kernels. Each stage identifies the live
register pair at the start of one round. The kernel must supply all four
exchanges and the arithmetic itself. The terminal stage can drop the
upper word when only the low word is used by the caller.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Warp

structure Stage where
  pc : ℕ
  low : Reg
  high : Option Reg
  saved : Bank

def pair (pc lo hi : ℕ) (saved : Bank := []) : Stage := ⟨pc,lo,some hi,saved⟩

def constants (two endLane mask : Reg) : Bank :=
  [(two,const 2),(endLane,const 31),(mask,const 4294967295)]

def Stage.pack (s : Stage) (l h : Value) (ρ : Bank) : Bank :=
  (s.low,l) :: (match s.high with
    | none => s.saved ++ ρ
    | some r => (r,h) :: (s.saved ++ ρ))

def Stage.input (s : Stage) (x : ℕ → ℤ) (ρ : Bank) : Bank := s.pack (lower x) (upper x) ρ

def Stage.output (s : Stage) (d : ℕ) (x : ℕ → ℤ) (ρ : Bank) : Bank :=
  match s.high with
  | none => s.pack (compute (.add 64) [move d (lower x),lower x]) (const 0) ρ
  | some _ => s.pack (narrow (lowSum d x)) (narrow (highSum d x)) ρ

theorem Stage.output_eq (s : Stage) (d : ℕ) (x : ℕ → ℤ) (ρ : Bank) :
    s.output d x ρ = s.input (Reduction.next d x) ρ := by
  unfold output input
  split
  · rename_i hh
    simp [pack,hh,short_eq]
  · rw [lower_eq,upper_eq]

def outputs (σ ρ : Bank) := ρ.map fun p => Warp.find σ p.1

theorem live_of_eq (σ ρ : Bank) (h : outputs σ ρ = ρ.map (some ·.2)) : live σ ρ := by
  induction ρ with
  | nil => exact trivial
  | cons p ρ ih =>
    obtain ⟨d,v⟩ := p
    obtain ⟨h,h'⟩ := List.cons.inj h
    exact ⟨h,ih h'⟩

def Round (C : List PInstr) (ρ : Bank) (a b : Stage) (d : ℕ) : Prop :=
  a.pc + ((C.drop a.pc).take (b.pc - a.pc)).length = b.pc ∧
  ((C.drop a.pc).take (b.pc - a.pc)).any collective = true ∧
  ∀ x, Warp.check ((C.drop a.pc).take (b.pc - a.pc)) a.pc (a.input x ρ)
    (fun σ => outputs σ (b.output d x ρ) = (b.output d x ρ).map (some ·.2))

def Tree (C : List PInstr) (ρ : Bank) (b : Stage) : List Stage → Prop
  | [] => True
  | a::ss => Round C ρ a (ss.headD b) (2^ss.length) ∧ Tree C ρ b ss

/-- Check the instruction count, four full-warp masks and the complete live set. -/
scoped macro "ptx_tree_round" : term =>
  `(⟨rfl,rfl,fun _ => ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,rfl⟩⟩)

variable {T : Type} [Fintype T] {P : Machine T} {g : T → Prop} {z : State T}
    {C : List PInstr} {x : ℕ → ℤ} {ρ : Bank} {a b : Stage} {d : ℕ} {ss : List Stage}

theorem Round.apply (ok : Round C ρ a b d) (grp : Full P g)
    (code : ∀ t, g t → (P.env t).code = C)
    (h : Pending P g z a.pc (a.input x ρ)) :
    ∃ y, Segment P g z y ∧ Pending P g y b.pc (b.input (Reduction.next d x) ρ) := by
  obtain ⟨y,σ,seg,p,k⟩ := checked grp h (fun t ht j hj => by
    rw [code _ ht,List.getElem?_eq_getElem hj,List.getElem_take,List.getElem_drop]
    exact List.getElem?_eq_getElem _) (ok.2.2 x)
  rw [ok.1] at p
  rw [← Stage.output_eq]
  exact ⟨y,seg,p.sub (live_of_eq _ _ k)⟩

theorem Tree.apply (ok : Tree C ρ b ss) (grp : Full P g)
    (code : ∀ t, g t → (P.env t).code = C)
    (h : Pending P g z (ss.headD b).pc ((ss.headD b).input x ρ)) :
    ∃ y, Segment P g z y ∧ Pending P g y b.pc (b.input (Reduction.warp ss.length x) ρ) := by
  induction ss generalizing z x with
  | nil => exact ⟨z,Segment.refl _ _ _,h⟩
  | cons a ss ih =>
    rw [Tree] at ok
    obtain ⟨u,r,p⟩ := ok.1.apply grp code h
    obtain ⟨y,t,q⟩ := ih ok.2 p
    exact ⟨y,r.chain t,q⟩

/-- Leave the first local interval available for composition with preceding loads.
The trailing interval in `Pending` can similarly feed the following stores. -/
theorem Tree.pause (ok : Tree C ρ b (a::ss)) (grp : Full P g)
    (code : ∀ t, g t → (P.env t).code = C) (x : ℕ → ℤ) :
    ∃ q σ, Local P g a.pc (a.input x ρ) q σ ∧ MeetAt P g q σ ∧ ∀ z, Pending P g z q σ →
      ∃ y, Segment P g z y ∧ Pending P g y b.pc (b.input (Reduction.warp (ss.length+1) x) ρ) := by
  rw [Tree] at ok
  obtain ⟨q,σ,l,meet,run⟩ := Warp.pause grp (fun t ht j hj => by
    rw [code _ ht,List.getElem?_eq_getElem hj,List.getElem_take,List.getElem_drop]
    exact List.getElem?_eq_getElem _) ok.1.2.1 (ok.1.2.2 x)
  refine ⟨q,σ,l,meet,?_⟩
  intro z p
  obtain ⟨u,δ,seg,pu,k⟩ := run z p
  have cut := pu.sub (live_of_eq _ _ k)
  rw [ok.1.1,Stage.output_eq] at cut
  obtain ⟨y,t,h⟩ := ok.2.apply grp code cut
  exact ⟨y,seg.chain t,h⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
