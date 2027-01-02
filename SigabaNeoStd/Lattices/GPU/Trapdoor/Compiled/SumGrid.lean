import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Blocks
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Launch
import SigabaNeoStd.GPU.PTX.Block.Registers
import SigabaNeoStd.GPU.PTX.Block.Scatter

/-!
# A complete reduction with read-only prefixes and disjoint leader stores

The result includes the actual bytes of all eight shared cells per block.
Memory outside those cells and the explicitly issued heap stores is unchanged.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

def array : Var := ⟨symbol,.shared,1024,128,16,[]⟩

theorem device {κ : Type} {op : κ} {args : List ℕ} {heap : List Alloc} {x y : ℕ} {d : KDecoded}
    (h : (d.vars 0).vars.filter (·.space == .shared) = [array]) :
    Device (n := x*y*1) (((Launch.grid1 op x args 256 y).native heap).prog d) d.body where
  geom := ⟨fun _ => rfl,fun _ => rfl⟩
  code _ := rfl
  window t := by
    let ℓ := (Launch.grid1 op x args 256 y).native heap
    change ℓ.clusters.rank t.1.val * Lachesis.PTX.ctaSharedWindow = 0
    rw [rank_zero _ rfl,Nat.zero_mul]
  table t := Shared.only (name := symbol) (c := t.1.val) (base := 1024) (size := 128)
    (ℓ := (Launch.grid1 op x args 256 y).native heap) (d := d) (t := t.2.val)
    h rfl (by decide)

variable {n o : ℕ} {P : Machine (CTA n)} {C : List PInstr} {p : Ports}
    {c : Fin n} {R : WriteSet} {M : Mem} {l : Loc}
    {edit : ℕ → List Word.Edit} {v : ℕ → ℕ → ℤ}

theorem installed_frame (out : ¬∃ c : Fin n, area c l) :
    install n v M l = M l := by
  cases l <;> try rfl
  case byte name home i =>
    rcases home with _ | ⟨c,_ | id⟩
    · rfl
    all_goals try rfl
    rw [install]
    split
    · rename_i h
      obtain ⟨rfl,hi,hc⟩ := h
      exfalso
      apply out
      refine ⟨⟨c,hc⟩,⟨i/16,by omega⟩,?_⟩
      by_cases low : i%16 < 8
      · left
        exact ⟨i%16,low,congrArg (sharedLoc symbol c) (by dsimp; omega)⟩
      · right
        exact ⟨i%16-8,by omega,congrArg (sharedLoc symbol c) (by dsimp; omega)⟩
    · rfl

def Out (edit : ℕ → List Word.Edit) (c : Fin n) := Word.touches (edit c)

structure Independent (P : Machine (CTA n)) (o : ℕ) (R : WriteSet)
    (edit : ℕ → List Word.Edit) : Prop where
  read : ∀ c l, area c l → ¬R l
  write : ∀ (c : Fin n) l, Out edit c l → ¬R l
  exclusive : ∀ (c d : Fin n) l, Out edit c l → Out edit d l → c = d
  allowed : ∀ (c : Fin n) l, Out edit c l → writable P o l
  space : ∀ c i, P.space (sharedLoc symbol c i) = .shared

theorem distinct_areas (c : Fin n) (d : ℕ) (l : Loc) (h : Out edit c l) : ¬area d l := by
  obtain ⟨e,_,_,_,rfl⟩ := h
  exact fun a => no_heap a rfl

def result (P : Machine (CTA n)) (v : ℕ → ℕ → ℤ) (edit : ℕ → List Word.Edit) :=
  Word.scatter (install n v P.init) n edit

theorem assemble (dev : Device P C) (free : Independent P o R edit)
    (rs : ℕ → SymRegs) (a : ∀ c, Scatter C p (rs c)) (b : ∀ c, Gather C p (rs c))
    (beginAt : ∀ t, Through P t R blank P.init (P.env t).start P.init
      (point p.input.pc (unpackRegs (regs p.early p.input t.2.val (v t.1 t.2.val) (rs t.1)))))
    (endAt : ∀ t : CTA n, ∀ s z, Abs s p.result.pc (regs p p.result t.2.val z (rs t.1)) →
      (t.2.val = 0 → z = Reduction.block (v t.1)) →
      let m := install n v P.init
      Retired P t (leader (fun l => R l ∨ Out edit t.1 l) t) (leader (Out edit t.1) t)
        m s (if t.2.val = 0 then Word.patch m (edit t.1) else m)) :
    Total P o (fun z => Ended P z ∧ z.mem = result P v edit) (initial P) := by
  let N := install n v P.init
  let W := fun _ : CTA n => blank
  have sep : Separate R W (Out edit) :=
    ⟨⟨fun _ _ h => h.elim,fun _ _ _ h => h.elim,free.read,fun _ _ _ _ h => h.elim⟩,
      free.write,free.exclusive,fun _ _ _ _ h => h.elim,distinct_areas⟩
  have same {c : Fin n} (l) (h : R l ∨ Out edit c l) : P.init l = N l := by
    refine (installed_frame ?_).symm
    exact fun ⟨d,hd⟩ => h.elim (free.read _ _ hd) (fun ho => distinct_areas c d _ ho hd)
  refine allBlocks sep ?_ ?_ ?_
  · intro c
    refine close dev (a c) (b c) sep ?_ (installed v P.init c)
      (S:=fun l => R l ∨ Out edit c l) ?_ (fun l h => ⟨h,same l h⟩) ?_
    · intro t ht
      obtain ⟨s,h,hs⟩ := beginAt t _ (.refl rfl)
      rw [← show t.1 = c from ht]
      refine ⟨s,?_,wire.mp hs⟩
      exact Spec.inputs ((h.toLane (fun _ h => h.elim)).toSpec rfl rfl
        (fun _ _ => rfl) (fun _ h => h.elim)) (fun _ => Or.inl)
    · intro t ht s z hs hz
      rw [← show t.1 = c from ht] at hs hz ⊢
      obtain ⟨u,run,stop⟩ := endAt t s z hs hz
      refine ⟨u,(run.toLane ?_).toSpec rfl rfl (fun _ _ => rfl) ?_,stop⟩
      · intro l hl
        obtain ⟨lead,hw⟩ := only_leader hl
        rw [leader,ite_eq_left lead]
        exact .inr hw
      · intro l hl
        obtain ⟨lead,hw⟩ := only_leader hl
        rw [ite_eq_left lead]
        exact Word.scatter_eq t.1.isLt fun j hj w =>
          congrArg Fin.val (free.exclusive t.1 ⟨j,hj⟩ _ hw w)
    · rintro l (⟨t,_,h⟩ | h)
      · exact h.elim
      · exact (Word.scatter_miss (fun i hi w => distinct_areas (edit:=edit) ⟨i,hi⟩ _ _ w h)).symm
  · rintro c l ((⟨t,_,h⟩ | ⟨w,h⟩) | h)
    · exact h.elim
    · obtain ⟨i,_,rfl⟩ := owns h
      exact free.space c i
    · exact free.allowed c l h
  · intro l out
    exact (Word.scatter_miss (fun i hi w => out ⟨⟨i,hi⟩,.inr w⟩)).trans
      (installed_frame fun ⟨c,h⟩ => out ⟨c,.inl (.inr h)⟩)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
