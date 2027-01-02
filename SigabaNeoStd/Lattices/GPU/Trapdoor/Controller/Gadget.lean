import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.DrawArea
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Towers
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Gadget

/-! # The online gadget sampler across the ordered basis -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

variable {s : Shape} {u : Buffers} {B : Bank} {i j n z : ℕ} {t : Modulus}

def gadgetPlan (s : Shape) (u : Buffers) (t : Modulus) (i : ℕ) : Gadget.Plan :=
  ⟨s,u.addresses .sample,i,t⟩

def gadgetData (s : Shape) (B : Bank) : Gadget.Data :=
  ⟨Bank.array B 8 0 8,Bank.array B 3 s.ap 8,Bank.array B 3 0 8,Bank.tape B,
    Bank.word B 3 s.drawStatus 4,Bank.word B 6 s.outStatus 4⟩

def gadget (s : Shape) (u : Buffers) (t : Modulus) (i : ℕ) (B : Bank) :=
  u.save ((gadgetPlan s u t i).image (gadgetData s B) (Bank.memory B))

def gadgets (s : Shape) (u : Buffers) (B : Bank) :=
  s.basis.zipIdx.foldl (fun b e => gadget s u e.1 e.2 b) B

theorem width_stride (s : Shape) : s.width ≤ s.stride :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < Shape.planes)).trans (le_max_left ..)

theorem gadget_layout (h : Setup s .sample u) (t : Modulus) (i : ℕ) (B : Bank) :
    (gadgetPlan s u t i).Regions (u.heap B) := by
  have target : Region (u.heap B) 8 0 8 (s.count*s.n) (u.base 8) := by
    refine h.region (by decide) (Nat.add_zero _).symm rfl (by decide) ?_
    change 0+8*(s.count*s.n) ≤ 8*s.count*s.n
    rw [Nat.zero_add,Nat.mul_assoc]
  have ap : Region (u.heap B) 3 s.ap 8 (s.count*s.n) (u.base 3+s.ap) := by
    refine h.region (by decide) rfl (by unfold Shape.ap; omega) (by decide) ?_
    change s.ap+8*(s.count*s.n) ≤ s.drawBytes+s.workBytes
    apply le_trans _ ((v_le s).trans (Nat.le_add_right ..))
    unfold Shape.v Shape.ap
    omega
  refine ⟨target,proposal h le_rfl,ap,draw_status h,h.onlineTape.region h.valid (by decide) le_rfl,
    ?_,output h,out_status h⟩
  intro j hj
  have hj' := lt_of_lt_of_le hj s.corrections_range.2
  exact limb (z:=2+j) h (by omega) (Nat.mul_le_mul_right _ (width_stride s))

theorem gadget_run (h : Setup s .sample u) (g : Tower s t i)
    (fit : (gadgetPlan s u t i).descriptor.Fits SampleOp.sizes) (B : Bank) :
    Step u SampleOp.artifact (gadgetPlan s u t i).descriptor B (gadget s u t i B) := by
  let p := gadgetPlan s u t i
  let M := (p.prog (u.heap B)).init
  let d := gadgetData s B
  have ready := SampleOp.ready fit (h.valid.placed B)
  have start : u.Initial B M := Buffers.initial (ℓ:=p.call (u.heap B)) rfl _
  have input : Gadget.Input p (u.heap B) d :=
    ⟨⟨⟨h.shape,g.index,g.member⟩,h.valid.placed B,gadget_layout h t i B,
      ready.admitted,fun _ _ => rfl,start.tape 0 _⟩,
      start.array (k:=8) (by decide) _ _ _,start.array (k:=3) (by decide) _ _ _,
      start.array (k:=3) (by decide) _ _ _,start.word (k:=3) (by decide) _ _,
      start.word (k:=6) (by decide) _ _⟩
  obtain ⟨N,eq,run⟩ := Gadget.Plan.run (n:=1) input (by decide) (by decide)
  have copy : Copies (p.image d M) (p.image d (Bank.memory B)) := start.copies.scatter.put
  exact Step.of_total ready run (copy.left (fun k j => eq (.heap k j) (by simp [Depot.Private])))

def gadgetCalls (s : Shape) (u : Buffers) :=
  s.basis.zipIdx.map (fun (t,i) => (gadgetPlan s u t i).descriptor)

theorem gadgets_run (h : Setup s .sample u) (fit : Launch.All SampleOp.sizes (gadgetCalls s u))
    (B : Bank) : Runs u SampleOp.artifact (gadgetCalls s u) B (gadgets s u B) := by
  let f := fun t i => [(gadgetPlan s u t i).descriptor]
  have e : gadgetCalls s u = s.basis.zipIdx.flatMap (fun (t,i) => f t i) := by
    exact List.map_eq_flatMap
  rw [e] at fit ⊢
  exact Runs.towers (P:=fun _ _ => True) (update:=gadget s u) trivial fit
    (fun _ _ g a b _ => ⟨.one (gadget_run h g (Launch.all_cons.mp a).1 b),trivial⟩)

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample
