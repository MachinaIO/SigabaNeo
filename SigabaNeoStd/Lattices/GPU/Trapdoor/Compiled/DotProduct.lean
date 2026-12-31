import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DotInput

/-!
# Products with signed digits loaded in polynomial order
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 240000

open Recovery WorkLayout
variable {base w : ℕ} {draw work : Buffer} {heap : List Alloc} {f : Data}

theorem beginBlock (h : Input base w draw work heap f) (c : Group w) (N : Mem) :
    Begin (n := (4*w)*11*1) (machine base w draw work heap) ports c (keep work c) ((f.terms w) c) (source (pitch base w) work)
      (fun _ => blank) N := by
  intro t ht
  change Id w at t
  let P := machine base w draw work heap
  let a := f.digit (index t) (row t)
  let x := centered a.val
  let y := f.image (index t)
  have hc : (P.env t).code = (kernel base w).body := rfl
  have hw : (P.env t).window = 0 :=
    window (args := [draw.addr,work.addr]) (heap := heap) (kernel base w) t
  have hx : |x| < 2^63 := lt_of_le_of_lt (centered_range a.val_lt) (by decide)
  obtain ⟨s,r,hs⟩ := boot h t N
  obtain ⟨u₀,b₀,h₀⟩ := sign (P := P) (t := t) (M := P.init) (N := N) (R := source (pitch base w) work)
    (src := 27) (dst := 28) (a := x) hs hc rfl rfl hx
  change t.1 = c at ht
  subst c
  obtain ⟨z,b,hz⟩ := straight (P := P) (t := t) (M := P.init) (N := N) (R := source (pitch base w) work)
    h₀ hc hw 6 [] (regs ports ports.input t.2.val (x*y) (keep work t.1)) rfl
    ⟨congrArg some (product_lo x y),congrArg some (product_hi x y),rfl,rfl,rfl,rfl,trivial⟩
  refine ⟨z,?_,hz⟩
  exact Block.Spec.inputs (r.before (b₀.before b)) (fun _ h => .inl h)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot
