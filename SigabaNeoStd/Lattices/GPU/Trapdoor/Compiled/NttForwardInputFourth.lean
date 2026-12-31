import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttForwardInputThird

/-!
# Instructions 253..293: coefficient `g + 768` of `ntt_forward_kernel`

The thread loads the coefficient through the source view, multiplies it by its power
of the root and stores the product in its slot of the shared tile.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward.Fill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Transform

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {rows count packed p : ℕ} [Fact p.Prime] {heap : List Alloc} {b : Ports}
  {tab : Table p} {x : ℕ → ZMod p} {N : Mem}

theorem cell3 (t : Id rows count) (h : Input packed heap true t.1 b tab x)
    (n : Resident tab true t.1.val (firstValues tab true x) N) :
    let P := machine rows count packed heap true
    let z := limb t.1
    let y := poly t.1
    let g := t.2.val
    ∀ a, Abs a 253 ((213,cellAddr b.src y (g+768))::(201,u (g+768))::core b p z y g) →
      ∃ a', Lane P t (source b true y) P.init N a a' (written [slot t.1.val (g+768)]) ∧
        Abs a' 294 (kept g p (tailRegs true b z y g)) := by
  intro P z y g a ha
  have hg : g < 256 := t.2.isLt
  have hc : (P.env t).code = ntt_forward_kernel.body := rfl
  have hw : (P.env t).window = 0 := (device rows count packed heap true).window t
  have hi : g+768 < 1024 := by omega
  have arr := (device rows count packed heap true).shared t
  obtain ⟨a1,l1,h1⟩ := straight (P := P) (t := t) (R := source b true y) (M := P.init) (N := N)
    ha hc hw 1 [value x (g+768)] ((216,value x (g+768))::(201,u (g+768))::core b p z y g) rfl
    ⟨h.readCell t hi,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨a2,l2,h2⟩ := branch (P := P) (t := t) (R := source b true y) (M := P.init) (N := N)
    (dest := 277) h1 hc rfl rfl
  obtain ⟨a3,l3,h3⟩ := block (P := P) (t := t) (R := source b true y) (M := P.init) (N := N)
    h2 hc hw 14 [u (tab.entry true (g+768)),u (shoupWord (shoup64 (tab.entry true (g+768)) p))]
    [slot t.1.val (g+768)] (kept g p (tailRegs true b z y g)) rfl (fun l hl => single_free l hl)
    ⟨(h.low t hi).transport fixed_source (fun _ _ => rfl),
      (h.high t hi).transport fixed_source (fun _ _ => rfl),
      Store.cast ((n.data _ hi).store arr (by omega)) (product tab x hi),
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨a4,l4,h4⟩ := branch (P := P) (t := t) (R := source b true y) (M := P.init) (N := N)
    (dest := 294) h3 hc rfl rfl
  exact ⟨a4,l1.before (l2.before (l3.after l4 (fun l hl => single_free l hl))),h4⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward.Fill
