import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttForwardInputSecond

/-!
# Instructions 199..252: coefficient `g + 512` of `ntt_forward_kernel`

The thread loads the coefficient through the source view, multiplies it by its power
of the root and stores the product in its slot of the shared tile. It then forms
the index and the address of the next coefficient and passes the width test.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward.Fill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Transform

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {rows count packed p : ℕ} [Fact p.Prime] {heap : List Alloc} {b : Ports}
  {tab : Table p} {x : ℕ → ZMod p} {N : Mem}

theorem cell2 (t : Id rows count) (h : Input packed heap true t.1 b tab x)
    (n : Resident tab true t.1.val (firstValues tab true x) N) :
    let P := machine rows count packed heap true
    let z := limb t.1
    let y := poly t.1
    let g := t.2.val
    ∀ a, Abs a 199 ((169,cellAddr b.src y (g+512))::(157,u (g+512))::core b p z y g) →
      ∃ a', Lane P t (source b true y) P.init N a a' (written [slot t.1.val (g+512)]) ∧
        Abs a' 253 ((213,cellAddr b.src y (g+768))::(201,u (g+768))::core b p z y g) := by
  intro P z y g a ha
  have hg : g < 256 := t.2.isLt
  have hc : (P.env t).code = ntt_forward_kernel.body := rfl
  have hw : (P.env t).window = 0 := (device rows count packed heap true).window t
  have hi : g+512 < 1024 := by omega
  have arr := (device rows count packed heap true).shared t
  obtain ⟨a1,l1,h1⟩ := straight (P := P) (t := t) (R := source b true y) (M := P.init) (N := N)
    ha hc hw 1 [value x (g+512)] ((172,value x (g+512))::(157,u (g+512))::core b p z y g) rfl
    ⟨h.readCell t hi,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨a2,l2,h2⟩ := branch (P := P) (t := t) (R := source b true y) (M := P.init) (N := N)
    (dest := 222) h1 hc rfl rfl
  obtain ⟨a3,l3,h3⟩ := block (P := P) (t := t) (R := source b true y) (M := P.init) (N := N)
    h2 hc hw 14 [u (tab.entry true (g+512)),u (shoupWord (shoup64 (tab.entry true (g+512)) p))]
    [slot t.1.val (g+512)] ((157,u (g+512))::core b p z y g) rfl (fun l hl => single_free l hl)
    ⟨(h.low t hi).transport fixed_source (fun _ _ => rfl),
      (h.high t hi).transport fixed_source (fun _ _ => rfl),
      Store.cast ((n.data _ hi).store arr (by omega)) (product tab x hi),
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have index : low32 (u (g+512) + 256) = u (g+768) := indexNext rfl (by omega) rfl
  have view := h.src t
  obtain ⟨a4,l4,h4⟩ := straight (P := P) (t := t) (R := source b true y) (M := P.init) (N := N)
    h3 hc hw 15 [4096,u b.src.addr,4096,4,4]
    ((215,1)::(213,cellAddr b.src y (g+768))::
      (201,u (g+768))::core b p z y g) rfl
    ⟨view.rowStep,view.pointer,view.colStep,view.stride,view.width,rfl,
      congrArg some (cellNext b.src y index (by omega)),congrArg some index,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨a5,l5,h5⟩ := taken (P := P) (t := t) (R := source b true y) (M := P.init) (N := N)
    (dest := 253) (p := 215) (v := 1) h4 hc rfl rfl (by decide)
  exact ⟨a5,l1.before (l2.before (l3.after (l4.before l5) (fun l hl => single_free l hl))),
    h5.sub (Live.sub (ρ := (215,1)::(213,cellAddr b.src y (g+768))::
        (201,u (g+768))::core b p z y g)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward.Fill
