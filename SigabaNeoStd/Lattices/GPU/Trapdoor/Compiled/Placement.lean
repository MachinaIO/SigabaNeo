import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Schedules
import SigabaNeoStd.GPU.PTX.Block.Layout

/-! From the bounds on host launch records to a Lachesis launch.
Disjoint allocation intervals may have arbitrary byte contents and be
placed anywhere in the GPU heap. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front

/-- Standard heap placement, independently of the set of address registers. -/
structure Placed (heap : List Alloc) : Prop where
  lower : ∀ A ∈ heap, ptxHeapBase ≤ A.base
  bound : ∀ A ∈ heap, A.base + A.size ≤ 2^64
  disjoint : ∀ (k k' : ℕ) (A A' : Alloc), heap[k]? = some A → heap[k']? = some A' → k ≠ k' →
    A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base

/-- The runtime images declare no module globals and require no clusters. -/
structure Ordinary (d : KDecoded) : Prop where
  globals : ∀ dyn, (d.vars dyn).vars.filter (·.space == .global) = []
  dirs : d.dirs = []
  peers : d.peers = false

namespace Launch

set_option maxHeartbeats 1500000

private theorem zipped {ps : List Var} {as : List ℕ}
    (h : List.Forall₂ (fun (p : Var) (a : ℕ) => a < 256^p.size) ps as) :
    ∀ p n, (p,n) ∈ ps.zip as → n < 256^p.size := by
  induction h with
  | nil => simp
  | @cons p n ps as hn _ ih =>
    intro q m hm
    rcases List.mem_cons.mp hm with eq|hm
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact hn
    · exact ih _ _ hm

private theorem directives {g b : ℕ × ℕ × ℕ} (hg : Grid g) (hb : Block b) :
    (Lachesis.PTX.checkLaunchDirectives [] ⟨g,b,some (1,1,1)⟩).toOption = some (1,1,1) := by
  obtain ⟨gx,gy,gz⟩ := g
  obtain ⟨bx,by',bz⟩ := b
  have vg : gx*gy*gz ≠ 0 := (Nat.mul_pos (Nat.mul_pos hg.1.1 hg.2.1.1) hg.2.2.1).ne'
  have vb : bx*by'*bz ≠ 0 := (Nat.mul_pos (Nat.mul_pos hb.1.1 hb.2.1.1) hb.2.2.1.1).ne'
  simp [Lachesis.PTX.checkLaunchDirectives, Lachesis.PTX.vol,vg,vb,Nat.mod_one]
  rfl

theorem Fits.admits {κ : Type} {j : Launch κ} {sizes : κ → List ℕ}
    {d : KDecoded} {heap : List Alloc}
    (h : Fits sizes j) (abi : d.params.map (·.size) = sizes j.op)
    (sig : Ordinary d) (hp : Placed heap) : (j.native heap).Admits d := by
  have ha := h.args
  rw [Args, ← abi, List.forall₂_map_left_iff] at ha
  refine ⟨⟨h.grid.1.2,h.grid.2.1.2,h.grid.2.2.2⟩,
    ⟨h.block.1.2,h.block.2.1.2,h.block.2.2.1.2⟩,ha.length_eq.symm,zipped ha,
    hp.bound,hp.disjoint,?_,.nil,by simp [native],?_,?_⟩
  · intro A hA c t n h₁ _
    have hn := (hp.lower A hA).trans h₁
    rw [Vars.locateIn_generic]
    change (if sharedGeneric ≤ n ∧ n-sharedGeneric < 1 * Lachesis.PTX.ctaSharedWindow then _
      else if localGeneric ≤ n ∧ n-localGeneric < slotSpace then _ else _) = _
    unfold ptxHeapBase at hn
    unfold sharedGeneric localGeneric slotSpace Lachesis.PTX.ctaSharedWindow
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    unfold Vars.locate
    rw [sig.globals]
    rfl
  · rw [sig.dirs]
    exact directives h.grid h.block
  · rw [sig.peers]
    rfl

end Launch
end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
