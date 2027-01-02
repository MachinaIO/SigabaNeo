import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionOperands

/-! # The sixteen product stores before division by the gap -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 73728
set_option maxHeartbeats 15600000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


theorem productStores {a b y f : ℕ} {w : ℕ → ℕ}
    (h : Product.Parts a b w f y) (dst : p.Holds N 0 16 (y*f)) (heap : List Alloc) :
    let put := fun i v => Store ((p.prog heap).env lead) N (.sp .local) 4
      (1835008+4*i) v (p.cell i)
    (∀ i < 8, put i (Product.out a b w i)) ∧ put 8 (Product.carry a b w 7) ∧
    put 9 (Product.up (Product.carry a b w 7)) ∧ (∀ i, 10 ≤ i → i < 16 → put i 0) := by
  have fit : 0+16 ≤ p.mode.frameSpace.words := by have := p.room;omega
  have room := p.localMemory heap lead
  have store (i v : ℕ) (hi : i < 16) (eq : v%2^32 = Fixed.word (y*f) i) :
      Store ((p.prog heap).env lead) N (.sp .local) 4 (1835008+4*i) v (p.cell i) := by
    have u := dst.store room fit hi eq
    rwa [Nat.zero_add] at u
  refine ⟨fun i hi => store i _ (by omega) (h.result i hi),store 8 _ (by decide) ?_,
    store 9 _ (by decide) h.top,fun i lo hi => store i _ hi ?_⟩
  · rw [h.last];rfl
  · rw [h.trailing i lo];rfl

theorem Link.product (b : p.Link heap d) (x : ℕ) (dst : p.Holds N 0 16 (p.cap d x))
    (M : Mem) :
    Moves (p.prog heap) lead stable (p.strip 0 16) M N (p.multiply d x) (p.productRead x) := by
  have hc := (p.device heap).code lead
  unfold multiply productRead carryAlong
  cases e : p.mode <;> rw [e] at hc <;> rw [cap,e] at dst
  · obtain ⟨put,c,u,z⟩ := productStores (b.firstParts x) dst heap
    refine moves (path:=.read
          (.block 73 [] .stop)
        (.send (p.cell 0) false
        (.send (p.cell 1) false
        (.send (p.cell 2) false
        (.send (p.cell 3) false
        (.send (p.cell 4) false
        (.send (p.cell 5) false
        (.send (p.cell 6) false
        (.send (p.cell 7) false
        (.send (p.cell 8) false
        (.send (p.cell 9) false
        (.send (p.cell 10) false
        (.send (p.cell 11) false
        (.send (p.cell 12) false
        (.send (p.cell 13) false
        (.send (p.cell 14) false
        (.send (p.cell 15) false .stop))))))))))))))))) hc (fun _ => Iff.rfl) ?_
    exact path%[73,rfl,put 0 (by decide),True.intro,put 1 (by decide),True.intro,put 2 (by decide),True.intro,
      put 3 (by decide),True.intro,put 4 (by decide),True.intro,put 5 (by decide),True.intro,put 6 (by decide),
      True.intro,put 7 (by decide),True.intro,c,True.intro,u,True.intro,z 10 (by decide) (by decide),True.intro,
      z 11 (by decide) (by decide),True.intro,z 12 (by decide) (by decide),True.intro,
      z 13 (by decide) (by decide),True.intro,z 14 (by decide) (by decide),True.intro,
      z 15 (by decide) (by decide),True.intro,rfl,rfl,rfl,congrArg some (p.mask_eq x 0 (by decide)),
      congrArg some (p.mask_eq x 1 (by decide)),congrArg some (p.mask_eq x 2 (by decide)),
      congrArg some (p.mask_eq x 3 (by decide)),congrArg some (p.mask_eq x 4 (by decide)),
      congrArg some (p.mask_eq x 5 (by decide)),congrArg some (p.mask_eq x 6 (by decide)),kept% 7]
  · obtain ⟨put,c,u,z⟩ := productStores (b.refillParts e) dst heap
    refine moves (path:=.read
          (.block 71 [] .stop)
        (.send (p.cell 0) false
        (.send (p.cell 1) false
        (.send (p.cell 2) false
        (.send (p.cell 3) false
        (.send (p.cell 4) false
        (.send (p.cell 5) false
        (.send (p.cell 6) false
        (.send (p.cell 7) false
        (.send (p.cell 8) false
        (.send (p.cell 9) false (.read
          (.block 1 [] .stop)
        (.send (p.cell 10) false
        (.send (p.cell 11) false
        (.send (p.cell 12) false
        (.send (p.cell 13) false
        (.send (p.cell 14) false
        (.send (p.cell 15) false .stop)))))))))))))))))) hc (fun _ => Iff.rfl) ?_
    exact path%[71,rfl,put 0 (by decide),True.intro,put 1 (by decide),True.intro,put 2 (by decide),True.intro,
      put 3 (by decide),True.intro,put 4 (by decide),True.intro,put 5 (by decide),True.intro,put 6 (by decide),
      True.intro,put 7 (by decide),True.intro,c,True.intro,u,True.intro,1,rfl,z 10 (by decide) (by decide),
      True.intro,z 11 (by decide) (by decide),True.intro,z 12 (by decide) (by decide),True.intro,
      z 13 (by decide) (by decide),True.intro,z 14 (by decide) (by decide),True.intro,
      z 15 (by decide) (by decide),True.intro,rfl,rfl,rfl,kept% 21]
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
