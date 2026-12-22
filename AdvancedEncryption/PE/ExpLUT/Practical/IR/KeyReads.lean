import PE.ExpLUT.Practical.IR.LocalReads

/-! Independence of extension draws and anchor sampling, even when retry banks are interleaved with the original tape. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

open Extension (slots width address offset slice indexed_law)
variable {w v : List Bool} {s : Sampling}

/-- Finite addresses for the whole-column region have unique owners. -/
theorem anchor_addr (p : Params) (s : Sampling) (j : Fin (bodyBits p s)) :
    owner p s .keyGen (headBits p + j.val) = some .samplePre := by
  have a := (indexed_law.1 (slots p) (bodyBits p s) s.extra).2 (headBits p + j.val)
  rw [owner,budget,ite_eq_left (a.mp ⟨.inr j,rfl⟩),keySite,ite_eq_left (by omega)]

theorem extension_addr (p : Params) (s : Sampling)
    (i : Fin (slots p)) (c : Fin (s.extra+1)) (j : Fin width) :
    owner p s .keyGen (offset (slots p) (bodyBits p s) i.val c.val + j.val) =
      some .extension := by
  let u := (i,finProdFinEquiv (c,j))
  let x := offset (slots p) (bodyBits p s) i.val c.val + j.val
  have e : address (slots p) (bodyBits p s) s.extra (.inl u) = x := by
    simp only [address,u,Equiv.symm_apply_apply]
    rfl
  obtain ⟨inj,maps⟩ := indexed_law.1 (slots p) (bodyBits p s) s.extra
  have out : ¬ (headBits p ≤ x ∧ x < headBits p + bodyBits p s) := by
    intro inside
    let t : Fin (bodyBits p s) := ⟨x-headBits p,by omega⟩
    have back : address (slots p) (bodyBits p s) s.extra (.inr t) = x := by
      change headBits p + (x-headBits p) = x
      omega
    cases inj (e.trans back.symm)
  change owner p s .keyGen x = _
  rw [owner,budget,ite_eq_left ((maps x).mp ⟨.inl u,e⟩),keySite,ite_eq_right out]

theorem extra_same (h : Owned p s .extension w v) (a : Extension.Profile) :
    (Extension.indexed a (Extension.encode p) (slots p) (bodyBits p s) s.extra w).1 =
    (Extension.indexed a (Extension.encode p) (slots p) (bodyBits p s) s.extra v).1 := by
  apply gather_eq
  intro i
  apply congrArg (Extension.first _)
  funext c
  apply congrArg (Extension.readCandidate a (Extension.encode p))
  funext j
  rw [slice,slice,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
    h _ _ (extension_addr p s i c j)]

theorem ext_same (h : Owned p s .extension w v) :
    (banks p s w).1 = (banks p s v).1 := by
  cases s with
  | plain =>
    have same : w.take (headBits p) = v.take (headBits p) := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_take,List.getElem?_take]
      split
      next hi =>
        apply h .keyGen
        have cap : headBits p ≤ Sampling.plain.bits p := Nat.le_add_right _ _
        rw [owner,ite_eq_left (by omega),keySite,ite_eq_right (by omega)]
      next => rfl
    exact congrArg (extensionDraw p factors).read same
  | indexed a _ | retry a _ | radix a _ _ _ =>
    exact congrArg (Option.map (Extension.inflate p)) (extra_same h a)

theorem anchor_same (h : Owned p s .samplePre w v) :
    BitString.ofList (bodyBits p s) (banks p s w).2 =
      BitString.ofList (bodyBits p s) (banks p s v).2 := by
  funext j
  have same := h _ _ (anchor_addr p s j)
  have eq : (w.getD (headBits p+j.val) false) = v.getD (headBits p+j.val) false := by
    simp only [List.getD_eq_getElem?_getD,same]
  cases s with
  | plain =>
    change (w.drop (headBits p)).getD j.val false = (v.drop (headBits p)).getD j.val false
    simp only [List.getD_eq_getElem?_getD,List.getElem?_drop,same]
  | indexed | retry | radix =>
    simp only [BitString.ofList,banks,Extension.indexed,List.getD_eq_getElem?_getD,
      List.getElem?_ofFn]
    split
    next => exact eq
    next h' => exact (h' j.isLt).elim

theorem sample_same (c : Config p) (h : Owned p c.sampling .samplePre w v)
    (A : Fin p.W → Input p) : sampleFamily c w A = sampleFamily c v A := by
  have e := anchor_same h
  unfold bodyBits at e
  rw [← Fintype.card_fin p.W] at e
  simp only [sampleFamily,FiniteSampler.Draw.rows,e]

end
end AdvancedEncryption.ExpLUT.Practical.IR
