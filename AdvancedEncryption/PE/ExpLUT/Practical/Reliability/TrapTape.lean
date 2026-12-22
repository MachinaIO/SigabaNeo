import PE.ExpLUT.Practical.Reliability.TrapMass

/-! The complete Setup trapdoor prefix and its product law, with the exact
order of the row, digit and coefficient indices. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace TrapLaw

open AdmissionRisk (Index)

def count (p : Params) := p.mBar*p.tau*p.n

def order (p : Params) : Index p ≃ Fin (count p) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)

theorem address (p : Params) (a : Fin p.mBar) (b : Fin p.tau) (j : Fin p.n) :
    (order p (a,b,j)).val * db = (a.val*p.tau+b.val)*p.n*db + j.val*db := by
  change (j.val + p.n*(b.val+p.tau*a.val))*db = _
  ring

def tags (p : Params) (w : Tape) (i : Index p) :=
  tag (slot w ((order p i).val*db) db)

def value (p : Params) (w : Tape) := AdmissionRisk.assemble p (tags p w)

/-- The first Setup group, recovered from the actual gather. The equation
is valid even for an input of a noncanonical length. -/
theorem setup_trap (ht : p.sigmaT = trapdoorStdDev) (w : Tape)
    {K : PK p} {T : Trap p} (h : FinitePE.setup p factors w = some (K,T)) :
    T = value p w := by
  unfold FinitePE.setup at h
  obtain ⟨t,ht',h⟩ := Option.bind_eq_some_iff.mp h
  have htT : t = T := by
    obtain ⟨l,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨A,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨init,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨aux,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨top,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cmp,_,h⟩ := Option.bind_eq_some_iff.mp h
    exact congrArg Prod.snd (Option.some.inj h)
  subst t
  funext a b j
  have hp := GeneratedKey.gather_at _ (GeneratedKey.gather_at _ ht' a) b
  rw [ht, noisePoly, ite_eq_right (by norm_num [trapdoorStdDev] : trapdoorStdDev ≠ 0)] at hp
  obtain ⟨z,hz,hc⟩ := Option.bind_eq_some_iff.mp (GeneratedKey.gather_at _ hp j)
  change some (z : ZMod p.q) = some (T a b j) at hc
  change gaussian (normal trapdoorStdDev) _ _ = some z at hz
  rw [trap_read] at hz
  rw [← Option.some.inj hc, ← Option.some.inj hz]
  simp only [value, AdmissionRisk.assemble, tags, address]

theorem whole_block {n : ℕ} (w : Tape) (hw : w.length = n*db) (i : Fin n) :
    slot w (i.val*db) db =
      List.ofFn (BitString.block (BitString.ofList (n*db) w) i : BitString db) := by
  rw [← Extension.slice_list w (i.val*db) db (by
    rw [hw, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt)]
  congr 1
  funext j
  simp only [Extension.slice, BitString.block, BitString.ofList, finProdFinEquiv,
    Equiv.coe_fn_mk, Nat.mul_comm db, Nat.add_comm j.val]

theorem tags_law (p : Params) :
    (fair (count p * db)).map (tags p) = PMF.pi fun _ : Index p => actual := by
  let e : (Fin (count p) → BitString db) ≃ (Index p → BitString db) :=
    Equiv.arrowCongr (order p).symm (Equiv.refl _)
  let blocks' : Tape → Fin (count p) → BitString db := fun w =>
    BitString.block (BitString.ofList (count p * db) w)
  let f := fun (z : Index p → BitString db) (i : Index p) => tag (List.ofFn (z i))
  trans (fair (count p * db)).map (f ∘ e ∘ blocks')
  · apply PMF.map_congr_on_support
    intro w hw
    funext i
    rw [tags, whole_block w (BitString.length_of_mem_support_uniformList hw)]
    rfl
  rw [← PMF.map_comp, ← PMF.map_comp]
  unfold blocks' fair
  rw [BitString.uniformList_blocks, PMF.uniformOfFintype_map_equiv]
  simp only [actual, fair, BitString.uniformList, PMF.map_comp, PMF.pi_map,
    PMF.pi_uniformOfFintype]
  rfl

theorem prefix_value (p : Params) (w : Tape) :
    value p (slot w 0 (count p*db)) = value p w := by
  refine congrArg (AdmissionRisk.assemble p) (funext fun i => ?_)
  have h := Nat.mul_le_mul_right db (order p i).isLt
  rw [Nat.succ_mul] at h
  simp only [tags, subslot _ _ _ _ _ h, zero_add]

theorem value_law (p : Params) :
    (fair (setupBits p)).map (value p) = AdmissionRisk.law p actual := by
  have h : 0 + count p*db ≤ setupBits p := by
    rw [zero_add]
    exact Nat.le_add_right _ _
  rw [AdmissionRisk.law, ← tags_law, PMF.map_comp, ← slot_law h, PMF.map_comp]
  exact congrArg (PMF.map · (fair (setupBits p))) (funext fun w => (prefix_value p w).symm)

/-- The event charges only successful Setup outputs carrying an inadmissible
trapdoor. The unrestricted first group gives an upper bound without a
conditional-independence assumption on the public key. -/
def excluded (p : Params) (S : Trap p → Prop) :=
  chance (setupLaw p) (fun A => ∃ K T, A = some (K,T) ∧ ¬S T)

theorem excluded_bound (ht : p.sigmaT = trapdoorStdDev)
    (hN : p.mBar*p.tau*p.n ≤ 265*30*32768) (S : Trap p → Prop) :
    excluded p S ≤ overhead *
      (AdmissionRisk.law p symmetric).toOuterMeasure {T | ¬S T} := by
  refine le_trans ?_ (array_bound p hN _)
  rw [excluded, setupLaw, chance_map, ← value_law, PMF.toOuterMeasure_map_apply]
  refine MeasureTheory.measure_mono ?_
  rintro w ⟨K,T,h,hn⟩
  change ¬S (value p w)
  rw [← setup_trap ht w h]
  exact hn

theorem admission (P : SpectralSampler.Profile p) (s : ℝ)
    (ht : p.sigmaT = trapdoorStdDev) (hN : p.mBar*p.tau*p.n ≤ 265*30*32768) :
    excluded p (fun T => Source.Admitted P T s) ≤ overhead * AdmissionRisk.risk P symmetric s :=
  excluded_bound ht hN _

#print axioms setup_trap
#print axioms value_law
#print axioms admission
end TrapLaw
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
