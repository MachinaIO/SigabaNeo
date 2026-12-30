import PE.ExpLUT.GPU.Circuit.Trapdoor
import PE.ExpLUT.GPU.Circuit.Packing

namespace AdvancedCryptography.ExpLUT.GPU.Trapdoor
open SigabaNeo SigabaNeo.Lattices
open Fixed Hardware Cslib Encode

/-! Decode the ordinary packed polynomial port and identify its joint law.
The indexing is row major, with the same coefficient stride as the MSK. -/

variable (p : Trapdoor)

abbrev Entries (α : Type) := Fin p.rows → Fin p.d.k → α

def binary (r : Tape p.entries) : p.Entries Bool :=
  fun i j => (BitVec.ofFin r).getLsbD (finProdFinEquiv (i,j)).val

theorem binary_injective : Function.Injective p.binary := by
  intro r s h
  suffices BitVec.ofFin r = BitVec.ofFin s from congrArg BitVec.toFin this
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  obtain ⟨⟨i,j⟩,he⟩ := (finProdFinEquiv : Fin p.rows × Fin p.d.k ≃ Fin p.entries).surjective ⟨t,ht⟩
  have eq : (BitVec.ofFin r).getLsbD (finProdFinEquiv (i,j)).val =
      (BitVec.ofFin s).getLsbD (finProdFinEquiv (i,j)).val := congrFun (congrFun h i) j
  rwa [he] at eq

noncomputable def binaryEquiv : Tape p.entries ≃ p.Entries Bool :=
  Equiv.ofBijective p.binary <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨p.binary_injective, by
      rw [Fintype.card_fin]
      simp only [Entries,entries,Fintype.card_pi_const,Fintype.card_bool]
      rw [← pow_mul,Nat.mul_comm]⟩

theorem size_eq :
    p.width.n = p.d.k * p.d.size (Fin p.entries) := by
  change p.d.k * p.d.degree * p.entries = _
  rw [RingSpec.size,Enum.length_eq_card,Fintype.card_fin,Nat.mul_comm p.entries,Nat.mul_assoc]

def readMatrix (x : Env [.uint p.width]) : p.Entries p.d.Poly :=
  fun i j => p.d.unpack (ι := Fin p.entries) ((x.get .here).data.cast p.size_eq)
    (finProdFinEquiv (i,j))

private theorem splitBlock (x : BitVec p.width.n) (i : Fin p.entries) (t : Fin p.d.degree) :
    Unsigned.blockAt p.d.k (x.cast p.size_eq) (p.d.slots (Fin p.entries) (i,t)) =
      Unsigned.blockAt p.d.k (Unsigned.blockAt p.element x i) t := by
  have idx : Enum.index i = i.val := by
    have h := Enum.getElem_index i
    rw [Enum.getElem_fin] at h
    exact congrArg Fin.val h
  have endBit : p.d.k*t.val+p.d.k ≤ p.element := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ t.isLt
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have lt : p.d.k*t.val+j < p.element := by omega
  simp only [Unsigned.blockAt,BitVec.getLsbD_extractLsb',BitVec.getLsbD_cast,
    decide_eq_true hj,decide_eq_true lt,Bool.true_and,RingSpec.slots_val,idx]
  congr 1
  unfold element
  ring

theorem readMatrix_output (r : Tape p.entries) :
    p.readMatrix (p.output r) = fun i j => ((p.binary r i j).toNat : p.d.Poly) := by
  funext i j
  let k : Fin p.entries := finProdFinEquiv (i,j)
  have hb : (BitVec.ofFin r).extractLsb' k 1 = BitVec.ofBool (p.binary r i j) := by
    apply BitVec.eq_of_getLsbD_eq
    intro l hl
    have h : l = 0 := by omega
    subst l
    simp [binary,k]
  have lim : (p.binary r i j).toNat < 2^p.d.k := by
    rw [← BitVec.toNat_ofBool]
    exact (BitVec.isLt _).trans_le (Nat.pow_le_pow_right (by decide) p.d.positive)
  apply Negacyclic.coeffs_injective
  funext t
  change p.d.scalar (Unsigned.blockAt p.d.k ((p.matrix r).cast p.size_eq)
    (p.d.slots (Fin p.entries) (k,t))).toNat = _
  rw [splitBlock,Unsigned.blockAt_toNat,entry_bit,hb,BitVec.toNat_ofBool,Negacyclic.coeffs_natCast]
  by_cases h : t.val = 0
  · simp only [h,mul_zero,pow_zero,Nat.div_one,Nat.mod_eq_of_lt lim,ite_true]
    rfl
  · have lt := lim.trans_le (Nat.pow_le_pow_right (by decide)
      (show p.d.k ≤ p.d.k*t.val from Nat.le_mul_of_pos_right _ (by omega)))
    simp [RingSpec.scalar,h,Nat.div_eq_of_lt lt]

theorem readback_law (x : Env []) :
    ((uniformCoinBytes p.count).map (p.trapdoorSampleGPU.run x)).map p.readMatrix =
      (Probability.PMF.uniformOfFintype (p.Entries Bool)).map
        fun b i j => ((b i j).toNat : p.d.Poly) := by
  rw [p.trapdoorSample_distribution,p.trapdoorSample_law,
    ← Probability.PMF.uniformOfFintype_map_equiv p.binaryEquiv,PMF.map_comp,PMF.map_comp]
  exact congrArg (fun f => (Probability.PMF.uniformOfFintype (Tape p.entries)).map f)
    (funext fun r => p.readMatrix_output r)

end AdvancedCryptography.ExpLUT.GPU.Trapdoor
