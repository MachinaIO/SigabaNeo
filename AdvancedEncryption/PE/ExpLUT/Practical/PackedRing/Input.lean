import PE.ExpLUT.Practical.PackedRing.Master

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
open FinitePE BlockSampler
variable {big : Bool} {w : List Bool} {p start : ℕ}

theorem cofactor_dvd (hm : m ∈ towers big) :
    modulus big / m = ((towers big).erase m).prod := by
  rw [← prod_eq,← List.prod_erase hm,Nat.mul_div_cancel_left _ (pos (valid hm))]

theorem projector (hm : m ∈ towers big) (ht : t ∈ towers big) :
    let c := modulus big / t
    (c:ZMod m) * (((c : ZMod t)⁻¹).val:ZMod m) = if m = t then 1 else 0 := by
  rw [cofactor_dvd ht]
  dsimp only
  split
  · subst t
    let : NeZero m := ⟨(pos (valid hm)).ne'⟩
    rw [ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr
      (prod_coprime (fun _ h => valid (List.mem_of_mem_erase h)) (valid hm)
        (fun _ h e => (nodup big).not_mem_erase (e ▸ h))))
  · rename_i he
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr
      (List.dvd_prod ((List.mem_erase_of_ne he).mpr hm)),zero_mul]

abbrev TableIndex (big : Bool) := Fin (towers big).length
abbrev Raw (big : Bool) := TableIndex big → Fin N → ℕ

def combine (big : Bool) (u : Raw big) : Model big := fun i =>
  ∑ j : TableIndex big,
    let l := (towers big).get j
    let c := modulus big/l
    ((c * ((c : ZMod l)⁻¹).val * u j i : ℕ) : ZMod (modulus big))

def position (hm : m ∈ towers big) : TableIndex big :=
  ⟨index big m,List.idxOf_lt_length_iff.mpr hm⟩
theorem position_get (hm : m ∈ towers big) : (towers big).get (position hm) = m :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm)

theorem read_combine (u : Raw big) (hm : m ∈ towers big) (i : Fin N) :
    cast big hm (combine big u i) = u (position hm) i := by
  rw [combine,map_sum,Finset.sum_eq_single (position hm)]
  · rw [map_natCast,Nat.cast_mul,Nat.cast_mul,position_get hm]
    have h := projector hm hm
    simp only [ite_true] at h
    rw [h,one_mul]
  · intro j _ hj
    have hne : m ≠ (towers big).get j := by
      intro he;apply hj
      apply Fin.ext
      change j.val = (towers big).idxOf m
      rw [he,List.get_eq_getElem,(nodup big).idxOf_getElem]
    rw [map_natCast,Nat.cast_mul,Nat.cast_mul]
    have h := projector hm (List.get_mem _ j)
    simp only [ite_eq_right hne] at h
    rw [h,zero_mul]
  · simp

theorem bounded_lt (h : bounded w start m = some a) (hm : Valid m) : a < m := by
  unfold bounded at h
  generalize List.range 128 = l at h
  induction l with
  | nil => contradiction
  | cons k l ih =>
    simp only [List.findSome?_cons] at h
    split at h
    · rename_i u he
      obtain rfl := Option.some.inj h
      split at he
      · contradiction
      · exact Option.some.inj he ▸ Nat.mod_lt _ (pos hm)
    · exact ih h

/-- The actual FiniteCore input tape in tower-major coefficient order. -/
def inputWords (big : Bool) (w : List Bool) (start : ℕ) : Memory := fun a =>
  (bounded w (start + a*ub) (tower big (a/N))).getD 0

theorem input_enc {A : Model big}
    (h : rns N (modulus big) (towers big) w start = some A) :
    Enc big (read big (inputWords big w start) 0) A := by
  simp only [rns,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨u,hu,rfl⟩ := h
  change Enc big _ (combine big u)
  intro m hm i
  have hz := gather_at (gather_at hu (position hm)) i
  rw [position_get hm] at hz
  have hh : (index big m*N+i.val)/N=index big m := by have := i.isLt;unfold N at *;omega
  rw [read,offset,zero_mul,zero_add,inputWords,hh,(tower_index hm).2,Function.comp_apply,
    read_combine]
  change (bounded w (start+(index big m*N+i.val)*ub) m) = some _ at hz
  rw [hz]
  exact ⟨bounded_lt hz (valid hm),rfl⟩

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
