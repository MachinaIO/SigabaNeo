import PE.ExpLUT.Practical.PackedEval.Batch

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

variable {big : Bool} {v : Buffer} {A : Model big}

/-- Decode canonical active coefficients using the full CRT basis. -/
def unpackPoly (big : Bool) (v : Buffer) : Model big := fun j =>
  (reconstruct big (fun m => v m j) : ZMod (modulus big))

theorem unpack_eq (h : Enc big v A) : unpackPoly big v = A := by
  let : NeZero (modulus big) := ⟨(positive big).ne'⟩
  funext j
  have hr (m : ℕ) (hm : m ∈ towers big) : (A j).val ≡ v m j [MOD id m] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
    have ht := (h _ hm j).eq.symm
    rw [Function.comp_apply,PackedRing.cast,ZMod.castHom_apply,ZMod.cast_eq_val] at ht
    exact ht
  have hc := Nat.chineseRemainderOfList_modEq_unique (fun m => v m j)
    id (towers big) (pairwise big) hr
  rw [List.map_id,prod_eq] at hc
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hc).symm.trans (ZMod.natCast_zmod_val _)

def readout (big : Bool) (v : Memory) (j : ℕ) :=
  unpackPoly big (read big (twoPass big true v) j)

theorem readout_eq {x : Memory} (h : Spectrum big (read big x j) A) :
    readout big x j = A := unpack_eq h.launch

variable {K : Pub} {cs : Fin n → Cipher} {out : Memory}

theorem Matches.pk (h : Matches K cs out) (hr : r<2) (hj : j<60) :
    readout false out (r*60+j) = (evaluate K 0 date).1 r j :=
  readout_eq (h.publicRows _ hr _ hj)

theorem Matches.ct (h : Matches K cs out) (i : Fin n) (hj : j<60) :
    readout false out ((2+i.val)*60+j) = (evaluate K (cs i) date).2 j :=
  readout_eq (h.queryRows i _ hj)

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
