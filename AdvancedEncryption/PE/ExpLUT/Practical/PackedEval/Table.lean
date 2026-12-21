import PE.ExpLUT.Practical.PackedEval.API

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
def invW (m : ℕ) := (255*m+1)/256

theorem invW_spec (hm : m ∈ towers false) :
    Rep m (invW m) (PackedRing.cast false hm ((256:ZMod calendar.q)⁻¹)) ∧
      255*m+1 < 2^32 := by
  have hl := limits (valid hm)
  have ht := (valid_all _ (valid hm)).2.2
  have hi : 256*invW m = 255*m+1 := by unfold invW;omega
  have h₀ : Nat.Coprime 256 calendar.q := (Nat.coprime_two_left.mpr odd_q).pow_left 8
  have h := congrArg (PackedRing.cast false hm) (ZMod.coe_mul_inv_eq_one 256 h₀)
  rw [map_mul,map_one,map_natCast] at h
  have hu : (256:ZMod m)*(invW m:ZMod m)=1 := by
    exact_mod_cast (show ((256:ℕ):ZMod m)*(invW m:ZMod m)=1 by
      rw [← Nat.cast_mul,hi,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add,Nat.cast_one])
  refine ⟨⟨by omega,?_⟩,by omega⟩
  norm_num only [Nat.cast_ofNat] at h
  calc
    _ = (invW m:ZMod m)*1 := (mul_one _).symm
    _ = _ := by rw [← h,← mul_assoc,mul_comm _ (256:ZMod m),hu,one_mul];rfl

def delta (s u : ℕ) := if s=0 then dateTable s u else 0
def addr (s e u : ℕ) :=
  (((delta s u:ℤ) - (autoIndex e:ℤ)*u)%2^32).toNat &&& 65535
def expo (s e u : ℕ) := g e*(65536-u)+delta s u

theorem addr_ok (hu : u < 256) (s e : ℕ) :
    addr s e u = expo s e u % 65536 ∧ addr s e u < 65536 ∧
    autoIndex e*u < 2^24 ∧ |(delta s u:ℤ)-(autoIndex e:ℤ)*u| < 2^31 := by
  have ha := (auto_index e).2.2
  have hb := Nat.mul_lt_mul_of_lt_of_lt ha hu
  have hc : delta s u < 8 := by rw [delta];split;exact (date_bound ..).1;decide
  have hg : g e = autoIndex e := (auto_index e).1.symm
  have hd : g e*(65536-u)+autoIndex e*u = 65536*autoIndex e := by
    rw [hg,← mul_add,Nat.sub_add_cancel (by omega),mul_comm]
  rw [addr,show 65535=2^16-1 by rfl,Nat.and_two_pow_sub_one_eq_mod,expo,← Int.natCast_mul,abs_eq_max_neg]
  unfold N at ha hb
  omega

def amplitude (s u : ℕ) : ZMod calendar.q :=
  if s=0 then (256:ZMod calendar.q)⁻¹ else dateTable s u * (256:ZMod calendar.q)⁻¹

def entry (s e u : ℕ) : R := Compact.mono (expo s e u) (amplitude s u)
def lutRef (s e : ℕ) : R := ∑ u : Fin 256, entry s e u

def lutWord (m s u : ℕ) := if s≠0 ∧ dateTable s u = 0 then 0 else invW m

theorem amp_rep (hm : m ∈ towers false) (s u : ℕ) :
    Rep m (lutWord m s u) (PackedRing.cast false hm (amplitude s u)) := by
  have h := (invW_spec hm).1
  by_cases he : s=0
  · simp only [lutWord,amplitude,he,ne_eq,not_true_eq_false,false_and,ite_false,ite_true];exact h
  have ha := (date_bound s u).2 he
  rw [amplitude,ite_eq_right he,lutWord]
  rcases (show dateTable s u = 0 ∨ dateTable s u = 1 by omega) with hu|hu
  · erw [ite_eq_left ⟨he,hu⟩,hu,Nat.cast_zero,zero_mul,map_zero]
    exact ⟨pos (valid hm),Nat.cast_zero⟩
  · rw [ite_eq_right (by omega),hu,Nat.cast_one,one_mul];exact h

theorem lut_ref (s : Fin date.depth) (e r j : ℕ) :
    lut date s e r j = negacyclicMul (lutRef s e) (Compact.gad calendar r j) := by
  rw [lut,lutRef]
  refine congrArg (fun x : R => negacyclicMul x (Compact.gad calendar r j)) ?_
  change (∑ u : Fin 256, if s.val+1=2 then
    Compact.mono (g e*(65536-u.val)) ((date.lookup s u:ZMod calendar.q)*(256:ZMod calendar.q)⁻¹)
    else Compact.mono (g e*(65536-u.val)+date.lookup s u) ((256:ZMod calendar.q)⁻¹)) = _
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [lookup_date s u.isLt,entry,expo,delta,amplitude]
  have hs : s.val < 2 := s.isLt
  split_ifs <;> first | rfl | omega

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
