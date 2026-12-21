import PE.ExpLUT.Practical.PackedEval.Machine

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

/-- Match the early exit on a zero gadget weight. The positive sign
occurs on the month/day packages and the negative sign on helpers. -/
def payloadInstruction (positive : Bool) (s : Buffer) (m i e j move old : ℕ) :=
  let w := weight (j%30) m
  if w=0 then old else
    let v := if j<30 then s m (source i (autoIndex e)) else 1
    let x := moveWord m (mul64 m v w) i move
    if positive then plus m old x else minus m old x

theorem payload_call (s v : Buffer) (e j move i : ℕ) (sign : Bool)
    (hm : m ∈ towers false) (hv : v m i<m) :
    payloadInstruction sign s m i e j move (v m i) =
      (if sign then add else sub) v (moveSlots (payloadSlots s e j) move) m i := by
  by_cases h : weight (j%30) m=0
  · have hz : moveWord m 0 i move = 0 := by
      rw [moveWord];split
      · rfl
      · rw [mul64_eq (valid hm) (by decide) (twiddle_rep (valid hm) _).fit,zero_mul,Nat.zero_mod]
    cases sign <;> simp only [payloadInstruction,payloadSlots,payloadWord,moveSlots,h,ite_true,
      Bool.false_eq_true,ite_false,hz,sub,add,plus,minus,cut] <;> split_ifs <;> omega
  · cases sign <;> simp only [payloadInstruction,payloadSlots,payloadWord,moveSlots,ite_eq_right h,
      Bool.false_eq_true,ite_false,ite_true,sub,add]

theorem delta_mask (k : ℕ) :
    decide (k &&& 1=0) = decide (k%2=0) := by
  rw [show k &&& 1 = k%2 from Nat.and_two_pow_sub_one_eq_mod k 1]

theorem root_symbol (q : Query) (hp : p<2) :
    let month := (q.x ⟨0,by decide⟩).val
    let day := (q.x ⟨1,by decide⟩).val
    month<32 ∧ day<32 ∧ symbol q p = (if p=0 then month else day) ∧
    8*symbol q p < 256 := by
  have hm : (q.x ⟨0,by decide⟩).val<32 := (q.x ⟨0,by decide⟩).isLt
  have hd : (q.x ⟨1,by decide⟩).val<32 := (q.x ⟨1,by decide⟩).isLt
  refine ⟨hm,hd,?_,?_⟩
  · interval_cases p <;> rfl
  · unfold symbol;split
    · rename_i h;have hq : (q.x ⟨p,h⟩).val<32 := (q.x ⟨p,h⟩).isLt;omega
    · decide

theorem dates (month day : ℕ) :
    predicate month day = 0 ↔
      month=1 ∧ 15≤day ∧ day≤31 ∨ month=2 ∧ 1≤day ∧ day≤29 ∨ month=3 ∧ 1≤day ∧ day≤15 := by
  have h : dateTable 0 (8*month) =
      (if month=1 then 2 else if month=2 then 5 else if month=3 then 1 else 6) := by
    simp only [dateTable,ite_true,show 8*month%8=0 by omega,
      show 8*month/8=month by omega,ne_eq,not_true_eq_false,ite_false]
  rw [predicate,h]
  have hu (z : ℕ) (hz : z<8) : dateTable 1 (8*day+z) =
      if 6≤z ∨ day<1 ∨ day>(if z<3 then 31 else 34-z) ∨ ((z=0 ∨ z=2) ∧ day<15) ∨
        ((z=0 ∨ z=1) ∧ 15<day) then 1 else 0 := by
    rw [dateTable,ite_eq_right one_ne_zero,show (8*day+z)%8=z by omega,
      show (8*day+z)/8=day by omega]
  clear h
  split_ifs <;> rw [hu _ (by decide)] <;> norm_num <;> omega

theorem package_guard (hp : p<32) :
    (shift p=0 ∧ p<2) ∨
    (0<shift p ∧ shift p<256 ∧ rank (shift p)<45 ∧ rank (256-shift p)<45 ∧
      g (shift p) % 2 = 1 ∧ g (shift p)<65536) := by
  by_cases h : p<2
  · exact .inl ⟨(shift_ok hp).1.mpr h,h⟩
  obtain ⟨he,hf⟩ := (shift_ok hp).2.2 (by omega)
  obtain ⟨ha,hb,_⟩ := (good_helper _).mp he
  right
  refine ⟨ha,hb,(rank_ok he).1,(rank_ok hf).1,?_,?_⟩ <;> rw [g_eq] <;> omega

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
