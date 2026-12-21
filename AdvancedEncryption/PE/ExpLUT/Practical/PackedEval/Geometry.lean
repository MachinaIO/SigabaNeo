import PE.ExpLUT.Practical.PackedRingChecks

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
abbrev R := Compact.R calendar
abbrev Big := Compact.Big calendar
abbrev Mat := Compact.Mat calendar
abbrev Pub := PK calendar
abbrev Cipher := CT calendar
abbrev State := Pair calendar
abbrev RowBuf := ℕ → Buffer
abbrev Grid := ℕ → ℕ → RowBuf

def shift (p : ℕ) := if p < 2 then 0 else if p < 17 then p-1 else (p-16)*16
def helperList := ((List.range 256).drop 1).filter fun e => decide (e<16 ∨ 240<e ∨ e%16=0)
def rank (e : ℕ) := helperList.idxOf e
def g (e : ℕ) := Compact.group calendar e
def pkgAt (t d : ℕ) := 2+t*15+(d-1)

theorem g_eq (e : ℕ) : g e = 1+256*(e%256) := by
  rw [g,← (auto_index _).1,autoIndex,show e &&& 255 = e%256 from Nat.and_two_pow_sub_one_eq_mod e 8]

theorem helper_len : helperList.length = 45 := by decide +kernel
theorem good_helper (e : ℕ) :
    e ∈ helperList ↔ 0 < e ∧ e < 256 ∧ (e<16 ∨ 240<e ∨ e%16=0) := by
  rw [helperList,List.mem_filter,decide_eq_true_eq]
  have hd : (List.range 256).drop 1 = List.range' 1 255 := by decide +kernel
  rw [hd,List.mem_range']
  constructor
  · rintro ⟨⟨j,hj,rfl⟩,h⟩; exact ⟨by omega,by omega,h⟩
  · rintro ⟨ha,hb,h⟩; exact ⟨⟨e-1,by omega,by omega⟩,h⟩

set_option maxHeartbeats 6000000 in
theorem sorted_indices : calendar.helperIndices = helperList.map g := by
  change (calendar.helperExponents.map g).mergeSort = _
  rw [funext g_eq]
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => Nat.le_antisymm) ?_ ?_
    ((List.mergeSort_perm _ _).trans ?_)
  · simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
        (by simp; omega) (by simp; omega)
        (calendar.helperExponents.map (fun e => 1+256*(e%256))))
  · decide +kernel
  · apply List.Perm.map
    decide +kernel

theorem rank_ok (he : e ∈ helperList) :
    rank e < 45 ∧ calendar.helperIndices.idxOf (g e) = rank e ∧
      calendar.helperIndices[rank e]?.getD 1 = g e := by
  have hb := List.idxOf_lt_length_iff.mpr he
  have ha : (helperList.map g).Nodup := by
    rw [show g = _ from funext g_eq]
    decide +kernel
  have ht : rank e < (helperList.map g).length := by rw [List.length_map];exact hb
  have hg : (helperList.map g)[rank e] = g e := by
    rw [List.getElem_map];exact congrArg g (List.getElem_idxOf hb)
  rw [sorted_indices,List.getElem?_eq_getElem ht]
  refine ⟨by rw [←helper_len];exact hb,?_,hg⟩
  exact (congrArg (fun x => (helperList.map g).idxOf x) hg.symm).trans (ha.idxOf_getElem _ ht)

theorem helper_count : helpers calendar = 2700 := by
  rw [helpers,sorted_indices,List.length_map,helper_len];rfl

theorem shift_eq (hp : p < 32) (h : 2 ≤ p) :
    Compact.switchExponent calendar p = shift p := by
  have hc : ∀ p ∈ List.range 32, 2 ≤ p → Compact.switchExponent calendar p = shift p :=
    by decide +kernel
  exact hc p (List.mem_range.mpr hp) h

theorem shift_ok (hp : p < 32) :
    (shift p = 0 ↔ p < 2) ∧ Compact.mask calendar p = g (shift p) ∧
    (2 ≤ p → shift p ∈ helperList ∧ 256-shift p ∈ helperList) := by
  have hz : shift p = 0 ↔ p < 2 := by unfold shift; split_ifs <;> omega
  refine ⟨hz,?_,?_⟩
  · rw [Compact.mask]
    split
    · rename_i h;rw [hz.mpr h,g_eq]
    · rename_i h;rw [shift_eq hp (le_of_not_gt h)];rfl
  · intro h
    rw [good_helper,good_helper];unfold shift;split_ifs <;> omega

theorem offset_ok (hp : p < 32) (hj : j < 60) (hk : k < 60) :
    let z := (p*60+j)*60+k
    Compact.offset calendar p j (k/2) (k%2) = z ∧ z < companions calendar ∧
    z/2/30/60=p ∧ z/2/30%60=j ∧ z/2%30=k/2 ∧ z%2=k%2 := by
  have h := companion_index hp hj hk
  rw [h.1] at h
  exact ⟨(companion_index hp hj hk).1,h.2⟩

theorem radix_pkg (ht : t < 2) (hd : d < 16) (hn : d ≠ 0) :
    pkgAt t d < 32 ∧ 2 ≤ pkgAt t d ∧ shift (pkgAt t d) = d*16^t ∧
      (t = 0 → pkgAt t d = 1+d) ∧ (t = 1 → pkgAt t d = 16+d) := by
  interval_cases t <;> interval_cases d <;> first | contradiction | decide

def dateTable (step u : ℕ) : ℕ :=
  let x := u/8
  let z := u%8
  if step = 0 then
    if z ≠ 0 then 6 else if x=1 then 2 else if x=2 then 5 else if x=3 then 1 else 6
  else
    let last := if z<3 then 31 else 34-z
    if 6≤z ∨ x<1 ∨ x>last ∨ ((z=0 ∨ z=2) ∧ x<15) ∨ ((z=0 ∨ z=1) ∧ 15<x) then 1 else 0

theorem date_bound (t u : ℕ) : dateTable t u < 8 ∧ (t ≠ 0 → dateTable t u ≤ 1) := by
  simp only [dateTable];split_ifs <;> omega

def date : BP calendar where
  depth := 2
  positive := by decide
  bound := by decide
  read i := i
  table i u := ⟨dateTable i u,(date_bound i u).1⟩

def predicate (month day : ℕ) := dateTable 1 (8*day+dateTable 0 (8*month))

local instance : NeZero calendar.ell := ⟨by decide⟩
local instance : NeZero date.depth := ⟨by decide⟩

theorem lookup_date (s : Fin date.depth) (hu : u < 256) :
    date.lookup s u = dateTable s u := by rw [BP.lookup,dite_eq_left (show u < calendar.W from hu)];rfl

theorem date_result (x : Attr calendar) :
    date.result x = predicate (x 0).val (x 1).val := by
  have h₀ : (x 0).val < 32 := (x 0).isLt
  have h₁ : (x 1).val < 32 := (x 1).isLt
  change date.lookup 1 (date.lookup 0 (0+8*(x 0).val)+8*(x 1).val) = _
  rw [zero_add,lookup_date 0 (by omega),lookup_date 1 (by have := (date_bound (0:Fin date.depth) (8*(x 0).val)).1;omega),
    add_comm,predicate];rfl

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
