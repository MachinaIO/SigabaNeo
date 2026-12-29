import SigabaNeoStd.Circuit.Direct.Arrays
import SigabaNeoStd.Circuit.Direct.Facts

/-! A secret address is an input bus, never an instruction to the host.
Only representable rows are compared. The public size test also keeps
scoring a small table independent of the magnitude of two to the address width. -/
namespace SigabaNeo.Circuit.Direct
open Block
set_option autoImplicit false

def reachable (n d : Nat) := if n.log2 < d then n else min n (2^d)

theorem reachable_eq (n d : Nat) : reachable n d = min n (2^d) := by
  unfold reachable
  split
  · rename_i h
    exact (min_eq_left (Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
      (Nat.pow_le_pow_right (by decide : 0 < 2) h))).symm
  · rfl

def gatherRoute (w d j : Nat) : Route :=
  append d (pins 0) (append d (literal j) (pins (d+j*w)))

def gatherRow (w d : Nat) : Block :=
  seq (pair 1 (seq (wire w) (Block.eq d)) (pair w (wire (w+2*d)) (wire 0))) (mux w)

/-- LSB-first address followed by the rows. An out-of-range address
rejects before any write. The flag is redundant when every address fits. -/
def gather (n w d : Nat) : Kernel :=
  let read := fold (reachable n d) w (constant 0) (gatherRoute w d) (gatherRow w d)
  ⟨read, if n ≠ 0 ∧ n.log2 ≥ d then none else some (binary d (lt d) (wire 0) (constant n))⟩

theorem gather_valid {d k : Nat} (n w : Nat) (x : Bus) (hk : k < 2^d)
    (addr : ∀ i < d, x i = k.testBit i) :
    (gather n w d).valid.all (fun b => b.run x 0) = decide (k < n) := by
  unfold gather
  dsimp only
  split
  · rename_i h
    have hkn := hk.trans_le ((Nat.le_log2 h.1).mp h.2)
    rw [decide_eq_true hkn]
    rfl
  · rename_i h
    have hlt : n < 2^d := by
      by_cases hn : n = 0
      · exact hn.symm ▸ Nat.two_pow_pos d
      · exact Nat.lt_of_not_ge (fun he => h ⟨hn,(Nat.le_log2 hn).mpr he⟩)
    change (binary d (lt d) (wire 0) (constant n)).run x 0 = _
    rw [binary_run,wire_id,constant_run]
    exact lt_bit _ hk hlt (fun i hi => (append_left hi).trans (addr i hi))
      (fun i _ => append_right d i)

theorem gather_row {w d j k : Nat} (x y : Bus) (hj : j < 2^d) (hk : k < 2^d)
    (addr : ∀ i < d, x i = k.testBit i) (i : Nat) (hi : i < w) :
    (gatherRow w d).run (append w y (Pin.read x ∘ gatherRoute w d j)) i =
      if k = j then x (d+(j*w+i)) else y i := by
  let z := append w y (Pin.read x ∘ gatherRoute w d j)
  have cmp : (Block.eq d).run ((wire w).run z) 0 = decide (k = j) := by
    apply eq_bit _ hk hj
    · intro l hl
      rw [wire_at,show z (w+l) = _ from append_right w l,gatherRoute,append_read,
        append_left hl,pin_read]
      simpa using addr l hl
    · intro l hl
      rw [wire_at,show z (w+(d+l)) = _ from append_right w (d+l),gatherRoute,append_read,
        append_right,append_read,append_left hl,literal_read]
  change (gatherRow w d).run z i = _
  rw [gatherRow,seq_run,mux_bit _ _ hi,pair_run,seq_run,pair_run,append_left (by decide : 0 < 1),
    cmp,Nat.add_assoc 1 w i,append_right,append_right,append_left hi,
    append_right,wire_id,wire_at]
  have get : z (w+2*d+i) = x (d+(j*w+i)) := by
    rw [show w+2*d+i = w+(d+(d+i)) by omega]
    unfold z
    rw [append_right,gatherRoute,append_read,append_right,append_read,append_right,pin_read]
    simp only [Nat.add_assoc]
  rw [get,show z i = y i from append_left hi]
  simp only [decide_eq_true_eq]

theorem gather_data {d k n : Nat} (w : Nat) (x : Bus) (hk : k < 2^d)
    (addr : ∀ i < d, x i = k.testBit i) (hn : k < n) (i : Nat) (hi : i < w) :
    (gather n w d).data.run x i = x (d+(k*w+i)) := by
  let P := fun j (y : Bus) => k < j → y i = x (d+(k*w+i))
  have h : P (reachable n d) ((gather n w d).data.run x) := by
    apply fold_invariant _ w (constant 0) (gatherRoute w d) (gatherRow w d) x P
    · exact fun h => (Nat.not_lt_zero k h).elim
    intro j hj y hy h
    rw [reachable_eq] at hj
    rw [gather_row x y (lt_min_iff.mp hj).2 hk addr i hi]
    split
    · subst j
      rfl
    · exact hy (by omega)
  exact h (by rw [reachable_eq]; exact lt_min hn hk)

/-- Sizes of the actual installed read and check circuits, even on rejected indices. -/
theorem gather_read_work (n w d : Nat) :
    (gather n w d).data.work = reachable n d * (7*d + 4*w) := by
  have row : (gatherRow w d).work = 7*d + 4*w := by
    change 0 + (d*5 + (0+d*2)) + (0+0) + w*4 = _
    omega
  change 0 + reachable n d * (gatherRow w d).work = _
  rw [row,Nat.zero_add]

theorem gather_work (n w d : Nat) :
    (gather n w d).work =
      reachable n d * (7*d + 4*w) + (if n ≠ 0 ∧ n.log2 ≥ d then 0 else 10*d+1) := by
  rw [Kernel.work,gather_read_work]
  have check : (binary d (lt d) (wire 0) (constant n)).work = 10*d+1 := by
    change (0+0) + ((sub d).work + 1) = _
    rw [sub_work,Nat.zero_add]
  unfold gather
  dsimp only
  split <;> simp only [Option.map_none,Option.getD_none,Option.map_some,Option.getD_some,check]

/-- Widen with zeros. On a narrowing write the discarded bits have to
be zero. This check has its own physical data path, billed by Kernel.work. -/
def gatherTo (n w d v : Nat) : Kernel :=
  let k := gather n w d
  let check := seq k.data (seq (wire v) (inv (any (w-v))))
  let ok := if v < w then some (match k.valid with
    | none => check
    | some valid => band valid check) else k.valid
  ⟨pair w k.data (constant 0),ok⟩

theorem upper_zero {w v a : Nat} (hv : v < w) (ha : a < 2^w) (x : Bus)
    (hx : ∀ j < w, x j = a.testBit j) :
    (seq (wire v) (inv (any (w-v)))).run x 0 = decide (a < 2^v) := by
  have hlt : a >>> v < 2^(w-v) := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
      ← pow_add,Nat.sub_add_cancel hv.le]
    exact ha
  rw [seq_run,inv_bit,any_bit _ hlt]
  · rw [Nat.shiftRight_eq_div_pow]
    by_cases h : a < 2^v
    · simp [h,Nat.div_eq_of_lt h]
    · have hn := mt (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos v)).mp h
      rw [decide_eq_true hn,decide_eq_false h]; rfl
  · intro i hi
    rw [wire_at,Nat.testBit_shiftRight,hx _ (by omega)]

theorem gatherTo_valid (n w d v : Nat) (x : Bus) :
    (gatherTo n w d v).valid.all (fun b => b.run x 0) =
      ((gather n w d).valid.all (fun b => b.run x 0) &&
        decide (bits w ((gather n w d).data.run x) < 2^v)) := by
  let y := (gather n w d).data.run x
  have h := bits_lt w y
  unfold gatherTo
  dsimp only
  split
  · rename_i hv
    have e := upper_zero hv h y (fun _ hi => (bits_at _ hi).symm)
    cases (gather n w d).valid with
    | none => exact e
    | some b =>
      change (band b _).run x 0 = (b.run x 0 && _)
      rw [band_bit,seq_run]
      exact congrArg (b.run x 0 && ·) e
  · rename_i hv
    have hb := h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hv))
    rw [decide_eq_true hb,Bool.and_true]

theorem gatherTo_data (n w d v : Nat) (x : Bus)
    (h : bits w ((gather n w d).data.run x) < 2^v) :
    bits v ((gatherTo n w d v).data.run x) = bits w ((gather n w d).data.run x) := by
  apply bits_nat h
  intro i _
  simp only [gatherTo,pair_run,constant_run]
  by_cases hi : i < w
  · rw [append_left hi,bits_at _ hi]
  · rw [append,ite_eq_right hi,Nat.testBit_lt_two_pow
      ((bits_lt w _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)))]
    simp

theorem gatherTo_work (n w d v : Nat) :
    (gatherTo n w d v).work = (gather n w d).work +
      if v < w then reachable n d * (7*d + 4*w) + 3*(w-v) + 1 +
        (if (gather n w d).valid.isSome then 2 else 0) else 0 := by
  rw [← gather_read_work]
  unfold gatherTo
  generalize gather n w d = k
  have check : (seq k.data (seq (wire v) (inv (any (w-v))))).work =
      k.data.work + 3*(w-v) + 1 := by
    change k.data.work + (0 + ((0 + (w-v)*3) + 1)) = _
    omega
  dsimp only
  split
  · cases ha : k.valid with
    | none =>
      simp only [Kernel.work,ha,Option.map_none,Option.getD_none,Option.map_some,Option.getD_some,
        Option.isSome_none,Bool.false_eq_true,↓reduceIte,check]
      change (k.data.work+0) + _ = _
      omega
    | some b =>
      simp only [Kernel.work,ha,Option.map_some,Option.getD_some,Option.isSome_some,↓reduceIte]
      change (k.data.work+0) + ((b.work + (seq k.data (seq (wire v) (inv (any (w-v))))).work)
         + 1 + 1) = _
      rw [check]
      omega
  · change k.data.work + 0 + _ = k.data.work + _ + 0
    simp

end SigabaNeo.Circuit.Direct
