import SigabaNeoStd.Circuit.Direct.Correct
import SigabaNeoStd.Circuit.Direct.Matrix
import SigabaNeoStd.Lattices.PKE.Regev.Impl.CBD

/-! The direct centered binomial sampler computes the difference modulo
2^w, including when either population count itself overflows. -/
namespace SigabaNeo.Lattices.PKE.Regev
open SigabaNeo.Circuit.Direct SigabaNeo.Circuit.Direct.Block
set_option autoImplicit false

theorem popcount_bit (w n : Nat) (x : Bus) (bs : List Bool)
    (hx : ∀ j < n, x j = bs.getD j false) (i : Nat) (hi : i < w) :
    (popcount w n).run x i = (ones (bs.take n)).testBit i := by
  let route := fun t => append 1 (pins t) (literal 0)
  let step := fun (s : Signals) (t : Nat) =>
    (add w).evaluate (append w s.read (Pin.read x ∘ route t))
  let acc := fun t => (List.range t).foldl step ((constant 0).evaluate x)
  have inv (t : Nat) (ht : t ≤ n) (l : Nat) (hl : l < w) :
      (acc t).read l = (ones (bs.take t)).testBit l := by
    induction t generalizing l with
    | zero => simp [acc,ones,constant,literal,evaluate,Pin.read]
    | succ t ih =>
      have a : acc (t+1) = step (acc t) t := by simp [acc,List.range_succ,List.foldl_append]
      rw [a,CBDTM.ones_take_succ]
      let u := append w (acc t).read (Pin.read x ∘ route t)
      change (add w).run u l = _
      refine add_low _ _ _ ?_ ?_ _ hl
      · intro j hj
        simpa [u,append,hj] using ih (by omega) j hj
      intro j hj
      rw [show u (w+j) = (Pin.read x ∘ route t) j by simp [u,append]]
      have hh : SigabaNeo.Tape.hd (bs.drop t) = bs.getD t false := by
        simp [SigabaNeo.Tape.hd,List.getD]
      rw [hh,← hx _ ht]
      cases j with
      | zero => simp [route,append,pins,Pin.read]; cases x t <;> rfl
      | succ j => cases h : x t <;> simp [route,append,literal,Pin.read,Nat.testBit_succ]
  exact inv n (Nat.le_refl _) i hi

private theorem diff (a b w : Nat) :
    (a%2^w+2^w-b%2^w)%2^w = (((a : Int) - b) % (2^w : Int)).toNat := by
  have hb := Nat.mod_lt b (Nat.two_pow_pos w)
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),
    Int.natCast_emod,Int.natCast_sub (by omega)]
  simp only [Int.natCast_add,Int.natCast_emod,Int.natCast_pow,Int.cast_ofNat_Int]
  rw [Int.sub_emod (a : Int) b,show ((a : Int) % 2^w + 2^w - (b : Int) % 2^w) =
    ((a : Int)%2^w-(b : Int)%2^w) + 1 * 2^w by ring,Int.add_mul_emod_self_right]

theorem cbd_bit (m w eta : Nat) (cs : List Bool) (x : Bus)
    (hx : ∀ j < m*(eta+eta), x j = cs.getD j false)
    (k : Nat) (hk : k < m) (i : Nat) (hi : i < w) :
    (cbd m w eta).run x (k*w+i) =
      (cbdValue w eta ((cs.drop (k*(eta+eta))).take (eta+eta))).testBit i := by
  rw [cbd,batch_at _ _ _ k hk i hi]
  let base := k*(eta+eta)
  let bs := cs.drop base
  let a := ones (bs.take eta)
  let b := ones ((bs.drop eta).take eta)
  let y := Pin.read x ∘ pins (2*k*eta)
  let z := append w ((popcount w eta).run y) ((popcount w eta).run (fun j => y (eta+j)))
  have bound : base+(eta+eta) ≤ m*(eta+eta) := by
    simpa only [base,Nat.succ_mul] using Nat.mul_le_mul_right (eta+eta) hk
  have eq (j : Nat) (hj : j < eta+eta) : y j = bs.getD j false := by
    change x (2*k*eta+j) = _
    rw [show 2*k*eta = base by unfold base;ring,hx _ (by omega)]
    simp [bs,List.getD]
  have subeq : (sub w).run z = (a%2^w+2^w-b%2^w).testBit := by
    rw [sub_exact (BitVec.ofNat w a) (BitVec.ofNat w b) z]
    · rfl
    · intro j
      simp only [z,append,j.isLt,↓reduceIte,BitVec.getLsbD,BitVec.toNat_ofNat,
        Nat.testBit_mod_two_pow]
      exact popcount_bit w eta y bs (fun l hl => eq l (by omega)) j j.isLt
    · intro j
      simp only [z,append,show ¬ w+j.val < w by omega,↓reduceIte,Nat.add_sub_cancel_left,
        BitVec.getLsbD,BitVec.toNat_ofNat,Nat.testBit_mod_two_pow,decide_eq_true j.isLt,Bool.true_and]
      refine popcount_bit w eta _ (bs.drop eta) ?_ j j.isLt
      intro l hl
      rw [eq _ (by omega)]
      simp [List.getD]
  change (sub w).run z i = (cbdValue w eta (bs.take (eta+eta))).testBit i
  rw [subeq,cbdValue,List.take_take,min_eq_left (by omega),List.drop_take,
    Nat.add_sub_cancel_left,List.take_take,min_self]
  change _ = (((a : Int)-b)%(2^w : Int)).toNat.testBit i
  rw [← diff,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

private theorem read_word (w v : Nat) (x : Bus) (hv : v < 2^w)
    (eq : ∀ i < w, x i = v.testBit i) : bits w x = v := by
  have h : (List.range w).map x = (List.range w).map v.testBit := by
    apply List.map_congr_left
    exact fun i hi => eq i (List.mem_range.mp hi)
  have e := congrArg (List.foldr (fun (b : Bool) a => b.toNat + 2*a) (0 : Nat)) h
  simp only [List.foldr_map] at e
  exact e.trans ((bits_testBit w v).trans (Nat.mod_eq_of_lt hv))

theorem certified_cbd (m w eta : Nat) : Certified CBD [m,w,eta] := by
  refine ⟨⟨cbd m w eta,none⟩,rfl,?_⟩
  intro xs cs hx hc
  let x := fun j => cs.getD j false
  let a := fun k => cbdValue w eta ((cs.drop (k*(eta+eta))).take (eta+eta))
  change some [(List.range m).map (fun k =>
    bits w (fun i => (cbd m w eta).run x (0+k*w+i)))] = some [(List.range m).map a]
  congr 2
  apply List.map_congr_left
  intro k hk
  apply read_word
  · unfold a cbdValue
    have hp : (0 : Int) < 2 ^ w := by positivity
    apply (Int.toNat_lt (Int.emod_nonneg _ hp.ne')).mpr
    push_cast
    exact Int.emod_lt_of_pos _ hp
  intro i hi
  rw [Nat.zero_add]
  exact cbd_bit m w eta cs x (fun _ _ => rfl) k (List.mem_range.mp hk) i hi

end SigabaNeo.Lattices.PKE.Regev
