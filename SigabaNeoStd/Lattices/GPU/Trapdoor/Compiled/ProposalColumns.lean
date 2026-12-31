import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.LiftGrid
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttPair
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Handoff
import SigabaNeoStd.Lattices.GPU.Trapdoor.Arrays

/-!
# Transformed columns of a lifted proposal for every supported profile

`lift_kernel` stores one or two parts of each proposal coordinate. A
profile with two components interleaves them, so polynomial `r` of part
`j` is row `r*components+j` of each residue array. The forward grid of
`propose` in `cuda/mp12.cu` transforms all of these rows in place for
both primes. `Columns` records the transformed rows of one prime. The
cached public product and the image product read the same rows.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.ImageProduct
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile Transform
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

variable {base w : ℕ} {v dst : Buffer} {M N : Mem} {p : Generated.Coordinates w}

/-- Part `j` of a proposal as `lift_kernel` stores it for the modulus `q`. Part zero
is the whole coordinate or its low bits. Part one is the high bits. -/
def part (base q j : ℕ) {w : ℕ} (p : Generated.Coordinates w) : Generated.Coordinates w :=
  if j = 0 then Lifting.storedLow base q p else Lifting.storedHigh base q p

theorem part_zero (base q : ℕ) (p : Generated.Coordinates w) :
    part base q 0 p = Lifting.storedLow base q p := ite_eq_left rfl

theorem part_one (base q : ℕ) (p : Generated.Coordinates w) :
    part base q 1 p = Lifting.storedHigh base q p := ite_eq_right (by decide)

/-- The polynomials of part `j` modulo `q`, as the forward transform loads them. -/
abbrev column (base q j : ℕ) (p : Generated.Coordinates w) :
    Fin 136 ⊕ Fin w → Negacyclic (ZMod q) 1024 :=
  readMod (ι := Fin 136 ⊕ Fin w) (N := 1024) q (part base q j p)

/-- Number of rows of one residue array that hold a lifted proposal. -/
abbrev rows (base w : ℕ) := (136+w)*Lifting.components base

/-- The forward rows of one prime. Polynomial `r` of part `j` occupies row
`r*components+j`, so the parts of a polynomial are adjacent columns of a matrix with
`136+w` rows. -/
def Columns (base w : ℕ) (v : Buffer) (M : Mem) {q : ℕ} [Fact q.Prime] (a : Transform.Table q)
    (p : Generated.Coordinates w) : Prop :=
  ∀ (r : Fin (136+w)) (j : ℕ), j < Lifting.components base → ∀ k : Fin 1024,
    v.initialized M 4 ((r.val*Lifting.components base+j)*1024+k.val)
      (a.transform (column base q j p (finSumFinEquiv.symm r)) k).val

/-- Both residue arrays after `lift_kernel`. This is the conclusion of
`Lift.Grid.stored` for the order of the proposal array. -/
def Lifted (base w : ℕ) (dst : Buffer) (M : Mem) (p : Generated.Coordinates w) : Prop :=
  ∀ i : Fin (Lift.Grid.words w),
    dst.initialized M 4 (Lift.Grid.position base i.val 0)
      (Lifting.storedLow base Recovery.q p (outputOrder w i)).toNat ∧
    dst.initialized M 4 (Lift.Grid.position base i.val 0+WorkLayout.pitch base w)
      (Lifting.storedLow base Recovery.aux p (outputOrder w i)).toNat ∧
    (¬Lifting.components base = 1 →
      dst.initialized M 4 (Lift.Grid.position base i.val 1)
        (Lifting.storedHigh base Recovery.q p (outputOrder w i)).toNat ∧
      dst.initialized M 4 (Lift.Grid.position base i.val 1+WorkLayout.pitch base w)
        (Lifting.storedHigh base Recovery.aux p (outputOrder w i)).toNat)

/-- The launch of the compiled lift entry of any supported profile on the words of a
proposal leaves both residue arrays. -/
theorem lifted {src : Buffer} {heap : List Alloc} {f : ℕ → ℤ}
    (h : Lift.Grid.Input base w src dst heap f) (hv : ∀ i, f i.val = p (outputOrder w i)) :
    ∃ z, Result (Lift.Grid.machine base w src dst heap) z ∧ Lifted base w dst z.mem p :=
  Lift.Grid.stored h hv

theorem components_le (base : ℕ) : Lifting.components base ≤ 2 := by
  unfold Lifting.components
  split <;> omega

theorem components_pos (base : ℕ) : 0 < Lifting.components base := by
  unfold Lifting.components
  split <;> omega

theorem rows_le (base : ℕ) (hw : w ≤ 60) : rows base w ≤ 392 := by
  have h := Nat.mul_le_mul (show 136+w ≤ 196 by omega) (components_le base)
  exact h

/-- Every stored part is a canonical residue of both primes. -/
theorem part_lt {j q : ℕ} (hj : j < Lifting.components base) (hl : Recovery.aux ≤ q)
    (hq : q < 2^31) {x : ZV (flatRows (Fin 136 ⊕ Fin w) 1024)} {i}
    (hp : |x i| ≤ Lifting.proposal base) : ∃ m < q, part base q j x i = (m : ℤ) := by
  have ha : (2:ℕ)^30 ≤ Recovery.aux := by decide
  by_cases hc : Lifting.components base = 1
  · obtain rfl : j = 0 := by omega
    refine ⟨_,(Lifting.kept_residue hc hp hl hq).2,?_⟩
    simp only [part,Lifting.storedLow,hc,↓reduceIte]
  · by_cases h0 : j = 0
    · subst h0
      refine ⟨Lifting.low base (x i),by have := Lifting.low_lt base (x i); omega,?_⟩
      simp only [part,Lifting.storedLow,hc,↓reduceIte]
    · refine ⟨_,(Lifting.high_residue hp (by omega) hq).2,?_⟩
      simp only [part,h0,↓reduceIte,Lifting.storedHigh]

/-- The word of a stored part is the canonical value of its residue class. -/
theorem part_val {j q : ℕ} (hj : j < Lifting.components base) (hl : Recovery.aux ≤ q)
    (hq : q < 2^31) {x : ZV (flatRows (Fin 136 ⊕ Fin w) 1024)} {i}
    (hp : |x i| ≤ Lifting.proposal base) :
    (part base q j x i).toNat = ((part base q j x i : ℤ) : ZMod q).val := by
  obtain ⟨m,hm,e⟩ := part_lt hj hl hq hp
  rw [e,Int.toNat_natCast,Int.cast_natCast,ZMod.val_natCast_of_lt hm]

private theorem coefficient {q : ℕ} (x : ZV (flatRows (Fin 136 ⊕ Fin w) 1024))
    (r : Fin (136+w)) (k : Fin 1024) :
    (readMod (ι := Fin 136 ⊕ Fin w) (N := 1024) q x (finSumFinEquiv.symm r)).coeffs k =
      ((x (outputOrder w (finProdFinEquiv (r,k))) : ℤ) : ZMod q) := by
  simp only [outputOrder,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.prodCongr_apply,
    Prod.map_apply,Equiv.refl_apply]
  rfl

/-- The word of row `r*components+j` of the first residue array. -/
theorem position_eq (base : ℕ) {r k j : ℕ} (hk : k < 1024) (hj : j < Lifting.components base) :
    Lift.Grid.position base (k+1024*r) j = (r*Lifting.components base+j)*1024+k := by
  by_cases hc : Lifting.components base = 1
  · rw [Lift.Grid.position_whole hc,hc]
    omega
  · rw [Lift.Grid.position_split hc,Lift.Grid.Split.two hc]
    omega

/-- The stored word of part `j` at a row of the first array, as a field element. -/
private theorem word {q : ℕ} {m : Mem} {a : Buffer} {off : ℕ}
    (hl : Recovery.aux ≤ q) (hq : q < 2^31) (hp : ∀ i, |p i| ≤ Lifting.proposal base)
    (r : Fin (136+w)) {j : ℕ} (hj : j < Lifting.components base) (k : Fin 1024)
    (h : a.initialized m 4 (off+Lift.Grid.position base (finProdFinEquiv (r,k)).val j)
      (part base q j p (outputOrder w (finProdFinEquiv (r,k)))).toNat) :
    a.initialized m 4 (off+((r.val*Lifting.components base+j)*1024+k.val))
      ((column base q j p (finSumFinEquiv.symm r)).coeffs k).val := by
  rw [coefficient,← part_val hj hl hq (hp _),← position_eq base k.isLt hj]
  exact h

/-- The stored words of both residue arrays in the order of the transform rows. -/
theorem Lifted.words (h : Lifted base w dst M p) (hp : ∀ i, |p i| ≤ Lifting.proposal base)
    (r : Fin (136+w)) {j : ℕ} (hj : j < Lifting.components base) (k : Fin 1024) :
    dst.initialized M 4 ((r.val*Lifting.components base+j)*1024+k.val)
      ((column base 2013265921 j p (finSumFinEquiv.symm r)).coeffs k).val ∧
    dst.initialized M 4
      (WorkLayout.pitch base w+((r.val*Lifting.components base+j)*1024+k.val))
      ((column base 1811939329 j p (finSumFinEquiv.symm r)).coeffs k).val := by
  obtain ⟨l₀,l₁,high⟩ := h (finProdFinEquiv (r,k))
  have main := word (q := 2013265921) (m := M) (a := dst) (off := 0) (by decide) (by decide)
    hp r hj k
  have aux := word (q := 1811939329) (m := M) (a := dst) (off := WorkLayout.pitch base w)
    (by decide) (by decide) hp r hj k
  simp only [Nat.zero_add] at main
  by_cases h0 : j = 0
  · subst h0
    refine ⟨main ?_,aux ?_⟩
    · rw [part_zero]
      exact l₀
    · rw [part_zero,Nat.add_comm]
      exact l₁
  · have hc : ¬Lifting.components base = 1 := by omega
    obtain rfl : j = 1 := by have := components_le base; omega
    obtain ⟨h₀,h₁⟩ := high hc
    refine ⟨main ?_,aux ?_⟩
    · rw [part_one]
      exact h₀
    · rw [part_one,Nat.add_comm]
      exact h₁

private theorem split (base : ℕ) (R : Fin (rows base w)) :
    R.val/Lifting.components base < 136+w ∧
    R.val%Lifting.components base < Lifting.components base ∧
    R.val/Lifting.components base*Lifting.components base+R.val%Lifting.components base =
      R.val := by
  have pos := components_pos base
  refine ⟨(Nat.div_lt_iff_lt_mul pos).mpr R.isLt,Nat.mod_lt _ pos,?_⟩
  rw [Nat.mul_comm]
  exact Nat.div_add_mod _ _

/-- The actual forward grid over all rows of both residue arrays. Its sources are the
words that the lift left. The second array starts one workspace stride after the
first. -/
theorem forward (h : Lifted base w v M p) (hp : ∀ i, |p i| ≤ Lifting.proposal base)
    (n : Ntt.Pair (rows base w)) (ok : n.Ready true)
    (lo : v.Feeds M n.lo.src (n.start true) 4 (rows base w*1024) 0 0)
    (hi : v.Feeds M n.hi.src (n.start true) 4 (rows base w*1024)
      (WorkLayout.pitch base w) 0) :
    ∃ s, Result (Ntt.machine (rows base w) 2 n.packed n.heap true) s ∧
      Columns base w n.lo.dst s.mem mainTable p ∧
      Columns base w n.hi.dst s.mem auxTable p := by
  let c := Lifting.components base
  let x (q : ℕ) (R : Fin (rows base w)) : Negacyclic (ZMod q) 1024 :=
    column base q (R.val%c) p (finSumFinEquiv.symm ⟨R.val/c,(split base R).1⟩)
  have inside (R : Fin (rows base w)) (k : Fin 1024) : R.val*1024+k.val < rows base w*1024 := by
    have := R.isLt
    have := k.isLt
    have := Nat.mul_le_mul_right 1024 (show R.val+1 ≤ rows base w by omega)
    omega
  obtain ⟨s,run,main,aux⟩ := Ntt.Pair.forward ok (x 2013265921) (x 1811939329)
    (fun R k => by
      obtain ⟨hr,hj,e⟩ := split base R
      have a := (h.words hp ⟨R.val/c,hr⟩ hj k).1
      rw [e] at a
      exact lo.atZero (inside R k) a)
    (fun R k => by
      obtain ⟨hr,hj,e⟩ := split base R
      have a := (h.words hp ⟨R.val/c,hr⟩ hj k).2
      rw [e] at a
      exact hi.tail (inside R k) a)
  have row (r : Fin (136+w)) {j : ℕ} (hj : j < c) : r.val*c+j < rows base w := by
    have := Nat.mul_le_mul_right c (show r.val+1 ≤ 136+w from r.isLt)
    change r.val*c+j < (136+w)*c
    rw [Nat.succ_mul] at this
    omega
  have back (q : ℕ) (r : Fin (136+w)) {j : ℕ} (hj : j < c) :
      x q ⟨r.val*c+j,row r hj⟩ = column base q j p (finSumFinEquiv.symm r) := by
    have pos : 0 < c := components_pos base
    have d : (r.val*c+j)/c = r.val := by
      rw [Nat.mul_comm,Nat.mul_add_div pos,Nat.div_eq_of_lt hj,Nat.add_zero]
    have m : (r.val*c+j)%c = j := by
      rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
    simp only [x,d,m]
  refine ⟨s,run,fun r j hj k => ?_,fun r j hj k => ?_⟩
  · have a := main ⟨r.val*c+j,row r hj⟩ k
    rw [back _ r hj] at a
    exact a
  · have a := aux ⟨r.val*c+j,row r hj⟩ k
    rw [back _ r hj] at a
    exact a

section
variable {q : ℕ} [Fact q.Prime] {a : Transform.Table q}

/-- The same rows seen by a later launch. -/
theorem Columns.transfer (h : Columns base w v M a p)
    (link : v.Feeds M dst N 4 (rows base w*1024) 0 0) : Columns base w dst N a p := by
  intro r j hj k
  have := Nat.mul_le_mul_right (Lifting.components base) (show r.val+1 ≤ 136+w from r.isLt)
  rw [Nat.succ_mul] at this
  have := k.isLt
  exact link.atZero (by change _ < (136+w)*Lifting.components base*1024; omega) (h r j hj k)

/-- The right operand of a product with `136+w` inner rows and one column per part. -/
theorem Columns.operand (h : Columns base w v M a p)
    (link : v.Feeds M dst N 4 (rows base w*1024) 0 0)
    (r : Fin (136+w)) (j : Fin (Lifting.components base)) (k : Fin 1024) :
    dst.initialized N 4 ((r.val*Lifting.components base+j.val)*1024+k.val)
      (a.transform (column base q j.val p (finSumFinEquiv.symm r)) k).val :=
  h.transfer link r j.val j.isLt k

/-- The first 136 polynomials, which the image product multiplies by the secret. -/
theorem Columns.top (h : Columns base w v M a p)
    (link : v.Feeds M dst N 4 (136*Lifting.components base*1024) 0 0)
    (r : Fin 136) (j : Fin (Lifting.components base)) (k : Fin 1024) :
    dst.initialized N 4 ((r.val*Lifting.components base+j.val)*1024+k.val)
      (a.transform (column base q j.val p (.inl r)) k).val := by
  have e := h (finSumFinEquiv (.inl r)) j.val j.isLt k
  rw [Equiv.symm_apply_apply] at e
  have := Nat.mul_le_mul_right (Lifting.components base) (show r.val+1 ≤ 136 from r.isLt)
  rw [Nat.succ_mul] at this
  have := k.isLt
  have := j.isLt
  exact link.atZero (by omega) e

/-- The last `w` polynomials, which the image product adds in the transform domain.
They start `components*136` rows into the array. -/
theorem Columns.bottom (h : Columns base w v M a p)
    (link : v.Feeds M dst N 4 (w*Lifting.components base*1024)
      (136*Lifting.components base*1024) 0)
    (r : Fin w) (j : Fin (Lifting.components base)) (k : Fin 1024) :
    dst.initialized N 4 ((r.val*Lifting.components base+j.val)*1024+k.val)
      (a.transform (column base q j.val p (.inr r)) k).val := by
  have e := h (finSumFinEquiv (.inr r)) j.val j.isLt k
  rw [Equiv.symm_apply_apply] at e
  change v.initialized M 4 (((136+r.val)*Lifting.components base+j.val)*1024+k.val) _ at e
  rw [show ((136+r.val)*Lifting.components base+j.val)*1024+k.val =
    136*Lifting.components base*1024+((r.val*Lifting.components base+j.val)*1024+k.val)
    by ring] at e
  have := Nat.mul_le_mul_right (Lifting.components base) (show r.val+1 ≤ w from r.isLt)
  rw [Nat.succ_mul] at this
  have := k.isLt
  have := j.isLt
  exact link.tail (by omega) e

end

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.ImageProduct
