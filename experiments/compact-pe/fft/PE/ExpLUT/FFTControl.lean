import PE.ExpLUT.FFTShape
import PE.ExpLUT.FFTScan
import PE.ExpLUT.FlatTree

/-!
# Public control of the breadth-first product

The only stored descriptor is a small public exponent. A push stores
the parent exponent at the top of a stack and computes its child's
exponent by rounding up, halving, and adding one. The value 3 is a fixed
point. A pop restores a parent by a single contiguous copy. No array
lookup through a data-dependent index is used.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree

variable {D : Dims} {κ F r v R i j : ℕ} {p : Plan} {e : Env} {s t : Bank D}

structure Bounds (D : Dims) (p : Plan) (e : Env) (r R v : ℕ)
    : Prop extends Room D p e (2^R) where
  level : e "e" = r
  address : e "lgF" = R
  choices : e "choices" = v
  first : 3 ≤ r
  cover : r ≤ 2*v+3
  spare : 2*v+6 ≤ R
  depth : r + FlatTree.depth r + 3 ≤ R
  small : 4*R+6+1 < D.K
  space : 2^R < D.q

theorem Bounds.of_dims {S : ℕ} (hS : 0 < S) (hk : e "K" = (dims S κ).K)
    (hf : e "F" = L S κ) (he : e "e" = ringExp S κ)
    (ha : e "lgF" = Sweep.R S κ) (hc : e "choices" = splits S κ) :
    Bounds (dims S κ) (arena S κ) e (ringExp S κ) (Sweep.R S κ) (splits S κ) := by
  refine ⟨⟨hk,hf,?_⟩,he,ha,hc,?_,?_,le_rfl,?_,signed_room _ _,fits_q _ _⟩
  · rw [span_arena]; unfold L; omega
  · have := addr_lb hS; unfold ringExp; omega
  · unfold ringExp splits; omega
  · have := Sweep.capacity S κ
    have := depth_le (ringExp S κ)
    omega

theorem Bounds.bind (h : Bounds D p e r R v) (x : String) (c : ℕ)
    (h0 : x ∉ ["K","F","e","lgF","choices"] := by decide) :
    Bounds D p (bindVar e x c) r R v := by
  simp at h0
  rcases h0 with ⟨a,b,c',d,f⟩
  exact ⟨h.toRoom.bind x c a b, by simp [bindVar,Ne.symm c',h.level],
    by simp [bindVar,Ne.symm d,h.address],by simp [bindVar,Ne.symm f,h.choices],
    h.first,h.cover,h.spare,h.depth,h.small,h.space⟩

theorem Bounds.length (h : Bounds D p e r R v) : r+1 ≤ 2^R := by
  have := Nat.lt_two_pow_self (n := R)
  have := h.depth
  omega

theorem Bounds.level_small (h : Bounds D p e r R v) : r < D.q :=
  (show r < 2^R from h.length).trans h.space

theorem Bounds.active (h : Bounds D p e r R v) : 8 * FlatTree.width r ≤ 2^R := by
  rw [FlatTree.width,show 8 = 2^3 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := h.depth; omega)

theorem next_bounds (n : ℕ) (hn : 3 ≤ n) : 3 ≤ CoeffFFT.nextExp n ∧ CoeffFFT.nextExp n ≤ n := by
  unfold CoeffFFT.nextExp
  omega

theorem fixed (h : 3 ≤ r) (b i : ℕ) :
    3 ≤ (tier r b i).e ∧ (tier r b i).e ≤ r := by
  induction i with
  | zero => exact ⟨h,le_rfl⟩
  | succ i ih =>
    rw [tier_step]
    have hn := next_bounds _ ih.1
    exact ⟨hn.1,hn.2.trans ih.2⟩

theorem end_exp (h : 3 ≤ r) (b : ℕ) (hi : depth r ≤ i) : (tier r b i).e = 3 :=
  le_antisymm ((stopped r b i).mpr hi) (fixed h b i).1

theorem constant_run {buf : String} (hk : e "K" = D.K) (hu : s "U" 0 = 1)
    (hm : buf ∈ localNames) (hn : buf ≠ "U") {value : Size} {k : ℕ} (hv : value.eval κ e = k) :
    Runs D κ p e (constant buf value) s (put s buf 0 (↑k)) := by
  have z : Runs D κ p e (sub (ptr buf) (ptr "U") (ptr "U")) s
      (put s buf 0 (s "U" 0 - s "U" 0)) :=
    Runs.sub hk (local_fits hm) (local_fits (by decide)) (local_fits (by decide))
  rw [sub_self, ← Nat.cast_zero (R := ZMod D.q)] at z
  refine .cons z (.cons (.loop (v := fun j => put s buf 0 (↑j)) hv ?_) .nil)
  intro j _
  let a := put s buf 0 (↑j)
  have h : Runs D κ p (bindVar e "increment" j) (add (ptr buf) (ptr buf) (ptr "U")) a
      (put a buf 0 (a buf 0 + a "U" 0)) :=
    Runs.add (by simp [bindVar,hk]) (local_fits hm) (local_fits hm) (local_fits (by decide))
  simpa [a,put,Ne.symm hn,hu,Function.update_idem] using h

theorem next_value (n : ℕ) (hn : n < D.q) :
    let x : ZMod D.q := n
    let l : ZMod D.q := slice 1 0 x.val
    (2 : ZMod D.q) ^ (D.K-1) * (x-l) + l + 1 = (CoeffFFT.nextExp n : ℕ) := by
  dsimp only
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt hn]
  have h : slice 1 0 n = n%2 := by simp [slice]
  rw [h,half_even]
  have he : n/2+n%2+1 = CoeffFFT.nextExp n := by unfold CoeffFFT.nextExp; omega
  rw [← he,Nat.cast_add,Nat.cast_add,Nat.cast_one]

def History (r b i : ℕ) (s : Bank D) : Prop :=
  ∀ j ≤ i, s "spread" j = ((tier r b (i-j)).e : ℕ)

theorem history_init (r b : ℕ) (s : Bank D) : History r b 0 (put s "spread" 0 (↑r)) := by
  intro j hj
  rw [show j = 0 by omega,put,Function.update_self,Function.update_self]
  rfl

theorem History.same {b : ℕ} (h : History r b i s) (hc : t "spread" = s "spread") :
    History r b i t := fun j hj => by rw [hc]; exact h j hj

theorem push_run {b : ℕ} (h : Bounds D p e r R v) (hu : s "U" 0 = 1)
    (hi : i < r) (hs : History r b i s) :
    ∃ t, Runs D κ p e push s t ∧ History r b (i+1) t ∧ Preserves s t ["spread","tmp"] := by
  have hz := h.toRoom.fits (z := "spread") (by decide)
  have hl := h.length
  have ha : FitsRef D κ p e (ptr "spread" 1) r :=
    ⟨by change 1+r ≤ cap D p "spread"; omega, by omega⟩
  have hb : FitsRef D κ p e (ptr "spread") r :=
    ⟨by change 0+r ≤ cap D p "spread"; omega, by omega⟩
  let u := writeRange s "spread" 1 r (fun j => s "spread" j)
  have cp : Runs D κ p e (.copy (ptr "spread" 1) (ptr "spread") "e") s u :=
    by
      simpa [ptr,Index.eval,Size.eval] using Runs.copy (s := s) (sz := "e") h.level ha hb
  let x := u "spread" 0
  let l : ZMod D.q := slice 1 0 x.val
  let u1 := put u "tmp" 0 l
  let u2 := put u1 "spread" 0 (x-l)
  let y := (2 : ZMod D.q)^(D.K-1) * (x-l)
  let u3 := put u2 "spread" 0 y
  let u4 := put u3 "spread" 0 (y+l)
  let u5 := put u4 "spread" 0 (y+l+1)
  have f : FitsRef D κ p e (ptr "spread") := local_fits (by decide)
  have g : FitsRef D κ p e (ptr "tmp") := local_fits (by decide)
  have s1 : Runs D κ p e (low (ptr "tmp") (ptr "spread")) u u1 := .bit h.k g f
  have s2 : Runs D κ p e (sub (ptr "spread") (ptr "spread") (ptr "tmp")) u1 u2 := by
    convert Runs.sub (s := u1) h.k f f g using 1
    simp [Stripes.set,Stripes.get,ptr,Index.eval,u2,u1,put,x]
  have s3 : Runs D κ p e (half (ptr "spread") (ptr "spread")) u2 u3 := by
    convert Runs.half (s := u2) h.k f f using 1
    simp [Stripes.set,Stripes.get,ptr,Index.eval,u3,u2,put,y]
  have s4 : Runs D κ p e (add (ptr "spread") (ptr "spread") (ptr "tmp")) u3 u4 := by
    convert Runs.add (s := u3) h.k f f g using 1
    simp [Stripes.set,Stripes.get,ptr,Index.eval,u4,u3,u2,u1,put]
  have s5 : Runs D κ p e (add (ptr "spread") (ptr "spread") (ptr "U")) u4 u5 := by
    convert Runs.add (s := u4) h.k f f (local_fits (b := "U") (by decide)) using 1
    simp [Stripes.set,Stripes.get,ptr,Index.eval,u5,u4,u3,u2,u1,u,put,writeRange,hu]
  refine ⟨u5,.cons cp (.cons s1 (.cons s2 (.cons s3 (.cons s4 (.cons s5 .nil))))),?_,?_⟩
  · intro j hj
    cases j with
    | zero =>
      have hx : x = ((tier r b i).e : ℕ) := by
        simpa [x,u,writeRange] using hs 0 (Nat.zero_le i)
      simp only [u5,put,Function.update_self,Nat.sub_zero,tier_step]
      change _ = (↑(CoeffFFT.nextExp (tier r b i).e) : ZMod D.q)
      have hh := next_value (D := D) (tier r b i).e ((fixed h.first b i).2.trans_lt h.level_small)
      unfold y l
      rw [hx]
      exact hh
    | succ j =>
      have hne : j+1 ≠ 0 := by omega
      have ht : j+1 < 1+r := by omega
      simpa [u5,u4,u3,u2,u1,u,put,writeRange,ht,hne,show j < r by omega] using hs j (by omega)
  · intro a ha
    simp at ha
    simp [u5,u4,u3,u2,u1,u,put,writeRange,ha.1,ha.2]

theorem pop_run {b : ℕ} (h : Bounds D p e r R v)
    (hi : i < r) (hs : History r b (i+1) s) :
    ∃ t, Runs D κ p e pop s t ∧ History r b i t ∧ Preserves s t ["spread"] := by
  have hz := h.toRoom.fits (z := "spread") (by decide)
  have hl := h.length
  have ha : FitsRef D κ p e (ptr "spread" 1) r :=
    ⟨by change 1+r ≤ cap D p "spread"; omega, by omega⟩
  have hb : FitsRef D κ p e (ptr "spread") r :=
    ⟨by change 0+r ≤ cap D p "spread"; omega, by omega⟩
  refine ⟨_,Runs.copy (sz := "e") h.level hb ha,?_,fun j hj => Function.update_of_ne (by simpa [ptr] using hj) _ _⟩
  intro j hj
  have hv := hs (j+1) (by omega)
  simpa [writeRange,ptr,Index.eval,Size.eval,show j < r by omega,add_comm 1 j] using hv

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep
