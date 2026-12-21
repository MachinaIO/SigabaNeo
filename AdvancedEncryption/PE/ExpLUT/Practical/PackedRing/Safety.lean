import PE.ExpLUT.Practical.PackedRing.Word

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
variable {x : Row} {l : ℕ} {big : Bool}

theorem stage_safe (hm : Valid m) (inv big : Bool) (hb : b < 16) (hl : l < levels big)
    (hx : Fits m 2048 x) (hj : j < 1024) :
    let k := lowIndex (localLog big l) j
    let e := gpuExponent big b l k
    0 < e ∧ e < N ∧ 65536-e < 65536 ∧
      (butterfly m inv big b l x j).1 < m ∧ (butterfly m inv big b l x j).2 < m := by
  obtain ⟨ha,hb',hc,_⟩ := pair_index (logs hl).1 hj
  obtain ⟨he,hp,hu⟩ := gpu_exp hl (group_index hl hb ha hc).1
  refine ⟨hp,hu,by omega,?_⟩
  simp only [butterfly,he,device_pair]
  have hs := split_rep hm (show Rep m _ _ from ⟨hx _ ha,rfl⟩)
    (show Rep m _ _ from ⟨hx _ hb',rfl⟩) (14-globalLog big l) (group big b l (lowIndex (localLog big l) j))
  have ht := join_rep hm (show Rep m _ _ from ⟨hx _ ha,rfl⟩)
    (show Rep m _ _ from ⟨hx _ hb',rfl⟩) (14-globalLog big l) (group big b l (lowIndex (localLog big l) j))
  cases inv
  · exact ⟨hs.1.fit,hs.2.fit⟩
  · exact ⟨ht.1.fit,ht.2.fit⟩

theorem Fits.stage (hx : Fits m 2048 x) (hm : Valid m) (inv : Bool)
    (hb : b < 16) (hl : l < levels big) : Fits m 2048 (gpuStage m inv big b l x) := by
  intro i hi
  have h := (stage_safe hm inv big hb hl hx (pair_owner (logs hl).1 hi).1).2.2.2
  simp only [gpuStage]
  split
  · exact h.1
  · exact h.2

theorem Fits.launch (hx : Fits m N x) (big : Bool) (hb : b < 16) :
    Fits m 2048 (shared big b x) := fun _ hi => hx _ (owner_addr big hb hi).1

theorem Fits.pass (hx : Fits m 2048 x) (hm : Valid m) (hb : b < 16) (hl : l ≤ levels big) :
    Fits m 2048 (sharedCT m big b l x) ∧ Fits m 2048 (sharedGS m big b l x) := by
  induction l generalizing x with
  | zero => exact ⟨hx,hx⟩
  | succ l ih => exact ⟨(ih (hx.stage hm false hb hl) (by omega)).1,
      (ih hx (by omega)).2.stage hm true hb hl⟩

theorem Fits.boundary (hx : Fits m N x) (hm : Valid m) :
    Fits m N (first m x) ∧ Fits m N (invFirst m x) := by
  constructor
  · intro i hi
    obtain ⟨hb,hk,_⟩ := addr_owner true hi
    exact ((hx.launch true hb).pass hm hb (l := 7) le_rfl).1 _ hk
  · intro i hi
    obtain ⟨hb,hk,_⟩ := addr_owner false hi
    exact ((hx.launch false hb).pass hm hb (l := 8) le_rfl).2 _ hk

theorem survivors {p : Bool} {v : Vec} {l : List ℕ} (hl : Supported l)
    (hp : l.Pairwise (Precedes p)) (hv : ∀ t ∈ l, v t < t)
    (hm : Valid m) (he : ∀ t ∈ l, Precedes p t m) (ha : v m < m) :
    drops p v l m < m := by
  induction l generalizing v with
  | nil => exact ha
  | cons t l ih =>
    obtain ⟨ht,hp⟩ := List.pairwise_cons.mp hp
    have hb : Rep t (v t) ((v t:ℤ):ZMod t) := ⟨hv _ (by simp),by rw [Int.cast_natCast]⟩
    have hf := hl t (by simp)
    have hh {u} (hu : Valid u) (hg : Precedes p t u) (hr : v u < u) :
        peel p v t u < u :=
      (peel_rep (v := v) hf hu hg ⟨hr,rfl⟩ hb).fit
    exact ih (fun u hu => hl _ (by simp [hu])) hp
      (fun u hu => hh (hl _ (by simp [hu])) (ht _ hu) (hv _ (by simp [hu])))
      (fun u hu => he _ (by simp [hu])) (hh hm (he _ (by simp)) ha)

theorem digits_safe {v : Buffer} (hx : Canonical false v) (hd : d < 30) (hi : i < N) :
    let t := calendar.qPrimes[d/2]?.getD 1
    let z := centered t (v t i)
    |z| < 2^23 ∧ d &&& 1 < 2 ∧ |quotient z| ≤ 2048 ∧ |signedDigit v d i| ≤ 2048 := by
  let t := calendar.qPrimes[d/2]?.getD 1
  have ht : t ∈ calendar.qPrimes := by
    dsimp only [t]
    rw [List.getElem?_eq_getElem (show d/2 < calendar.qPrimes.length from (sourceTower d hd).isLt)]
    exact List.get_mem _ (sourceTower d hd)
  have hz := (centered_bounds (q_valid ht) (hx _ ht _ hi)).2
  have hb : d &&& 1 < 2 := by rw [show d &&& 1 = d%2 from Nat.and_two_pow_sub_one_eq_mod d 1];omega
  have hu := digit_ranges _ hz
  refine ⟨hz,hb,hu.2.2.2.2.2.2,?_⟩
  change |residue (quotient^[d &&& 1] (centered t (v t i)))| ≤ 2048
  rcases (show d &&& 1 = 0 ∨ d &&& 1 = 1 by omega) with e|e <;> rw [e]
  · exact hu.2.2.2.2.1
  · exact (digit_ranges _ (lt_of_le_of_lt hu.2.2.2.2.2.2 (by decide))).2.2.2.2.1

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
