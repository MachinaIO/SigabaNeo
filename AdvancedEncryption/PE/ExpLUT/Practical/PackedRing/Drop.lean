import PE.ExpLUT.Practical.PackedRing.Shoup
import PE.ExpLUT.Practical.PackedRing.Roots

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
variable {z : ℤ} {x : ZMod m}

def centered (t b : ℕ) : ℤ := (b : ℤ) - if t/2 < b then (t:ℤ) else 0

theorem centered_eq (ht : Valid t) (hb : Rep t b (z:ZMod t)) :
    centered t b = Dc.centered t z := by
  let : NeZero t := ⟨(pos ht).ne'⟩
  rw [centered,Dc.centered,← ZMod.val_intCast,hb.val]
  split_ifs <;> omega

theorem centered_bounds (ht : Valid t) (hb : b < t) :
    2*|centered t b| < (t:ℤ) ∧ |centered t b| < 2^23 := by
  have := limits ht
  obtain ⟨k,hk⟩ := odd ht
  unfold centered
  split <;> simp only [abs_eq_max_neg] <;> omega

def adjust (t m a b : ℕ) := ((a:ℤ)+m-centered t b).toNat

theorem adjust_range (ht : Valid t) (hm : Valid m) (he : t < m)
    (ha : a < m) (hb : b < t) :
    0 ≤ (a:ℤ)+m-centered t b ∧ adjust t m a b < 2^26 ∧
    (((a+m:ℕ):ℤ) - (centered t b % 2^32)) % 2^32 = ↑(adjust t m a b) := by
  have := limits hm
  have hu := centered_bounds ht hb
  rw [abs_eq_max_neg] at hu
  unfold adjust
  omega

def packedDrop (t m a b : ℕ) := mul32 m (adjust t m a b) (inverse m t)

def generalDrop (t m a b : ℕ) :=
  let u := minus m a (b%m)
  mul64 m (plus m u (if t/2 < b then t%m else 0)) (inverse m t)

theorem drop_packed (ht : Valid t) (hm : Valid m) (he : t < m)
    (ha : Rep m a x) (hb : Rep t b (z:ZMod t)) :
    Rep m (packedDrop t m a b) ((x - Dc.centered t z) * (t:ZMod m)⁻¹) := by
  have hi := inverse_rep hm (coprime ht hm he.ne)
  obtain ⟨hu,hv,_⟩ := adjust_range ht hm he ha.fit hb.fit
  rw [packedDrop,mul32_eq hm (by omega) hi.fit]
  refine ⟨Nat.mod_lt _ (pos hm),?_⟩
  rw [ZMod.natCast_mod,Nat.cast_mul,hi.eq,adjust,← Int.cast_natCast,Int.toNat_of_nonneg hu,
    Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_self,add_zero,
    ha.eq,centered_eq ht hb]

theorem Rep.wide {y : ZMod m} (ha : Rep m a x) (hb : Rep m b y) (hm : Valid m) :
    Rep m (mul64 m a b) (x*y) := by
  rw [mul64_eq hm (by have := limits hm; have := ha.fit;omega) hb.fit]
  exact ⟨Nat.mod_lt _ (pos hm),by rw [ZMod.natCast_mod,Nat.cast_mul,ha.eq,hb.eq]⟩

theorem drop_general (ht : Valid t) (hm : Valid m) (he : t ≠ m)
    (ha : Rep m a x) (hb : Rep t b (z:ZMod t)) :
    Rep m (generalDrop t m a b) ((x - Dc.centered t z) * (t:ZMod m)⁻¹) := by
  have hu := ha.minus (show Rep m (b%m) (b:ZMod m) from
    ⟨Nat.mod_lt _ (pos hm),ZMod.natCast_mod _ _⟩) hm
  have hv : Rep m (if t/2 < b then t%m else 0) (if t/2 < b then (t:ZMod m) else 0) := by
    split
    · exact ⟨Nat.mod_lt _ (pos hm),ZMod.natCast_mod _ _⟩
    · exact ⟨pos hm,Nat.cast_zero⟩
  have h := (hu.plus hv hm).wide (inverse_rep hm (coprime ht hm he)) hm
  rw [← centered_eq ht hb,centered,Int.cast_sub,Int.cast_natCast,apply_ite (Int.cast (R := ZMod m)),
    Int.cast_zero,Int.cast_natCast,sub_sub_eq_add_sub,add_sub_right_comm]
  exact h

abbrev Vec := ℕ → ℕ
def peel (packed : Bool) (v : Vec) (t : ℕ) : Vec := fun m =>
  (if packed then packedDrop else generalDrop) t m (v m) (v t)
def drops (packed : Bool) (v : Vec) (l : List ℕ) := l.foldl (peel packed) v
def Precedes (packed : Bool) (t m : ℕ) := if packed then t < m else t ≠ m

theorem peel_rep {p : Bool} {v : Vec} (ht : Valid t) (hm : Valid m) (he : Precedes p t m)
    (ha : Rep m (v m) x) (hb : Rep t (v t) (z:ZMod t)) :
    Rep m (peel p v t m) ((x-Dc.centered t z)*(t:ZMod m)⁻¹) := by
  cases p <;> simp only [peel,Bool.false_eq_true,ite_false,ite_true]
  · exact drop_general ht hm he ha hb
  · exact drop_packed ht hm he ha hb

theorem peel_nearest {p : Bool} {v : Vec} (ht : Valid t) (hm : Valid m) (he : Precedes p t m)
    (ha : Rep m (v m) (z:ZMod m)) (hb : Rep t (v t) (z:ZMod t)) :
    Rep m (peel p v t m) (Dc.dc t m z) := by
  have hne : t ≠ m := by cases p;exact he;exact (show t<m from he).ne
  rw [Dc.dc_inverse (odd ht) (coprime ht hm hne)]
  exact peel_rep ht hm he ha hb

def Represents (l : List ℕ) (v : Vec) (z : ℤ) := ∀ t ∈ l, Rep t (v t) (z:ZMod t)
def Supported (l : List ℕ) := ∀ t ∈ l, Valid t

theorem drops_rep {p : Bool} {v : Vec} {l : List ℕ} (hl : Supported l)
    (hp : l.Pairwise (Precedes p)) (hv : Represents l v z)
    (hm : Valid m) (he : ∀ t ∈ l, Precedes p t m) (ha : Rep m (v m) (z:ZMod m)) :
    Rep m (drops p v l m) (Dc.dc l.prod m z) := by
  unfold drops Dc.dc
  rw [← Dc.nearest_fold l (fun t ht => odd (hl t ht))]
  induction l generalizing z v with
  | nil => exact ha
  | cons t l ih =>
    obtain ⟨ht,hp⟩ := List.pairwise_cons.mp hp
    have hb := hv t (by simp)
    have hf := hl t (by simp)
    rw [List.foldl_cons,List.foldl_cons]
    exact ih (fun u hu => hl _ (by simp [hu])) hp
      (fun u hu => peel_nearest hf (hl _ (by simp [hu])) (ht u hu) (hv _ (by simp [hu])) hb)
      (fun u hu => he _ (by simp [hu])) (peel_nearest hf hm (he t (by simp)) ha hb)

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
