import PE.ExpLUT.Practical.PackedRing.Digits

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
/-- Packed arrays contain only the live towers. The outer index can also
encode a polynomial and its digit within the current tile. -/
abbrev Memory := ℕ → ℕ
def offset (big : Bool) (p t i : ℕ) := (p * width big + t)*N+i
def tower (big : Bool) (t : ℕ) := (towers big)[t]?.getD 1
def index (big : Bool) (m : ℕ) := (towers big).idxOf m
def read (big : Bool) (x : Memory) (p : ℕ) : Buffer :=
  fun m i => x (offset big p (index big m) i)
def store (big : Bool) (x : ℕ → Buffer) : Memory := fun a =>
  x (a/N/width big) (tower big (a/N%width big)) (a%N)
variable {big : Bool} {p u w c : ℕ}

theorem nodup (big : Bool) : (towers big).Nodup :=
  (ordered big).imp (fun h => h.ne')

theorem tower_index (hm : m ∈ towers big) :
    index big m < width big ∧ tower big (index big m) = m := by
  have h := List.idxOf_lt_length_iff.mpr hm
  rw [index,tower,List.getElem?_eq_getElem h,List.getElem_idxOf h,←length]
  exact ⟨h,rfl⟩

theorem index_tower (ht : t < width big) :
    tower big t ∈ towers big ∧ index big (tower big t) = t := by
  rw [←length] at ht
  rw [index,tower,List.getElem?_eq_getElem ht]
  exact ⟨List.getElem_mem ht,(nodup big).idxOf_getElem t ht⟩

theorem unpack (p : ℕ) (ht : t < width big) (hi : i < N) :
    offset big p t i / N / width big = p ∧ offset big p t i / N % width big = t ∧
    offset big p t i % N = i := by
  cases big <;> simp only [offset,width,ite_true,Bool.false_eq_true,ite_false,N] at * <;> omega

theorem injective (ht : t < width big) (hu : u < width big)
    (hi : i < N) (hj : j < N) (he : offset big p t i = offset big b u j) :
    p=b ∧ t=u ∧ i=j := by
  have hh := unpack p ht hi
  rw [he] at hh
  have := unpack b hu hj
  omega

theorem offset_lt (hp : p < c) (ht : t < width big) (hi : i < N) :
    offset big p t i < c * width big * N := by
  cases big <;> simp only [offset,width,ite_true,Bool.false_eq_true,ite_false,N] at * <;> omega

theorem store_at (x : ℕ → Buffer) (p : ℕ) (ht : t < width big) (hi : i < N) :
    store big x (offset big p t i) = x p (tower big t) i := by
  obtain ⟨a,b,c⟩ := unpack p ht hi
  rw [store,a,b,c]

theorem read_at (x : Memory) (p i : ℕ) (ht : t < width big) :
    read big x p (tower big t) i = x (offset big p t i) := by
  rw [read,(index_tower ht).2]

theorem read_store (x : ℕ → Buffer) (p : ℕ) (hm : m ∈ towers big) (hi : i < N) :
    read big (store big x) p m i = x p m i := by
  rw [read,store_at x _ (tower_index hm).1 hi,(tower_index hm).2]

theorem Enc.store {x : ℕ → Buffer} {A : Model big} (h : Enc big (x p) A) :
    Enc big (read big (PackedRing.store big x) p) A := by
  intro m hm i;rw [read_store _ _ hm i.isLt];exact h m hm i

theorem Spectrum.store {x : ℕ → Buffer} {A : Model big} (h : Spectrum big (x p) A) :
    Spectrum big (read big (PackedRing.store big x) p) A := by
  intro m hm i;rw [read_store _ _ hm i.isLt];exact h m hm i

def flatten (w p d : ℕ) := p*w+d
theorem flat_lt (hp : p < c) (hd : d < w) : flatten w p d < c*w := by
  have := Nat.mul_le_mul_right w hp
  rw [Nat.succ_mul] at this
  unfold flatten;omega

theorem unflatten (p : ℕ) (hd : d < w) :
    flatten w p d / w = p ∧ flatten w p d % w = d := by
  rw [flatten,mul_comm,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hd,add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hd]
  exact ⟨rfl,rfl⟩

def src (big : Bool) (a t : ℕ) := (a/N)*width big*N+a%N+t*N
def dst (w a d t : ℕ) := (a/N*w+d)*15*N+a%N+t*N

theorem src_eq (big : Bool) (a t : ℕ) : src big a t = offset big (a/N) t (a%N) := by
  unfold src offset;ring

theorem dst_eq (w a d t : ℕ) : dst w a d t = offset false (flatten w (a/N) d) t (a%N) := by
  unfold dst offset flatten;rw [show width false=15 by rfl];ring

theorem tile_disjoint {e : ℕ} (hd : d < w) (he : e < w) (ht : t < 15) (hu : u < 15)
    (h : dst w a d t = dst w b e u) : a=b ∧ d=e ∧ t=u := by
  rw [dst_eq,dst_eq] at h
  obtain ⟨hp,ht',hi⟩ := injective (big := false) ht hu
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h
  have ha := unflatten (a/N) hd
  rw [hp] at ha
  have := unflatten (b/N) he
  unfold N at *
  omega

theorem tile_bounds (hc : c < 2^31) (hw : w ≤ 30) (ha : a < c*N) (hd : d < w)
    (ht : t < 15) :
    dst w a d t < c*w*15*N ∧ 4*dst w a d t+3 < 2^64 := by
  rw [dst_eq]
  have hp := Nat.div_lt_of_lt_mul (by rw [mul_comm];exact ha : a < N*c)
  have h := offset_lt (big := false) (flat_lt hp hd) ht (Nat.mod_lt a (by decide))
  have hh := Nat.mul_le_mul_left c hw
  rw [show width false=15 by rfl] at h
  exact ⟨h,by unfold N at *;omega⟩

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
