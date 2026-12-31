import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillParams
import SigabaNeoStd.Lattices.GPU.Trapdoor.Fixed

/-!
# The two eight-word endpoint arrays in the local frame of decision_refill_kernel

The leader keeps the lower endpoint in bytes 0 to 31 of its 136-byte local frame and
the comparison constant in bytes 32 to 63. The later arrays of the frame are left
to the memory they extend.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Bounds
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {σ : Shape} {base w : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc}

namespace Stack

def name := "__local_depot18"
def byte (i : ℕ) := Loc.byte name (some (0,some 0)) i
def field (i : ℕ) (l : Loc) := ∃ j < 4, l = byte (4*i+j)

def words (x y : ℕ) (i : ℕ) : ℕ :=
  if i < 8 then Fixed.word x i else Fixed.word y (i-8)

/-- The first sixteen words of the frame hold `x` and `y`. -/
def image (x y : ℕ) (m : Mem) : Mem
  | l@(.byte n (some (0,some 0)) i) =>
    if n = name ∧ i < 64 then .num (bits (words x y (i/4)) (8*(i%4)) 8)
    else m l
  | l => m l

def left (l : Loc) := ∃ i < 8, field i l
def right (l : Loc) := ∃ i < 8, field (8+i) l
def both (l : Loc) := left l ∨ right l

/-- The seven words that the subtraction stores before instruction 999. -/
def low (l : Loc) := ∃ i < 7, field i l

variable {i j x y : ℕ} {m : Mem}

/-- Every aligned word of the 136-byte frame is addressable. -/
theorem elems (σ : Shape) (base w : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc)
    (hi : i < 34) :
    ((σ.machine base w key draw work k heap).env headLane).elems (.sp .local) 4 1 (1572864 + 4*i) =
      some [(List.range 4).map fun j => byte (4*i+j)] := by
  let e := (σ.machine base w key draw work k heap).env headLane
  have vs : ((σ.kernel base w).vars 0).vars.filter (·.space == .local) =
      [⟨name,.local,1572864,136,4,[]⟩] := by cases σ <;> rfl
  have atIndex (n a : ℕ) (hn : n < 136) (ha : 4 % a = 0) (hu : n % a = 0) :
      e.locate (.sp .local) a (1572864+n) = some (byte n) := by
    change ((σ.kernel base w).vars 0).locate 0 0 .local a _ = _
    simp [Vars.locate,vs,ha,hu,byte,show 1572864+n < 1572864+136 by omega]
  have base := atIndex (4*i) 4 (by omega) (by decide) (by omega)
  have part (j : ℕ) (h : j < 4) :
      e.locate (.sp .local) 1 (1572864+4*i+j) = some (byte (4*i+j)) := by
    rw [Nat.add_assoc]
    exact atIndex _ _ (by omega) (by decide) (Nat.mod_one _)
  change e.elems _ _ _ _ = _
  simp [Env.elems,base,show List.range 4 = [0,1,2,3] by decide,show List.range 1 = [0] by decide,
    List.mapM_cons,atIndex (4*i) 1 (by omega) (by decide) (Nat.mod_one _),
    part 1 (by decide),part 2 (by decide),part 3 (by decide)]

theorem bound (x y i : ℕ) : words x y i < 2^32 := by
  unfold words Fixed.word
  split <;> exact Nat.mod_lt _ (by decide)

theorem atByte (hi : i < 16) (hj : j < 4) :
    image x y m (byte (4*i+j)) = .num (bits (words x y i) (8*j) 8) := by
  simp [image,byte,show 4*i+j < 64 by omega,show (4*i+j)/4 = i by omega,
    show (4*i+j)%4 = j by omega]

theorem store (σ : Shape) (base w : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc)
    (hi : i < 16)
    {v : ℕ} (hv : v % 2^32 = words x y i) :
    Store ((σ.machine base w key draw work k heap).env headLane) (image x y m)
      (.sp .local) 4 (1572864+4*i) v (field i) := by
  apply Store.of_map (elems σ base w key draw work k heap (by omega)) _ (fun _ => Iff.rfl)
  · intro j hj
    rw [show 8*4 = 32 by decide,hv]
    exact atByte hi hj
  · intro a b h
    exact Nat.add_left_cancel (Loc.byte.inj h).2.2

theorem load (σ : Shape) (base w : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc)
    {R : WriteSet}
    (hR : ∀ l, both l → R l) (hi : i < 16) :
    Load ((σ.machine base w key draw work k heap).env headLane) R (image x y m)
      (.sp .local) 4 (1572864+4*i) (words x y i) := by
  refine Load.of_map (elems σ base w key draw work k heap (by omega)) (fun j hj => hR _ ?_)
    (bound x y i) (fun _ hj => atByte hi hj)
  by_cases h : i < 8
  · exact .inl ⟨i,h,j,hj,rfl⟩
  · exact .inr ⟨i-8,by omega,j,hj,by rw [show 8+(i-8) = i by omega]⟩

theorem covers (hj : j < 64) : both (byte j) := by
  have e : field (j/4) (byte j) := ⟨j%4,by omega,congrArg byte (Nat.div_add_mod _ _).symm⟩
  by_cases h : j/4 < 8
  · exact .inl ⟨_,h,e⟩
  · exact .inr ⟨j/4-8,by omega,by rw [show 8+(j/4-8) = j/4 by omega];exact e⟩

/-- Outside the two arrays the image is the memory it extends. -/
theorem outside (x y : ℕ) (m : Mem) (l : Loc) (e : ¬both l) : image x y m l = m l := by
  cases l with
  | byte n idx i =>
    rcases idx with _|⟨_|_,_|(_|_)⟩ <;> try rfl
    simp only [image]
    split
    · rename_i h
      exact False.elim (e (h.1.symm ▸ covers h.2))
    · rfl
  | _ => rfl

/-- The first array does not depend on the second value or on the extended memory. -/
theorem left_same (x y z : ℕ) (m n : Mem) (l : Loc) (e : left l) :
    image x y m l = image x z n l := by
  obtain ⟨i,hi,j,hj,rfl⟩ := e
  rw [atByte (by omega) hj,atByte (by omega) hj,words,words,ite_eq_left hi,ite_eq_left hi]

/-- The second array does not depend on the first value or on the extended memory. -/
theorem right_same (x z y : ℕ) (m n : Mem) (l : Loc) (e : right l) :
    image x y m l = image z y n l := by
  obtain ⟨i,hi,j,hj,rfl⟩ := e
  rw [atByte (by omega) hj,atByte (by omega) hj,words,words,ite_eq_right (by omega),
    ite_eq_right (by omega)]

theorem low_left {l : Loc} (h : low l) : left l := by
  obtain ⟨i,hi,e⟩ := h
  exact ⟨i,by omega,e⟩

/-- Distinct words of the frame occupy distinct bytes. -/
theorem apart {a b : ℕ} {l : Loc} (ha : field a l) (hb : field b l) : a = b := by
  obtain ⟨j,hj,rfl⟩ := ha
  obtain ⟨n,hn,e⟩ := hb
  have := (Loc.byte.inj e).2.2
  omega

theorem low_right {l : Loc} (h : low l) : ¬right l := by
  rintro ⟨i,hi,e⟩
  obtain ⟨a,ha,f⟩ := h
  have := apart f e
  omega

end Stack

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Bounds
