import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionInput
import SigabaNeoStd.Lattices.GPU.Trapdoor.Fixed

/-!
# The leader's two local arrays for the interval endpoints
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4400000

variable {base w : ℕ} {key draw work coins : Buffer} {heap : List Alloc} {f : Data}

namespace Stack

def name := "__local_depot17"
def byte (i : ℕ) := Loc.byte name (some (0,some 0)) i
def field (i : ℕ) (l : Loc) := ∃ j < 4, l = byte (4*i+j)

def words (x y : ℕ) (i : ℕ) : ℕ :=
  if i < 8 then Fixed.word x i else Fixed.word y (i-8)

def image (x y : ℕ) (m : Mem) : Mem
  | l@(.byte n (some (0,some 0)) i) =>
    if n = name ∧ i < 64 then .num (bits (words x y (i/4)) (8*(i%4)) 8)
    else m l
  | l => m l

variable {i j x y : ℕ} {m : Mem}

theorem elems (base w : ℕ) (key draw work coins : Buffer) (heap : List Alloc) (hi : i < 16) :
    ((machine base w key draw work coins heap).env threadZero).elems (.sp .local) 4 1 (1572864 + 4*i) =
      some [(List.range 4).map fun j => byte (4*i+j)] := by
  let e := (machine base w key draw work coins heap).env threadZero
  have vs : ((kernel base w).vars 0).vars.filter (·.space == .local) =
      [⟨name,.local,1572864,64,4,[]⟩] := rfl
  have atIndex (k a : ℕ) (hk : k < 64) (ha : 4 % a = 0) (hu : k % a = 0) :
      e.locate (.sp .local) a (1572864+k) = some (byte k) := by
    change ((kernel base w).vars 0).locate 0 0 .local a _ = _
    simp [Vars.locate,vs,ha,hu,byte,show 1572864+k < 1572864+64 by omega]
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

theorem store (base w : ℕ) (key draw work coins : Buffer) (heap : List Alloc) (hi : i < 16)
    {v : ℕ} (hv : v % 2^32 = words x y i) :
    Store ((machine base w key draw work coins heap).env threadZero) (image x y m)
      (.sp .local) 4 (1572864+4*i) v (field i) := by
  apply Store.of_map (elems base w key draw work coins heap hi) _ (fun _ => Iff.rfl)
  · intro j hj
    rw [show 8*4 = 32 by decide,hv]
    exact atByte hi hj
  · intro a b h
    exact Nat.add_left_cancel (Loc.byte.inj h).2.2

theorem load (base w : ℕ) (key draw work coins : Buffer) (heap : List Alloc) (hi : i < 16) :
    Load ((machine base w key draw work coins heap).env threadZero) externalByte (image x y m)
      (.sp .local) 4 (1572864+4*i) (words x y i) :=
  Load.of_map (elems base w key draw work coins heap hi) (fun _ _ => trivial)
    (bound x y i) (fun _ hj => atByte hi hj)

end Stack

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
