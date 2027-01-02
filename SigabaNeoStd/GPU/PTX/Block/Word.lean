import SigabaNeoStd.GPU.PTX.Block.Check
import SigabaNeoStd.GPU.PTX.Block.View

/-!
# Typed byte ranges in a resident launch

The value of a word fixes every byte read, including the high byte of a
partial load. Writes preserve every location outside their actual range.
Parameter fields may start at any byte in a by-value object.
-/

namespace PtxSym.Block

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

namespace Word

def At (M : Mem) (k o w v : ℕ) : Prop :=
  v < 2^(8*w) ∧ ∀ j < w, M (.heap k (o+j)) = .num (bits v (8*j) 8)

def put (M : Mem) (k o w v : ℕ) : Mem
  | .heap a i => if a = k ∧ o ≤ i ∧ i < o+w then .num (bits v (8*(i-o)) 8) else M (.heap a i)
  | l => M l

def Param (l : Loc) : Prop := ∃ name j, l = .byte name none j

variable {M N : Mem} {k o w v addr : ℕ} {R W : Loc → Prop} {e : Env Reg Loc}
  {sp : Win}

theorem hit (M : Mem) (k o w v : ℕ) {j : ℕ} (hj : j < w) :
    put M k o w v (.heap k (o+j)) = .num (bits v (8*j) 8) := by
  simp [put,hj]

theorem frame (l : Loc) (outside : ¬bytes k o w l) : M l = put M k o w v l := by
  cases l with
  | heap a i =>
    simp only [put]
    split
    · rename_i h
      exact False.elim <| outside ⟨i-o,by omega,by rw [h.1,Nat.add_sub_of_le h.2.1]⟩
    · rfl
  | _ => rfl

theorem At.load (h : At M k o w v)
    (loc : e.elems sp w 1 addr = some [(List.range w).map fun j => .heap k (o+j)])
    (allow : ∀ l, bytes k o w l → R l) : Load e R M sp w addr v :=
  Load.of_map loc (fun j hj => allow _ ⟨j,hj,rfl⟩) h.1 h.2

theorem eq_on {v' : ℕ} (h : At M k o w v) (h' : At N k o w v')
    (same : v = v') (l : Loc) (mem : bytes k o w l) : M l = N l := by
  obtain ⟨j,hj,rfl⟩ := mem
  rw [h.2 _ hj,h'.2 _ hj,same]

theorem subword {q i : ℕ} (hi : i < w) (h : q / 2^(8*o) % 2^(8*w) = v) :
    bits q (8*(o+i)) 8 = bits v (8*i) 8 := by
  subst v
  rw [bits,bits,Nat.mul_add,pow_add,← Nat.div_div_eq_div_mul]
  rw [show 8*w = 8*i + 8*(w-i) by omega,pow_add,Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]

theorem stored (M : Mem) (k o w v : ℕ) : At (put M k o w v) k o w (v%2^(8*w)) := by
  refine ⟨Nat.mod_lt _ (by positivity),fun j hj => ?_⟩
  rw [hit _ _ _ _ _ hj]
  simpa using subword (q:=v) (o:=0) (v:=v%2^(8*w)) hj (by simp)

theorem store (M : Mem) (v : ℕ)
    (loc : e.elems sp w 1 addr = some [(List.range w).map fun j => .heap k (o+j)])
    (allow : ∀ l, bytes k o w l → W l) :
    Scalar.Written W M (put M k o w v) (Store e (put M k o w v) sp w addr v) := by
  refine ⟨bytes k o w,Store.of_map loc ?_ (fun _ => Iff.rfl) (stored M k o w v).2,allow,frame⟩
  intro i j eq
  exact Nat.add_left_cancel (Loc.heap.inj eq).2

/-- The byte address, the argument selected by its parameter symbol,
and extraction from the packed integer are checked separately. -/
theorem param {name : String} {q : ℕ}
    (allow : ∀ l, Param l → R l)
    (loc : e.elems (.sp .param) w 1 addr =
      some [(List.range w).map fun j => .byte name none (o+j)])
    (read : ∀ j, M (.byte name none j) = .num (bits q (8*j) 8))
    (field : q / 2^(8*o) % 2^(8*w) = v) :
    Load e R M (.sp .param) w addr v := by
  refine Load.of_map loc (fun j _ => allow _ ⟨_,_,rfl⟩) ?_ (fun j hj => ?_)
  · rw [← field]
    exact Nat.mod_lt _ (by positivity)
  · rw [read,subword hj field]

end Word
end PtxSym.Block
