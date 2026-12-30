import SigabaNeoStd.Lattices.GPU.Buffers

/-! Joint encoding of one abort bit and an array of 64-bit words. -/
namespace SigabaNeo.Lattices.GPU
open Fixed Hardware

def sampleWidth (n : ℕ) : Width := ⟨1 + 64*n, by omega⟩

def sampleValue (n : ℕ) (failed : Bool) (f : ℕ → UInt64) : Env [.uint (sampleWidth n)] :=
  .cons ⟨BitVec.ofBool failed ++ packWords n f⟩ .nil

def encodeSample (n : ℕ) (x : Env [.uint (sampleWidth n)]) : Reply 1 :=
  let z : BitVec (1+64*n) := (x.get .here).data
  ⟨UInt32.ofNat (z.extractLsb' (64*n) 1).toNat, fun _ => buffer (n := n) (z.extractLsb' 0 (64*n))⟩

theorem encodeSample_injective (n : ℕ) : Function.Injective (encodeSample n) := by
  have hu : Function.Injective (fun b : BitVec 1 => UInt32.ofNat b.toNat) := by
    intro a b h
    have he := congrArg UInt32.toNat h
    have ha := a.isLt
    have hb := b.isLt
    rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show a.toNat < 2^32 by omega),
      Nat.mod_eq_of_lt (show b.toNat < 2^32 by omega)] at he
    exact BitVec.eq_of_toNat_eq he
  intro x y h
  match x, y with
  | .cons ⟨x⟩ .nil, .cons ⟨y⟩ .nil =>
    have h₀ : x.extractLsb' 0 (64*n) = y.extractLsb' 0 (64*n) :=
      buffer_injective n (congrArg Reply.view h)
    have h₁ : x.extractLsb' (64*n) 1 = y.extractLsb' (64*n) 1 :=
      hu (congrArg Reply.status h)
    have he : x = y := by
      change BitVec (1+64*n) at x y
      exact (BitVec.extractLsb'_append_extractLsb' (x := x)).symm.trans
        ((congrArg₂ (fun a b => a ++ b) h₁ h₀).trans BitVec.extractLsb'_append_extractLsb')
    rw [he]

theorem encodeSample_value (n : ℕ) (failed : Bool) (f : ℕ → UInt64) :
    encodeSample n (sampleValue n failed f) = ⟨if failed then 1 else 0, fun _ => ofWords n f⟩ := by
  let z := BitVec.ofBool failed ++ packWords n f
  change Reply.single (UInt32.ofNat (z.extractLsb' (64*n) 1).toNat)
    (buffer (n := n) (z.extractLsb' 0 (64*n))) = _
  unfold z
  rw [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right, buffer_packWords]
  cases failed <;> rfl

end SigabaNeo.Lattices.GPU
