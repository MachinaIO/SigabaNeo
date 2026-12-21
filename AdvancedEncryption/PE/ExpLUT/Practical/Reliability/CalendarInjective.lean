import PE.ExpLUT.Practical.Reliability.CalendarValues

/-! Prove uniqueness of the complete logical tape represented by a strided source, including every raw octet. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Bus
open Call
set_option maxRecDepth 2700

theorem octets_unique (a b : List UInt8) (hl : a.length = b.length)
    (h : ofMSB (bytesMSB a) = ofMSB (bytesMSB b)) : a = b := by
  induction a generalizing b with
  | nil => exact (List.eq_nil_of_length_eq_zero hl.symm).symm
  | cons x a ih =>
    cases b with
    | nil => simp at hl
    | cons y b =>
      have hlen := Nat.succ.inj hl
      have he : (bytesMSB a).length = (bytesMSB b).length := by
        rw [byte_length,byte_length,hlen]
      have ht (z : UInt8) (l : List UInt8) :
          ofMSB (bytesMSB (z::l)) =
          z.toNat * 2^(bytesMSB l).length + ofMSB (bytesMSB l) := by
        rw [bytesMSB,List.flatMap_cons,append_bits,ofMSB_msbBits,Nat.mod_eq_of_lt z.toNat_lt];rfl
      rw [ht,ht,he] at h
      have hx := ofMSB_lt (bytesMSB a)
      rw [he] at hx
      have hm := congrArg (fun n => n % 2^(bytesMSB b).length) h
      simp only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hx,
        Nat.mod_eq_of_lt (ofMSB_lt (bytesMSB b))] at hm
      rw [hm] at h
      have hd := Nat.eq_of_mul_eq_mul_right (by positivity) (Nat.add_right_cancel h)
      rw [UInt8.toNat_inj.mp hd,ih b hlen hm]

theorem decode_injective : Function.Injective decode := by
  intro a b h
  have hu := congrArg UInt64.toNat h
  rw [decode,decode,assemble_eq _ (by simp),assemble_eq _ (by simp)] at hu
  exact List.ofFn_injective (octets_unique _ _ (by simp) hu)

variable {r : ℕ} {p : Provider} {ids : Ids} {z z' : Buffers r}

theorem stage_unique (h : Realizes p ids z) (h' : Realizes p ids z') (s : Domain) :
    stage z s = stage z' s := by
  apply List.ext_getElem
  · rw [stage_length,stage_length]
  intro i hi hi'
  have he := unique h h' (s := s) (i:=i) (by rw [← stage_length z];exact hi)
  simp only [Lookup.fetch,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi',Option.getD_some] at he
  exact decode_injective he

theorem deterministic (h : Realizes p ids z) (h' : Realizes p ids z') : z = z' := by
  have hs : z.s = z'.s := List.ofFn_injective (stage_unique h h' .setup)
  have hk : z.k = z'.k := List.ofFn_injective (stage_unique h h' .key)
  have he : z.e = z'.e := List.ofFn_injective (stage_unique h h' .enc)
  cases z;cases z'
  simp only [Allocation.mk.injEq]
  exact ⟨hs,hk,he⟩

#print axioms octets_unique
#print axioms decode_injective
#print axioms deterministic
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
