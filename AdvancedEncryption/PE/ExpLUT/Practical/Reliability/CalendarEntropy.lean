import PE.ExpLUT.Practical.Reliability.CalendarSession

/-! The uniform product law on the physical input bytes maps exactly to the joint fair coin tape. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Call

/-- Each octet is sampled from all 256 values. The three arrays
are disjoint even when their numerical indices coincide. -/
abbrev SourceBytes (n : ℕ) := Fin n → Fin 8 → Fin (2^8)
abbrev Octets (s k e : ℕ) := SourceBytes s × SourceBytes k × SourceBytes e

def packets {n : ℕ} (x : SourceBytes n) : Store n :=
  fun i j => UInt8.ofNat (x i j).val

def encoding (n : ℕ) :=
  ((msbEnc 8).«fun» (α := Fin 8)).«fun» (α := Fin n)

def entropy (s k e : ℕ) : PMF (Allocation s k e) :=
  (PMF.uniformOfFintype (Octets s k e)).map fun x =>
    ⟨packets x.1, packets x.2.1, packets x.2.2⟩

theorem encoding_length (n : ℕ) :
    (Enum.list (α := Fin n)).length * ((Enum.list (α := Fin 8)).length * 8) = n * 64 := by
  simp [Enum.list]

theorem encoding_card (n : ℕ) :
    Fintype.card (SourceBytes n) = 2^(n*64) := by
  simp [SourceBytes, pow_mul, Nat.mul_comm n 64]

theorem encoding_tape {n : ℕ} (x : SourceBytes n) :
    tape (List.ofFn (packets x)) = (encoding n).enc x := by
  have h (i : Fin (2^8)) : (UInt8.ofNat i.val).toNat = i.val := Nat.mod_eq_of_lt i.isLt
  simp only [encoding,FixedEnc.«fun»,FixedEnc.encList,Enum.list,tape,bytes,bytesMSB,
    List.ofFn_eq_map,List.flatMap_assoc,List.flatMap_map,packets,h,msbEnc]

theorem fair_packets (s k e : ℕ) :
    (entropy s k e).map (fun z => tape (flatten z.s z.k z.e)) =
      fair (s*64 + (k*64 + e*64)) := by
  let code := (encoding s).prod ((encoding k).prod (encoding e))
  have hc : Fintype.card (Octets s k e) =
      2 ^ ((Enum.list (α := Fin s)).length * ((Enum.list (α := Fin 8)).length * 8) +
      ((Enum.list (α := Fin k)).length * ((Enum.list (α := Fin 8)).length * 8) +
      (Enum.list (α := Fin e)).length * ((Enum.list (α := Fin 8)).length * 8))) := by
    simp only [Octets,Fintype.card_prod,encoding_card,encoding_length,pow_add]
  rw [entropy,PMF.map_comp]
  refine Eq.trans ?_ ((uniform_map_enc code hc).trans (congrArg fair ?_))
  · apply congrArg (fun f => (PMF.uniformOfFintype (Octets s k e)).map f)
    funext y
    simp only [Function.comp_apply,code,FixedEnc.prod,flatten,tape_append,encoding_tape]
  · rw [encoding_length,encoding_length,encoding_length]

def fairBuffers (r : ℕ) := entropy setupWords (keyWords r) encWords

theorem fair_input (g : Policy calendar) (r : ℕ) :
    (fairBuffers r).map input = fair (machine g r).tapeLength := by
  refine (fair_packets _ _ _).trans (congrArg fair ?_)
  rw [←setup_size,←total_size,←enc_size]
  rfl

#print axioms fair_packets
#print axioms fair_input
end Call

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
