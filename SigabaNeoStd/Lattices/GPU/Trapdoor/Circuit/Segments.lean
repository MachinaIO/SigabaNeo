import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Interface

/-! # Fresh proposal streams and the separate online stream -/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open SigabaNeo.Fixed SigabaNeo.Hardware Driver

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

namespace Segments

/-- Every proposal is supplied its own full budget, including the three
comparison words. The online budget is disjoint from every proposal. -/
abbrev Blocks (s : Shape) :=
  (Fin s.sampling.proposals → Fin (8*s.perturbWords) → Fin 256) ×
  (Fin (8*s.onlineWords) → Fin 256)

def split (s : Shape) (t : ByteArray) : Blocks s :=
  (fun i j => stream t (8*(i.val*s.perturbWords)+j.val),
   fun j => stream t (8*(s.sampling.proposals*s.perturbWords)+j.val))

variable (s : Shape)

theorem draw (t : ByteArray) (B : Bank) (i : Fin s.sampling.proposals)
    (j : Fin (8*s.perturbWords)) :
    drawStart s B (stream t) i 4 j = (split s t).1 i j :=
  ite_eq_left (And.intro rfl j.isLt)

theorem finish (t : ByteArray) (B : Bank) (j : Fin (8*s.onlineWords)) :
    onlineStart s B (stream t) 4 j = (split s t).2 j :=
  ite_eq_left (And.intro rfl j.isLt)

private theorem at_byte (r : Tape (8*sampleCoins s)) (i : Fin (sampleCoins s)) :
    stream (tapeBytes r) i = digitsLE r i := by
  apply Fin.ext
  exact tapeBytes_get _ _ i.isLt

private theorem injective :
    Function.Injective (fun r : Tape (8*sampleCoins s) => split s (tapeBytes r)) := by
  intro a b eq
  apply digitsLE_injective
  funext i
  rw [← at_byte,← at_byte]
  have hi : i.val < 8*(s.sampling.proposals*s.perturbWords)+8*s.onlineWords :=
    i.isLt.trans_le (Nat.mul_add ..).le
  by_cases h : i.val < 8*(s.sampling.proposals*s.perturbWords)
  · let d := 8*s.perturbWords
    have dp : 0 < d := Nat.mul_pos (by decide) s.perturb_pos
    have lt : i.val < s.sampling.proposals*d := by
      rw [show s.sampling.proposals*d = 8*(s.sampling.proposals*s.perturbWords) by unfold d; ring]
      exact h
    let k : Fin s.sampling.proposals := ⟨i.val/d,(Nat.div_lt_iff_lt_mul dp).mpr lt⟩
    let j : Fin d := ⟨i.val%d,Nat.mod_lt _ dp⟩
    have addr : 8*(k.val*s.perturbWords)+j.val = i.val := by
      rw [show 8*(k.val*s.perturbWords) = d*k.val by unfold d; ring,Nat.add_comm]
      exact Nat.mod_add_div _ _
    have e := congrArg (fun z : Blocks s => z.1 k j) eq
    simpa only [split,addr] using e
  · let j : Fin (8*s.onlineWords) := ⟨i.val-8*(s.sampling.proposals*s.perturbWords),by omega⟩
    have addr : 8*(s.sampling.proposals*s.perturbWords)+j.val = i.val := by dsimp [j]; omega
    have e := congrArg (fun z : Blocks s => z.2 j) eq
    simpa only [split,addr] using e

noncomputable def equiv : Tape (8*sampleCoins s) ≃ Blocks s :=
  Equiv.ofBijective _ <| (Fintype.bijective_iff_injective_and_card _).mpr ⟨injective s,by
    change Fintype.card (Fin (2^(8*sampleCoins s))) = _
    rw [Fintype.card_fin]
    simp only [Blocks,Fintype.card_prod,Fintype.card_pi_const,Fintype.card_fin,
      sampleCoins,Shape.sampleWords]
    rw [pow_mul 2 8,show 2^8 = (256 : ℕ) from rfl,Nat.mul_add,pow_add,← pow_mul]
    rw [show 8*s.perturbWords*s.sampling.proposals = 8*(s.sampling.proposals*s.perturbWords)
      by ring]⟩

/-- Uniform over the entire product. In particular an early stop does
not condition the online randomness on the number of proposals. -/
theorem law :
    (uniformCoinBytes (sampleCoins s)).map (split s) =
      Cslib.Probability.PMF.uniformOfFintype (Blocks s) := by
  rw [tapeBytes_map]
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv (equiv s)

end Segments

end SigabaNeo.Lattices.GPU.Trapdoor
