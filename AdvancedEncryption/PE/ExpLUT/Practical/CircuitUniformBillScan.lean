import PE.ExpLUT.Practical.CircuitUniformBillInvoke
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Meter
open Batch Batch.Macro Portable Turing.MultiTapeTM
open Assembler (Op unary lit truth)
variable {m n i j k r u v w t b a d : ℕ} {x y z : List Bool} {A : Type}

variable (s : Scale n w) {p : Depth.Scan} (e : FitsScan p n) (d₁ : t ≤ n) (d₂ : t*n ≤ w)
  (mc : m ≤ 2*w)
open Depth.Scan
open SigabaNeo.Tape.Reject (length_msbBits)

include s e d₁ d₂
theorem dims : p.size t ≤ 5*w := by
  have a := (Nat.mul_le_mul_left t e.col).trans d₂
  have b := (Nat.mul_le_mul_left t e.row).trans d₂
  have uf := e.fixed
  have uw := s.wide
  have := s.pos
  unfold size; omega

include mc
theorem floorplan :
    p.check m t ≤ 7*w ∧ p.loc m t ≤ 9*w ∧ p.work m t ≤ 12*w := by
  have a := dims s e d₁ d₂
  have b := e.seed
  have l := s.pos
  have h := s.wide
  unfold work loc check; omega

theorem passes : Bill w (13*w) (((List.range t).flatMap (p.layer m t)).flatMap Bin.bits) := by
  have f := e.fixed
  have u := s.pos
  have l := s.wide
  obtain ⟨_,g,h⟩ := floorplan s e d₁ d₂ mc
  rw [List.flatMap_assoc]
  apply Bill.le (flat (n := 13*n) ?_) (by rw [List.length_range,Nat.mul_left_comm]; omega)
  intro i hi
  rw [layer,List.flatMap_append]
  apply Bill.le (Bill.add (compare s (by rw [length_msbBits]; omega) (by omega) (by omega))
    (call s e.body (by omega) (by omega) ?_ ?_)) (by omega)
  · have a := e.col
    have b := e.row
    have c := e.seed
    simp only [args,Depth.refs,List.length_append,List.length_cons,List.length_map,List.length_range]
    omega
  · intro x hx
    have := p.bound m (List.mem_range.mp hi) x hx
    omega

theorem scanBill : Bill w (17*w) ((p.before m t).flatMap Bin.bits) := by
  obtain ⟨a,g,h⟩ := floorplan s e d₁ d₂ mc
  have c := e.seed
  have f := e.fixed
  have u := s.pos
  have l := s.wide
  have k : p.seed.length ≤ n := c
  have a' : Bill w (2*n) ((p.init m t).flatMap Bin.bits) := by
    apply Bill.le (gateList s ?_) (by simp [init,Param.load]; omega)
    intro x hx
    rcases List.mem_cons.mp hx with rfl|v
    · simp only [copyBit,Bin.top]; omega
    exact (load v).trans (by omega)
  have b' : Bill w n ((Depth.copy (m+p.fixed) (Depth.refs (p.loc m t+1) p.q)).flatMap Bin.bits) := by
    apply Bill.le (transfers s ?_ ?_) (by simp [Depth.refs]; omega)
    · simp [Depth.refs]; omega
    intro i hi
    exact (window hi).trans (by omega)
  have c' : Bill w 1 (p.guard m t).bits := gate s (by simp only [Depth.Scan.guard,packed,Bin.top]; omega)
  rw [before,loop,commitState,List.flatMap_append,List.flatMap_append,List.flatMap_append,
    List.flatMap_singleton]
  exact ((a'.add (passes s e d₁ d₂ mc)).add (b'.add c')).le (by omega)

theorem linkBill {c : Call} (v : Bill w (50*w) (unfoldBook c.1 c.2)) :
    Bill w (160*w) (p.link m t c) := by
  have l := s.pos.trans s.wide
  have x := dims s e d₁ d₂
  have b := (reader s m (p.size t) (by omega)).add
    ((scanBill s e d₁ d₂ mc).add (v.drop (inputBits m p.packed).length))
  have z := b.le (show p.size t+2+(17*w+50*w) ≤ 75*w by omega)
  have f : 150*w ≤ w*(150*w) := Nat.le_mul_of_pos_left _ l
  simp only [link,Bill,List.length_append,Assembler.unary_length] at z ⊢
  rw [Nat.mul_assoc] at z ⊢
  omega

end Meter
end ExpLUTSaved.Uniform
