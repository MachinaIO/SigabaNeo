import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Retry
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Key

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.SamplePlan
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Store
variable {C : Context} {s : Shape} {r : C.Input} {w used count : ℕ}

def counts (s : Shape) (z : Last s C) :=
  (counter s (Word.lower 32 (64+width s) z)).cat (Word.upper 32 (64+width s) z)

def selected (s : Shape) (z : Last s C) := bank s (Word.lower 32 (64+width s) z)

/-- Finish exactly once. The discarded record has a cleared vector and a
poisoned device status. The host retains its own status and counters. -/
def complete (h : s.Valid) (t : Word C w) (z : Last s C) :=
  let a := selected s z
  let y := memory s a
  let invalid := (y.fill 6 0 s.outStatus 0).fill 6 s.outStatus 8 255
  let rejected := ((counts s z).cat ((status s a).low 32)).cat (invalid.raw 6 0 s.outBytes)
  let onlineInput := install s a t
  let result := onlineInput.share (.constant 0 0) fun x _ ↦ Pass.run (online (device s) h) x
  let accepted := result.share (counts s z) fun x c ↦
    let b := memory s x
    let record := b.fill 4 0 (8*s.onlineWords) 255
    (c.cat ((b.word 6 s.outStatus 4).low 32)).cat (record.raw 6 0 s.outBytes)
  Word.choose ((status s a).eq (lit 0)) accepted rejected

theorem complete_eq (h : s.Valid) (t : Word C w) {z : Last s C}
    {b : BitVec (width s)} (hz : z.bits r = BitVec.ofNat 32 used ++ (BitVec.ofNat 64 count ++ b)) :
    (complete h t z).bits r =
      ((Sampler.complete s (Driver.bytes (t.bits r)) used count (read s b)).value (device s)).encode := by
  obtain ⟨i,f⟩ := Word.split_bits (m:=32) (n:=64+width s) hz
  obtain ⟨c,v⟩ := Word.split_bits (m:=64) (n:=width s) f
  have hc : (counts s z).bits r = BitVec.ofNat 64 count ++ BitVec.ofNat 32 used := by
    rw [counts,Word.bits_cat,counter,c,i]
  have hv : (selected s z).bits r = b := v
  rw [complete,Word.bits_choose,NatWire.test_eq,status_eq,hv,read_lit,Sampler.complete]
  by_cases ok : Sampler.status s (read s b) = 0
  · rw [ite_eq_left (decide_eq_true ok),ite_eq_left ok,Sampler.value,Sampler.value]
    apply Word.share_eq
    intro D d x y hx hy
    have out : read s (x.bits d) = Sample.online s (device s)
        (onlineStart s (read s b) (Driver.bytes (t.bits r))) := by
      rw [hx]
      apply shared _ _ _ _ (fun e ↦ read s e = _)
      intro E e j _ hj _
      rw [read,Pass.run_eq,hj]
      change Sample.online s (device s) (read s ((install s (selected s z) t).bits r)) = _
      rw [install_eq,hv]
    rw [Word.bits_cat,Word.bits_cat,hy,hc,bits_low,Ram.read_word,Ram.raw_zero,
      Ram.read_fill,memory,read_wires]
    unfold read at out
    rw [out]
    rfl
  · rw [ite_eq_right (show ¬decide (Sampler.status s (read s b) = 0) = true by simp [ok]),
      ite_eq_right ok,Sampler.value,Word.bits_cat,Word.bits_cat,hc,bits_low,status_eq,hv,
      Ram.raw_zero,Ram.read_fill,Ram.read_fill,memory,read_wires,hv]
    rfl

def generate (h : s.Valid) (initial : Bank) (x : Word C (8*s.keyBytes))
    (y : Word C (8*s.targetBytes)) (t : Word C w) :=
  let z := attempts h (s.sampling.proposals-1) 0 t (Ram.input initial x y) (.constant 64 0)
  t.share z (complete h)

theorem generate_eq (h : s.Valid) (initial : Bank) (x : Word C (8*s.keyBytes))
    (y : Word C (8*s.targetBytes)) (t : Word C w) (r : C.Input) :
    (generate h initial x y t).bits r =
      ((Sampler.sample s (Driver.bytes (t.bits r))
        (Driver.input (s:=s) initial (x.bits r) (y.bits r))).value (device s)).encode := by
  have last := attempts_eq h t (Ram.input initial x y) (r:=r) (c:=.constant 64 0)
    (count:=0) (Word.bits_constant ..) 0 (s.sampling.proposals-1)
  rw [target,Nat.sub_add_cancel h.sampling.proposals,Ram.input_eq (s:=s)] at last
  obtain ⟨i,c,b,code,e⟩ := last
  rw [generate,Sampler.sample,e]
  apply Word.share_eq
  intro D d a z ha hz
  rw [complete_eq h a (hz.trans code),ha]

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.SamplePlan
