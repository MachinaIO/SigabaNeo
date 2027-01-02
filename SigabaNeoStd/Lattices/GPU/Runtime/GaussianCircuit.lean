import SigabaNeoStd.Lattices.GPU.Runtime.GaussianSample
import SigabaNeoStd.Lattices.GPU.Runtime.GaussianCircuit.Proposals

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open NatWire Network Sample

namespace GaussianSample

open Nand
variable {C : Context}

private def wordTape (n : ℕ) (x : Bus C) (i : ℕ) :=
  ports 8 n (fun j ↦ x (i*n+j))

private def beginning (C : Context) : Position C := ⟨lit 0,lit 0,lit 0⟩

private def sampleWire (v : Input) (x : Bus C) (i : ℕ) :=
  if v.words = 0 then lit (2^64)
  else NatWire.ofWord (proposals v v.attempts (wordTape v.words x i) (beginning C))

/-- The specification carries sample data. Replacing it cannot change a
single wire. Only the explicit tape port supplies the bits. -/
private theorem wiring (v : Input) (data : Words) (f : ℕ) :
    @proposals {v with x := data} f = @proposals v f := by
  induction f with
  | zero => rfl
  | succ f ih =>
    funext E t p
    rw [proposals,proposals]
    simp only [ih]
    rfl

/-- With no tape even the sign bit is unavailable. The reply is fixed at
construction, so this case needs neither a draw nor a proposal circuit. -/
private theorem empty_choice {v : Input} (h : Valid v) (i : ℕ) (e : v.words = 0) :
    v.choice i = none := by
  have b : v.budget .empty = 0 := by simp [Input.budget,Cursor.remaining,Cursor.left,Cursor.empty,e]
  have stop : (v.attempt i .empty).ok = false := by
    by_cases box : v.box
    · have bd := (belowLimit (v:=v) i (Cursor.start _) (Nat.succ_pos v.bound)
        (by have := h.bound; omega)).2.1
      have miss : (v.read i (v.below i (v.bound+1) .empty).cur 1).ok = false := by
        rw [Input.read,ite_eq_right (Nat.not_le.mpr (Nat.lt_succ_of_le (bd.trans b.le)))]
      simp only [Input.attempt,Input.lengthDraw,box,↓reduceIte]
      rw [ite_eq_right (not_lt.mpr (Nat.two_pow_pos _))]
      simp [Input.candidate,Input.magnitude,box,miss]
    · have u := (unit_ok h i (Cursor.start _)).1
      have dead : (v.unit i .empty).ok = false := by
        cases a : (v.unit i .empty).ok
        · rfl
        · have := u.strict a; omega
      have off : v.box = false := Bool.eq_false_iff.mpr box
      simp [Input.attempt,Input.lengthDraw,off,Input.runLength,Input.geometric,
        u.failed dead,Input.candidate,Input.magnitude,dead]
  unfold Input.choice
  cases v.attempts <;> simp [Input.loop, stop]

private theorem sampleWire_eq {v : Input} (h : Valid v) (x : Bus C) (r : C.Input) (i : ℕ) :
    let u := {v with x := values x r}
    (sampleWire v x i).read r = Sample.packed (u.word i) (u.bad i) := by
  let u := {v with x := values x r}
  have hu : Valid u :=
    ⟨h.shape,h.posNum,h.numerator,h.precision,h.bound,h.center,h.centerMax,h.capacity,
      h.attempts,h.trials⟩
  by_cases e0 : v.words = 0
  · have no := empty_choice hu i e0
    change (sampleWire v x i).read r = Sample.packed (u.word i) (u.bad i)
    rw [sampleWire,ite_eq_left e0,read_lit,Input.word,Input.bad,no]; rfl
  have tape : TapeOk u i (wordTape v.words x i) r := by
    intro j hj
    rw [wordTape,lane_ports _ _ _ hj];rfl
  have e : (beginning C).view r = Cursor.empty := by
    simp only [beginning,Position.view,read_lit,Cursor.empty]
  have good := proposals_eq hu tape (beginning C) (by rw [e];exact Cursor.start _) v.attempts
  rw [e] at good
  have hd : @proposals u v.attempts = @proposals v v.attempts :=
    wiring v (values x r) _
  erw [hd] at good
  change (sampleWire v x i).read r = Sample.packed (u.word i) (u.bad i)
  rw [sampleWire,ite_eq_right e0,NatWire.read_ofWord,good,BitVec.toNat_ofNat]
  change Sample.packed (u.word i) (u.bad i) % 2^65 = _
  apply Nat.mod_eq_of_lt
  have := word_lt hu i
  unfold Sample.packed; split <;> omega

def Input.reply (v : Input) : Reply 1 :=
  .single (status v.fmt.work v.bad) (v.call.output v.value).encode

def sampler (v : Input) : Sampler where
  name := ⟨"GaussianSample",by decide⟩
  call := v.call.call
  count := v.call.tape.count
  image := gaussianSampleArt
  spec x := Input.reply {v with x := x}
  gates x := format v.fmt (sampleWire v x)

theorem computes (v : Input) (h : Valid v) : (sampler v).Computes := by
  intro C x r
  let u := {v with x := values x r}
  have hu : Valid u :=
    ⟨h.shape,h.posNum,h.numerator,h.precision,h.bound,h.center,h.centerMax,h.capacity,
      h.attempts,h.trials⟩
  apply format_eq v.fmt h.shape _ _ u.word u.bad _ (word_lt hu)
  intro i _
  exact sampleWire_eq h x r i

private theorem certified (v : Input) (h : Valid v) (fits : v.call.Fits) :
    (sampler v).kernel.Correct (sampler v).circuit .interleaved ∧
    Law v.call.call v.call.tape.count gaussianSampleArt (fun x => Input.reply {v with x := x}) := by
  apply Sampler.certify _ (computes v h)
  · intro x
    exact (Invocation.output (Input.call {v with x := x}) (Input.value {v with x := x})).size_encode
  · intro x
    exact correct {v with x := x} ⟨h.shape,h.posNum,h.numerator,h.precision,h.bound,h.center,h.centerMax,h.capacity,h.attempts,h.trials⟩ fits

theorem kernel_correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    (sampler v).kernel.Correct (sampler v).circuit .interleaved :=
  (certified v h fits).1

theorem distribution (v : Input) (h : Valid v) (fits : v.call.Fits) :
    Law v.call.call v.call.tape.count gaussianSampleArt (fun x => Input.reply {v with x := x}) :=
  (certified v h fits).2


end GaussianSample

end SigabaNeo.Lattices.GPU.Runtime
