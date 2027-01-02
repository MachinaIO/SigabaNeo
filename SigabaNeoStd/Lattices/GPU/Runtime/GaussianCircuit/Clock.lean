import SigabaNeoStd.Circuit.Unsigned.Iterate
import SigabaNeoStd.Lattices.GPU.Runtime.GaussianCircuit.Resume
import SigabaNeoStd.Lattices.GPU.Runtime.GaussianCircuit.Fraction

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Sample
local notation "B" => (2^64 : ℕ)
local notation "D" => (B*B)


open NatWire
variable {C : Context} {v : Input} {r : C.Input} {i k f : ℕ} {d : Draw} {m : Mode}
  {s : State} {z : Word C stateWidth} {tape : TapeWord C v.words}

theorem Compatible.next (h : Compatible m s) (v : Input) (i : ℕ) :
    Compatible m (tick v i m s) := by
  by_cases hf : m = .fraction
  · exact fun _ ↦ hf
  have ordinary : s.frac ≠ true := fun e ↦ hf (h e)
  have e (n k : ℕ) (r : Draw) : (afterBelow m n k r).frac = false := by
    cases m <;> simp only [afterBelow,afterUnit] <;> first | contradiction | rfl | (split_ifs <;> rfl)
  unfold Compatible
  rw [tick,ite_eq_right ordinary]
  split
  · exact h
  · simp only [trial]
    split_ifs <;> simp [e,ask]

def advance (words denom : ℕ) (m : Mode) (t : TapeWord C words) (z : Word C stateWidth) :=
  let a := registers z
  z.share (pull words t a.result.cur (widthGates a)) fun u y ↦
    resumeGates denom m (registers u) (fetch y)

theorem advance_eq (h : Valid v) (t : TapeOk v i tape r)
    (ok : s.Fits v) (mode : Compatible m s) (e : z.bits r = stateBits s) :
    (advance v.words v.denom m tape z).bits r = stateBits (tick v i m s) := by
  have a := registers_eq h ok e
  have b : (widthGates (registers z)).read r = width s := by
    rw [width_eq _ _ (show (registers z).index.read r < B from
      (show ((registers z).view r).index < B by rw [a]; exact ok.2.1)),a]
  have hp : (registers z).result.cur.view r = s.cur := congrArg State.cur a
  have d := pull_eq h t (registers z).result.cur (widthGates (registers z))
    (by rw [hp]; exact ok.1) (by rw [b]; exact width_le _ ok.2.1)
  rw [hp,b] at d
  apply Word.share_eq
  intro E x u y hu hy
  have st := registers_eq h ok (hu.trans e)
  have job := fetch_eq h (read_fits v i ok.1 (width_le s ok.2.1)) (hy.trans d)
  rw [resumeGates_eq _ _ _ _ _ (by rw [st]; exact mode),st,job,resume_eq]

/-- Feed each step through a single register bank. No previous stage is
replicated when a branch uses its input in several places. -/
def clock (words denom : ℕ) (m : Mode) (k : ℕ) (t : TapeWord C words)
    (z : Word C stateWidth) :=
  Word.upper drawWidth (64+(128+1)) (z.iterate t k fun a b ↦ advance words denom m b a)

/-- A connected clock with input pins for the tape and state costs exactly
one transition per tick, including idle ticks after termination. -/
theorem clock_work (words denom : ℕ) (m : Mode) (k : ℕ) (t : TapeWord C words)
    (z : Word C stateWidth) (ht : t.net.schedule.count = 0) (hz : z.net.schedule.count = 0) :
    (clock words denom m k t z).net.schedule.count =
      k * (clock words denom m 1 t z).net.schedule.count := by
  simp only [clock,Word.upper,Word.slice_work,Word.iterate_work,ht,hz,
    Nat.zero_add,Nat.one_mul]

theorem clock_eq (h : Valid v) (t : TapeOk v i tape r) (done : FitsDraw v d)
    (p : Walk v i m s (stop d) k) (mode : Compatible m s)
    (e : z.bits r = stateBits s) (room : k ≤ f) :
    (clock v.words v.denom m f tape z).bits r = drawBits d := by
  induction f generalizing k s z with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    cases p
    rw [clock]
    exact (Word.split_bits (m:=drawWidth) (n:=64+(128+1)) e).1
  | succ f ih =>
    rw [clock,Word.iterate_succ]
    change (clock v.words v.denom m f tape
      (z.share tape (fun a b ↦ advance v.words v.denom m b a))).bits r = _
    cases p with
    | refl =>
      have fit : (stop d).Fits v := ⟨done.1,Nat.two_pow_pos _,done.2,h.denom.1⟩
      apply ih (.refl _) mode _ (Nat.zero_le _)
      apply Word.share_eq
      intro E x y u hy hu
      rw [advance_eq h (t.copy hu) fit mode (hy.trans e),tick_stop]
    | step fit q =>
      apply ih q (mode.next v i) _ (Nat.le_of_succ_le_succ room)
      apply Word.share_eq
      intro E x y u hy hu
      exact advance_eq h (t.copy hu) fit mode (hy.trans e)

def run (words denom : ℕ) (m : Mode) (rate fee : ℕ)
    (t : TapeWord C words) (a : Registers C) :=
  a.pack.share t fun z u ↦ clock words denom m (rate*(64*words+63)+fee) u z

theorem run_eq {rate fee : ℕ} (h : Valid v) (t : TapeOk v i tape r) (done : FitsDraw v d)
    (p : Path v i m s (stop d) rate fee) (valid : s.cur.Valid v.words)
    (mode : Compatible m s) (a : Registers C) (start : a.view r = s) :
    (run v.words v.denom m rate fee tape a).bits r = drawBits d := by
  obtain ⟨_,n,w,b⟩ := p
  have bound : v.budget s.cur ≤ 64*v.words+63 := by
    have := valid.avail
    unfold Input.budget Cursor.remaining Cursor.left
    omega
  apply Word.share_eq
  intro E x y u hy hu
  rw [Registers.pack_eq,start] at hy
  apply clock_eq h (t.copy hu) done w mode hy
  have := Nat.mul_le_mul_left rate bound
  omega

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
