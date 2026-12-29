import PE.ExpLUT.FFTTimeline

/-!
# Schedule buffers

Use disjoint front and back prefixes in two existing scratch banks.
A snapshot copy grows the reverse prefix, so all accesses use forward
offsets. Each entry is one word, regardless of the live parent count.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree

variable {D : Dims} {κ r R v j i : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {z a b : String} {field : Slot → ℕ}

def Recorded (s : Bank D) (z : String) (R r : ℕ) (field : Slot → ℕ) (i : ℕ) :=
  ∀ j < i, s z j = ↑(field (entry r j)) ∧
    s z (2^R + j) = ↑(field (flip (entry r (i-1-j))))

theorem Recorded.same (hs : Recorded s z R r field i) (eq : t z = s z) :
    Recorded t z R r field i := by unfold Recorded; rw [eq]; exact hs

theorem record_run (h : Sweep.Bounds D p e r R v) (alloc : 2^R ≤ span p) (hi : i < limit r) (tick : e "epoch" = i)
    (hz : z ∈ localNames) (ha : a ∈ localNames) (hb : b ∈ localNames)
    (za : a ≠ z) (zb : b ≠ z)
    (orig : Recorded s z R r field i) (fwd : s a 0 = ↑(field (entry r i)))
    (rev : s b 0 = ↑(field (flip (entry r i)))) :
    ∃ t, Runs D κ p e (record z a b) s t ∧ Preserves s t [z] ∧
      Recorded t z R r field (i+1) := by
  let F := 2^R
  have pos : 0 < F := Nat.two_pow_pos _
  have fit : F ≤ span p := alloc
  have lt : i < F := hi.trans_le (room h)
  have h1 : FitsRef D κ p e (ptr z (.add "F" 1)) F := by
    simp [FitsRef,ptr,Index.eval,Size.eval,cap_local hz,h.f]
    unfold F at *
    omega
  have h2 : FitsRef D κ p e (ptr z "F") F := by
    simp [FitsRef,ptr,Index.eval,Size.eval,cap_local hz,h.f,F]
    unfold F at *
    omega
  have h3 : FitsRef D κ p e (ptr z "F") := by
    simp [FitsRef,ptr,Index.eval,Size.eval,cap_local hz,h.f]
    unfold F at *
    omega
  have h4 : FitsRef D κ p e (cell z "epoch") := by
    simp [FitsRef,cell,Index.eval,Size.eval,cap_local hz,tick]
    omega
  let u := writeRange s z (F+1) F (fun j => s z (F+j))
  let w := put u z F (s b 0)
  let t := put w z i (s a 0)
  have r1 : Runs D κ p e (.copy (ptr z (.add "F" 1)) (ptr z "F") "F") s u := by
    simpa [u,ptr,Index.eval,Size.eval,h.f,F] using
      Runs.copy (s := s) (sz := "F") h.f h1 h2
  have r2 : Runs D κ p e (.copy (ptr z "F") (ptr b) 1) u w := by
    simpa [w,Stripes.set,Stripes.get,ptr,Index.eval,Size.eval,h.f,F,u,writeRange,zb] using
      Runs.copy_one (s := u) h3 (x := ptr b) (local_fits hb)
  have r3 : Runs D κ p e (.copy (cell z "epoch") (ptr a) 1) w t := by
    simpa [t,Stripes.set,Stripes.get,cell,ptr,Index.eval,Size.eval,tick,w,u,put,writeRange,za] using
      Runs.copy_one (s := w) h4 (x := ptr a) (local_fits ha)
  refine ⟨t,.cons r1 (.cons r2 (.cons r3 .nil)),?_,?_⟩
  · intro x hx
    simp at hx
    simp [t,w,u,put,writeRange,hx]
  intro j hj
  constructor
  · by_cases eq : j = i
    · simp [t,put,eq,fwd]
    · have old := (orig j (by omega)).1
      simp only [t,w,u,put,writeRange,Function.update_self,Function.update_of_ne eq,
        Function.update_of_ne (show j ≠ F by omega),
        ite_eq_right (show ¬(F+1 ≤ j ∧ j < F+1+F) by omega),old]
  · have ne : F+j ≠ i := by omega
    cases j with
    | zero => simp [t,w,put,F,show 2^R ≠ i by omega,rev]
    | succ j =>
      have old := (orig j (by omega)).2
      have valid : F+1 ≤ F+j.succ ∧ F+j.succ < F+1+F := by omega
      change s z (F+j) = _ at old
      change t z (F+j.succ) = _
      simp only [t,w,u,put,writeRange,Function.update_self,Function.update_of_ne ne,
        Function.update_of_ne (show F+j.succ ≠ F by omega),ite_eq_left valid]
      rw [show F+j.succ-(F+1) = j by omega,old]
      rw [show i+1-1-j.succ = i-1-j by omega]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
