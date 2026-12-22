import PE.ExpLUT.Practical.CircuitUniformPins

/-! Extract a single parameter-independent kernel and specialize it by
prepending constant writes. This result allows arbitrary unused memory,
so the specialized body can be relocated by the retry scheduler. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Param
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
open FinitePE
open ExpLUTSaved.EncNet (Frame padded)
open ExpLUTSaved.Uniform.Batch (Mem Bin Kernel Initial exec Ref Test Correct)
variable {α β : Type} {m n u v r : ℕ}

open Batch (mock view_mock steps_exact view)
variable {w : Pins α v} {s : Mem} {D : Ctx (FrameP α m n)}
def code (r : ℕ) (p : Plan (init m n w) D u) : List Bin :=
  (p.code.map (Instr.decode r)).map Bin.of

def write (m n : ℕ) (b : List Bool) (s : Mem) := exec (load (m+n+1) b) s

theorem read_code (t : FrameP α m n) (h : Initial m n t.2.2.val t.2.1.val s)
    (p : Plan (init m n w) D u) (le : D.len ≤ r)
    {a : Sig (FrameP α m n)} (b : Known D a) :
    Ref.read (exec (code r p) (write m n (bits w t.1) s)) (Ref.of (b.src.decode r)) = a t := by
  classical
  let y := fun t' : FrameP α m n => mock (if t' = t then write m n (bits w t.1) s
    else fun i => source w i t')
  have l : Layout (init m n w) y := by
    intro i f z e d
    change source w i = f at z
    subst f
    change view (y d) i = _
    unfold y
    rw [view_mock]
    split
    · subst d; exact ready w t h i e
    · rfl
  have d := b.read (p.sound (fun _ => []) l le).1 le t
  have k := (steps_exact [] (p.code.map (Instr.decode r)) (y t)).1
  have e : view (y t) = write m n (bits w t.1) s := by simp [y]
  rw [e] at k
  unfold code
  rw [←k]
  exact d

def install (m n : ℕ) (bs : List Bool) (k : Kernel) : Kernel :=
  {k with ops := load (m+n+1) bs ++ k.ops}

theorem install_run (m n : ℕ) (bs : List Bool) (k : Kernel) (s : Mem) :
    (install m n bs k).run s = k.run (write m n bs s) := by
  simp only [install,Kernel.run,Batch.exec_append,write]
  rfl

variable {c : Codec β} {f : FrameP α m n → Option β}

@[macro_inline] def body (p : Build (init m n w) u (Encoded c) f) : Kernel :=
  let r := width m n v+u
  ⟨code r p.2.1,Ref.of (p.2.2.1.src.decode r),(outputs r p.2.2.2.2.1.1).map Ref.of⟩

theorem body_ok (p : Build (init m n w) u (Encoded c) f)
    (t : FrameP α m n) (h : Initial m n t.2.2.val t.2.1.val s) :
    (install m n (bits w t.1) (body p)).run s = c.put (f t) := by
  rw [install_run]
  obtain ⟨D,l,b,y,⟨os,g⟩,j⟩ := p
  let r := width m n v+u
  have le : D.len ≤ r := by rw [l.exactLen]; exact Nat.add_le_add_left l.bound _
  have bo := read_code t h l le b
  let mem := exec (code r l) (write m n (bits w t.1) s)
  have ou : ((outputs r os).map Ref.of).map (Ref.read mem) = c.code.enc (y t) := by
    rw [←g t]
    simp only [outputs,List.map_map]
    exact List.map_congr_left fun i _ => read_code t h l le i.2
  change (if Ref.read mem (Ref.of (b.src.decode r))
    then ((outputs r os).map Ref.of).map (Ref.read mem) else []) = _
  unfold mem at *
  rw [bo,ou]
  by_cases hv : (f t).isSome
  · simp [j t hv,Codec.put]
  · simp [Option.not_isSome_iff_eq_none.mp hv,Codec.put]

theorem body_correct {S : Stage} {f : FrameP α S.coinCount S.inputBound → Option β}
    (p : Build (init S.coinCount S.inputBound w) u (Encoded c) f) (d : α)
    (e : ∀ t, c.put (f (d,t)) = S.eval t.2.val t.1.val) :
    Correct (install S.coinCount S.inputBound (bits w d) (body p)) S := by
  constructor
  intro a b s l h
  let t : Frame S.coinCount S.inputBound := (⟨b,l⟩,⟨a⟩)
  exact (body_ok p (d,t) h).trans (e t)

end ExpLUTSaved.Uniform.Param
