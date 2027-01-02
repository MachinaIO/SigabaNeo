import SigabaNeoStd.Lattices.GPU.Runtime.NttState
import SigabaNeoStd.GPU.PTX.Block.Collect

namespace SigabaNeo.Lattices.GPU.Runtime.Ntt
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7500000

open Regs Reduction DoubleWord BitOps SigabaNeo.Lattices.NTT
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {p j k m n a y : ℕ} {N : Mem} {s z : Thread}

open IntOp
variable {c : v.BlockId}

/-! Between successive block barriers, the 256 lanes have disjoint
write sets. Extend the frame to the CTA's entire row set before composing
phases, so it also covers completed and not-yet-visited rows. -/
variable {X Y : State v.call.Id} {f : v.call.Id → Thread} {w : ℕ → Loc → Prop}
  {finish : v.call.Id → Thread}

def Runs (P : Machine v.call.Id) (c : v.BlockId) (X Y : State v.call.Id) :=
  Spec P (blockOf c) 2 (access (v.writes c)) (v.writes c) X Y

def Reached (P : Machine v.call.Id) (c : v.BlockId) (X : State v.call.Id)
    (M : Mem) (finish : v.call.Id → Thread) :=
  ∃ f : v.call.Id → Thread, Runs P c X ⟨f,M⟩ ∧ ∀ a, Live (f (c,a)) (finish (c,a))

theorem gateAt (d : Device v.call P L code true) (live : Live s (v.gate L t p j)) :
    reached (P.env t) s .cta := by
  rw [reached,d.code,live.pc]
  cases j <;> rfl

theorem gateWait (d : Device v.call P L code true) (live : Live s (v.gate L t p j)) :
    Waiting P 0 t s := .inr ⟨.cta,by decide,gateAt d live⟩

theorem gateSync (d : Device v.call P L code true)
    (go : Runs P c X ⟨f,M⟩) (live : ∀ a, Live (f (c,a)) (v.gate L (c,a) p j)) :
    Runs P c X (advance ⟨f,M⟩) ∧
    ∀ a, Live (resume (f (c,a))) (v.resumeAt L (c,a) p j) := by
  refine ⟨Spec.blockSync go d.geometry ?_,fun a => ?_⟩
  · rintro ⟨k,i⟩ q
    change k = c at q
    subst k
    exact ⟨(live i).safe,gateAt d (live i)⟩
  · cases j <;> exact ⟨(live a).adv.pc,(live a).safe,(live a).reg⟩

theorem finishBlock (d : Device v.call P L code true)
    (free : Stride.Independent n (ro 1) w w)
    (cover : ∀ l, W l ↔ ∃ i < n, w i l)
    (sub : ∀ l, W l → v.writes c l)
    (frame : ∀ l, ¬W l → N l = X.mem l)
    (start : v.call.Id → Thread)
    (live : ∀ a, Live (X.thread (c,a)) (start (c,a)))
    (body : ∀ a : Fin 256, Pass P (c,a) (Stride.stripe w n 256 a.val) X.mem
      (start (c,a)) N (finish (c,a)))
    (waiting : ∀ t s, Live s (finish t) → Waiting P 0 t s) :
    Reached P c X N finish := by
  obtain ⟨g,step,done⟩ := free.block (P:=P) (x:=X) (N:=N) (c:=c) (m:=256)
    (R:=access (v.writes c)) (by decide) (fun _ => Or.inl)
    (fun i hi l a => .inr (sub _ ((cover l).mpr ⟨i,hi,a⟩))) cover
    (fun a s => Live s (finish (c,a))) (fun a => body a _ (live a))
    (fun a s => waiting (c,a) s)
  refine ⟨g,?_,done⟩
  have run := step.keep sub (fun _ => Or.inr) (fun l _ free => (frame l free).symm)
  refine run.cta (fun t _ => d.code t) rfl ?_
  intro t u ht hu
  rw [d.geometry.cta,d.geometry.cta]
  exact congrArg Fin.val (hu.trans ht.symm)

theorem Reached.prepend (later : Reached P c Y N finish)
    (first : Runs P c (initial P) Y) (r : Accesses P.init Y.mem (ro 1)) :
    Reached P c (initial P) N finish := by
  obtain ⟨g,last,done⟩ := later
  refine ⟨g,Spec.overwrite first last ?_,done⟩
  rintro l (hl|hl) free
  · exact r.eq l hl
  · exact (free hl).elim


end SigabaNeo.Lattices.GPU.Runtime.Ntt
