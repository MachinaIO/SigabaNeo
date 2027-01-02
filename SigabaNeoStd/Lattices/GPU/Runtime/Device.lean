import SigabaNeoStd.Lattices.GPU.Runtime.Bus
import SigabaNeoStd.GPU.PTX.Block.Warps

namespace SigabaNeo.Lattices.GPU.Runtime
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

/-! Connecting per-lane proof obligations to the decoded artifact.
All legal allocations and all initial output and scratch bytes are quantified
by the execution predicate. No choice of base address enters a kernel proof. -/

variable {a : ℕ} {p : Invocation a} {P : Machine p.Id} {L : PtxHeapLayout a 1}
  {t : p.Id} {C : List PInstr} {ntt : Bool}

def Invocation.special (ntt : Bool) : List Lachesis.PTX.SReg :=
  if ntt then [.ctaid .x,.tid .x,.ntid .x,.nctaid .x] else Lanes.order

structure Device (p : Invocation a) (P : Machine p.Id) (L : PtxHeapLayout a 1)
    (C : List PInstr) (ntt : Bool := false) : Prop where
  code : ∀ t, (P.env t).code = C
  regs : ∀ t, Live (P.env t).start (p.start t ntt)
  io : ∀ t, Arena p L (P.env t) P.init
  zero : ∀ j < 4, P.init (.heap 5 j) = .num 0
  geometry : Geometry P

private theorem beginLane {d : KDecoded} {ℓ : KLaunch} (h : d.sregs = Invocation.special ntt)
    (c : ℓ.grid = (p.grid.toNat,1,1)) (b : ℓ.block = (256,1,1)) (t : p.Id) :
    Live (ℓ.env d t.1 t.2).start (p.start t ntt) := by
  have hc : t.1.val < p.grid.toNat := by have := t.1.isLt;omega
  have ht : t.2.val < 256 := t.2.isLt
  apply (Live.refl (s := (ℓ.env d t.1 t.2).start) rfl).cut rfl
  cases ntt
  · simp only [Invocation.special,Lanes.order,ite_false,Bool.false_eq_true] at h
    simp only [Scalar.holds,KLaunch.env,threadEnv,Env.start,h,KLaunch.clusters,c,b]
    change some (t.1.val % p.grid.toNat) = some t.1.val ∧ some 256 = some 256 ∧
      some (t.2.val % 256) = some t.2.val ∧ some p.grid.toNat = some p.blocks ∧ True
    rw [Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt ht]
    exact ⟨rfl,rfl,rfl,congrArg some p.grid_eq,trivial⟩
  · simp only [Invocation.special,ite_true] at h
    simp only [Scalar.holds,KLaunch.env,threadEnv,Env.start,h,KLaunch.clusters,c,b]
    change some (t.1.val % p.grid.toNat) = some t.1.val ∧ some (t.2.val % 256) = some t.2.val ∧
      some 256 = some 256 ∧ some p.grid.toNat = some p.blocks ∧ True
    rw [Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt ht]
    exact ⟨rfl,rfl,rfl,congrArg some p.grid_eq,trivial⟩

theorem Invocation.certify {prog : PtxProgram} {art : Artifact} {status : UInt32} {f : ℕ → ℕ}
    (decode : decodePtx art = some prog) (signature : Signature prog.decoded art.symbol 0)
    (regs : prog.decoded.sregs = Invocation.special ntt)
    (pos : 0 < p.work) (fits : p.Fits)
    (run : ∀ {P : Machine p.Id} {L : PtxHeapLayout a 1}, Device p P L prog.decoded.body ntt →
      Executes P p.call.outputBytes status (fun _ => (p.output f).encode)) :
    p.Correct art f status := by
  refine ⟨by rw [Buffer.size_encode];exact fits,prog,decode,?_⟩
  have h := p.step_pos pos
  have hg := p.grid_eq
  have hn : 0 < p.grid.toNat := by unfold step at h;omega
  refine ⟨Grid.config p.grid,rfl,hn,Nat.zero_lt_one,Nat.zero_lt_one,
    by change 0 < 256;decide,Nat.zero_lt_one,Nat.zero_lt_one,?_⟩
  intro L ok scratch out
  let ℓ := abiLaunch p.call.launch p.params p.call.inputs p.tape.encode p.call.outputBytes
    p.scratch L scratch out
  have adm : ℓ.Admits prog.decoded :=
    admits (grid:=p.grid) (threads:=256) (sm:=0) (coop:=false) signature hn
      (by have := p.blocks_lt;omega) (by decide) (by decide) _ _ _ _ _ _ _ _ ok scratch out
  have io := arena (p:=p) (cfg:=p.call.launch) (d:=prog.decoded) signature ok scratch out adm
  refine ⟨adm,run (P:=ℓ.prog prog.decoded) (L:=L) ⟨fun _ => rfl,?_,fun t => io t.1 t.2,(io 0 0).zero,
    ⟨fun _ => rfl,fun _ => rfl⟩⟩⟩
  exact beginLane (ℓ:=ℓ) regs rfl rfl

end SigabaNeo.Lattices.GPU.Runtime
