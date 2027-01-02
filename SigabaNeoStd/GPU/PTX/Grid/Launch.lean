import SigabaNeoStd.GPU.PTX.Grid.Geometry
import SigabaNeoStd.GPU.PTX.Grid.Word
import SigabaNeoStd.GPU.PTX.Grid.Semantics

namespace PtxSym.Grid
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T E : Type} {P : Prog T Nat Nat Loc Reg} {n : ℕ}

/-- A proof over the six ABI arguments and the actual special registers.
The initial state is arbitrary subject to those register values. -/
def Elementwise {a : ℕ} (C : List PInstr) (N : ℕ) (params : List UInt64)
    (M : Fin a → ℕ) (ins : Fin a → ByteArray) (f : ℕ → UInt64) : Prop :=
  ∀ (Q : Prog Unit Nat Nat Loc Reg) (WL : Loc → Prop)
    (pA iD oD : UInt64) (inA : Fin a → UInt64) (outA sA : UInt64),
    Context Q WL C N params M ins pA iD oD inA outA sA →
    ∀ c t, c < 2^31 → t < 256 → ∀ s, Abs s 0 (initial c t) →
      Done Q WL s (c*256+t) N (f (c*256+t))

theorem blocks_exact {N : ℕ} (h : N ≤ (2^31-1)*256) :
    (blocksFor N).toNat = (N+255)/256 := by
  unfold blocksFor
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- A lane may own several discontiguous words, e.g. the same coefficient
in each component of the output. The launch size counts lanes. -/
theorem terminates_partition {prog : PtxProgram} {C : List PInstr} {n0 n1 n2 n3 n4 n5 : String}
    (K : KernelOk prog.decoded C n0 n1 n2 n3 n4 n5)
    {initialRegs : ℕ → ℕ → SymRegs}
    (ks : ∀ {ℓ : KLaunch} {b : UInt32} (t : Threads (resize ℓ b)),
      Abs (((resize ℓ b).prog prog.decoded).env t).start 0 (initialRegs t.1 t.2))
    {work N : ℕ} (hpos : 0 < work) (hmax : work ≤ (2^31-1)*256)
    (params : List UInt64) {a : ℕ} (M : Fin a → ℕ)
    (ins : Fin a → ByteArray) (hsz : ∀ i, (ins i).size = 8 * M i)
    (f : ℕ → UInt64) (out : ByteArray) (hsize : out.size = 8*N)
    (hbytes : ∀ o (ho : o < out.data.size), out.data[o] = wordByte (f (o/8)) (o%8))
    (p : Partition work N f)
    (hrun : ∀ (Q : Prog Unit Nat Nat Loc Reg) (WL : Loc → Prop)
      (pA iD oD : UInt64) (inA : Fin a → UInt64) (outA sA : UInt64),
      Context Q WL C N params M ins pA iD oD inA outA sA →
      ∀ c t, c < (work+255)/256 → t < 256 → ∀ s, Abs s 0 (initialRegs c t) →
        Complete Q WL s (c*256+t) (p.writes (c*256+t))) :
    semantics.Terminates prog (some (config (blocksFor work))) params a 1 ins (fun _ => 8)
      ByteArray.empty (fun _ => 8*N) (fun _ => 8) 0 [] 0 (fun _ => out) := by
  let b := blocksFor work
  have heq : b.toNat = (work+255)/256 := blocks_exact hmax
  have hb : 0 < b.toNat := by omega
  have hb' : b.toNat < 2^31 := by omega
  refine ⟨config b, rfl, hb, by simp [config], by simp [config],
    by simp [config], by simp [config], by simp [config], ?_⟩
  intro L hL initScratch initOut
  let ℓ := launch1 params ins ByteArray.empty N 0 L initScratch initOut
  let actual := resize ℓ b
  let P := actual.prog prog.decoded
  obtain ⟨hadm, hcoin, hfact⟩ := launch_ctx K params M ins hsz ByteArray.empty L hL
    initScratch initOut (writable N) (fun o ho => .inl ⟨o, ho, rfl⟩)
    (by rintro v j (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h) (by
      rintro k _ h5 h6 o (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> injection h with hk
      · exact h6 hk
      · exact h5 hk)
  have hctx : Context (ℓ.prog prog.decoded) (writable N) C N params M ins
      (UInt64.ofNat L.paramsAddr) (UInt64.ofNat L.inViewsDescAddr)
      (UInt64.ofNat L.outViewsDescAddr) (fun i => UInt64.ofNat (L.inAddrs i))
      (UInt64.ofNat (L.outAddrs 0)) (UInt64.ofNat L.statusAddr) := by
    refine ⟨hcoin.toCtx, hcoin.p5, ?_, fun j hj => .inr ⟨j,hj,rfl⟩⟩
    have hstatus := hfact.stA_lt
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hfact.status
  refine ⟨admits_resize (b := b) hadm K.onlyP K.ext K.dirs K.peers hb hb', ?_⟩
  exact execute_words (P := P) hsize hbytes (fun _ => K.simple)
    (prog_init_ok prog.decoded actual) (prog_space_ok prog.decoded actual)
    (index (ℓ := actual)) (index_injective (ℓ := ℓ) (b := b))
    (index_cover ℓ (b := b) (by omega)) (fun i hi => index_cover ℓ (b := b) (by omega))
    p (fun t => hrun _ _ _ _ _ _ _ _ (context_resize K.onlyP K.ext hctx t) t.1 t.2
      (lt_of_lt_of_eq t.1.isLt ((nctas_resize ℓ b).trans heq))
      (lt_of_lt_of_eq t.2.isLt (threads_resize ℓ b)) _ (ks t))

theorem terminates {prog : PtxProgram} {C : List PInstr} {n0 n1 n2 n3 n4 n5 : String}
    (K : KernelOk prog.decoded C n0 n1 n2 n3 n4 n5)
    (ks : prog.decoded.sregs = [.ctaid .x, .ntid .x, .tid .x])
    {N : ℕ} (hpos : 0 < N) (hmax : N ≤ (2^31-1)*256)
    (params : List UInt64) {a : ℕ} (M : Fin a → ℕ)
    (ins : Fin a → ByteArray) (hsz : ∀ i, (ins i).size = 8 * M i)
    (f : ℕ → UInt64) (out : ByteArray) (hsize : out.size = 8*N)
    (hbytes : ∀ o (ho : o < out.data.size), out.data[o] = wordByte (f (o/8)) (o%8))
    (hrun : Elementwise C N params M ins f) :
    semantics.Terminates prog (some (config (blocksFor N))) params a 1 ins (fun _ => 8)
      ByteArray.empty (fun _ => 8*N) (fun _ => 8) 0 [] 0 (fun _ => out) := by
  refine terminates_partition K (initialRegs := initial) (fun t => starts (rev := false) ks t)
    hpos hmax params M ins hsz f out hsize hbytes (.single N f) ?_
  intro Q WL pA iD oD inA outA sA X c t hc ht s h
  exact (hrun Q WL pA iD oD inA outA sA X c t (by omega) ht s h).complete

end PtxSym.Grid
