import SigabaNeoStd.GPU.PTX.Block.Independent
import SigabaNeoStd.GPU.PTX.Grid.Launch
import SigabaNeoStd.GPU.PTX.Block.Warps
import SigabaNeoStd.GPU.PTX.Block.Symbolic
import SigabaNeoStd.GPU.PTX.Block.WordIO

namespace PtxSym.Pointwise
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! A one-word output per active lane, with no write to the ABI status.
The initialized zero must survive every interleaving. -/

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

abbrev Id (n : ℕ) := Threads ((Grid.blocksFor n).toNat * 1 * 1)

def index {n : ℕ} (t : Id n) := t.1.val*256+t.2.val

def write (n i : ℕ) (l : Loc) := i < n ∧ bytes 6 (8*i) 8 l

def sizes (n : ℕ) : Fin 1 → ℕ := fun _ => 8*n

def result (n : ℕ) (f : ℕ → UInt64) : Fin 1 → ByteArray := fun _ => ofWords n f

variable {n i a : ℕ} {t : Id n} {P : Machine (Id n)} {f : ℕ → UInt64}

theorem index_lt (limit : n ≤ (2^31-1)*256) (t : Id n) : index t < 2^60 := by
  have h := t.1.isLt
  have := Grid.blocks_exact limit
  unfold index
  omega

theorem free (n i : ℕ) (l : Loc) (h : write n i l) : ¬ro 1 l := by
  rcases h with ⟨_,j,_,rfl⟩
  simp [Block.ro,isWritableAllocIdx]

theorem active (h : i < n) : written [bytes 6 (8*i) 8] = write n i := by
  funext l
  simp [write,h,written,blank]

theorem idle (h : ¬ i < n) : write n i = blank := by
  funext l
  simp [write,h,blank]

private theorem unique {t u : Id n} {l : Loc}
    (h : write n (index t) l) (g : write n (index u) l) : t = u := by
  have := bytes.unique h.2 g.2
  unfold index at this
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem cover (limit : n ≤ (2^31-1)*256) (l : Loc) :
    bytes 6 0 (8*n) l ↔ ∃ t : Id n, write n (index t) l := by
  constructor
  · rintro ⟨j,hj,rfl⟩
    let t : Id n := (⟨j/8/256,by rw [Grid.blocks_exact limit];omega⟩,⟨j/8%256,by omega⟩)
    have ht : index t = j/8 := by dsimp [index,t];omega
    exact ⟨t,by omega,j%8,by omega,by rw [ht,Nat.div_add_mod,Nat.zero_add]⟩
  · rintro ⟨t,hi,j,hj,rfl⟩
    exact ⟨8*index t + j,by omega,by simp⟩

abbrev Run (P : Machine (Id n)) (t : Id n) (f : ℕ → UInt64) :=
  Lane P t (ro 1) P.init (results P.init 0 (result n f))

def Finished (P : Machine (Id n)) (t : Id n) (f : ℕ → UInt64) :=
  ∃ z, Run P t f (P.env t).start z (write n (index t)) ∧
    z.pc = (P.env t).code.length ∧ z.fault = false

theorem done {s : Thread} {ρ : SymRegs} {pc : ℕ} {C : List PInstr}
    (go : Run P t f (P.env t).start s (write n (index t))) (hs : Abs s pc ρ)
    (hc : (P.env t).code = C) (exit : C[pc]? = some (none,.exit)) :
    Finished P t f := by
  have last : (P.env t).code[s.pc]? = some (none,.exit) := by rw [hc,hs.2.1,exit]
  exact ⟨_,go.after (Lane.exit hs.1 last) (free n _),rfl,hs.1⟩

private theorem executes (limit : n ≤ (2^31-1)*256)
    {C : List PInstr} (hc : ∀ t, (P.env t).code = C) (sync : independent C)
    (zero : ∀ j < 4, P.init (.heap 5 j) = .num 0)
    (go : ∀ t, Finished P t f) : Executes P (sizes n) 0 (result n f) := by
  unfold Finished at go
  choose stop run halt using go
  let y : State (Id n) := ⟨stop,results P.init 0 (result n f)⟩
  have per : Spec P (fun _ => True) 0 (ro 1) (bytes 6 0 (8*n)) (initial P) y :=
    lanes id (fun t => write n (index t)) (by simp) Function.injective_id
      (cover limit) (fun t => free n _) (fun _ _ _ => unique) run (fun t _ => .inl (halt t).1)
  refine per.readback hc sync ?_ halt zero (fun _ => ofWords_size _ _) (fun _ _ => rfl) ?_
  · rintro _ ⟨j,_,rfl⟩
    rfl
  · intro i j hj h
    fin_cases i
    exact (h ⟨j,hj,by simp⟩).elim

structure LaunchDevice (P : Machine (Id n)) (C : List PInstr) (L : PtxHeapLayout a 1)
    (params : List UInt64) (ins : Fin a → ByteArray) (entry : Id n → SymRegs) : Prop where
  codeEq : ∀ t, (P.env t).code = C
  window : ∀ t, (P.env t).window = 0
  start : ∀ t, Abs (P.env t).start 0 (entry t)
  view : ∀ t, View (P.env t) P.init L params ins (sizes n)

/-- Allow kernels that additionally read the grid dimension in the stride.
The initial registers must be derived from the actual launch. -/
theorem terminatesOfStart {prog : PtxProgram} {name : String} {entry : Id n → SymRegs}
    {params : List UInt64} {ins : Fin a → ByteArray}
    (sig : Signature prog.decoded name 0)
    (start : ∀ (ℓ : KLaunch) (t : Id n),
      Abs (((Grid.resize ℓ (Grid.blocksFor n)).prog prog.decoded).env t).start 0 (entry t))
    (sync : independent prog.decoded.body)
    (pos : 0 < n) (limit : n ≤ (2^31-1)*256)
    (go : ∀ {P : Machine (Id n)} {L},
      LaunchDevice P prog.decoded.body L params ins entry → ∀ t, Finished P t f) :
    Block.semantics.Terminates prog (some (Grid.config (Grid.blocksFor n))) params a 1 ins
      (fun _ => 8) ByteArray.empty (sizes n) (fun _ => 8) 0 [] 0 (result n f) := by
  let b := Grid.blocksFor n
  have count : b.toNat = (n+255)/256 := Grid.blocks_exact limit
  have hb : 0 < b.toNat := by omega
  refine ⟨Grid.config b,rfl,hb,Nat.zero_lt_one,Nat.zero_lt_one,
    by change 0 < 256;decide,Nat.zero_lt_one,Nat.zero_lt_one,?_⟩
  intro L ok scratch outs
  let ℓ := abiLaunch (Grid.config b) params ins ByteArray.empty (sizes n) 0 L scratch outs
  have adm : ℓ.Admits prog.decoded :=
    admits (grid := b) (threads := 256) (sm := 0) (coop := false) sig hb (by omega)
      (by decide) (by decide) _ _ _ _ _ _ _ _ ok _ _
  refine ⟨adm, executes (P := ℓ.prog prog.decoded) limit (C := prog.decoded.body)
    (fun _ => rfl) sync ?_ (go (L := L) ⟨fun _ => rfl,?_,?_,?_⟩)⟩
  · intro j hj
    change ℓ.init prog.decoded (.heap 5 j) = _
    simp only [KLaunch.init,Loc.init,ℓ,abiLaunch,List.append_assoc,List.cons_append,
      List.getElem?_cons_succ,List.getElem?_cons_zero,Option.bind_some,hj,↓reduceIte]
    rfl
  · intro t
    change ℓ.clusters.rank t.1.val * Lachesis.PTX.ctaSharedWindow = 0
    rw [rank_zero _ rfl,Nat.zero_mul]
  · intro t
    exact start ℓ t
  · intro t
    exact Block.view (cfg := Grid.config b) sig params ins ByteArray.empty (sizes n)
      0 L ok scratch outs adm _ _

end PtxSym.Pointwise
