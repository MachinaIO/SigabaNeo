import SigabaNeoStd.Lattices.GPU.Run.Project.Address
import SigabaNeoStd.GPU.PTX.Block.Sequence

namespace SigabaNeo.Lattices.GPU.Project
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw
variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N M : Mem} {w j : ℕ}

variable {d : KDecoded}

/-! Per-thread execution is split at the two private arrays. These
compositions justify each subsequent read from the preceding stores.
No initial values are assumed for either array or the output. -/

abbrev First (P : Machine (Id p)) (t : Id p) (w : ℕ) (f : Data) :=
  Lane P t (Block.ro 1) P.init (work p w P f)
abbrev Copy (P : Machine (Id p)) (t : Id p) (w : ℕ) (f : Data) :=
  Lane P t (plane w t false) (work p w P f) (work p w P f)
def copyReads (w : ℕ) (t : Id p) (l : Loc) := Block.ro 1 l ∨ plane w t false l
abbrev CopyWithArgs (P : Machine (Id p)) (t : Id p) (w : ℕ) (f : Data) :=
  Lane P t (copyReads w t) (work p w P f) (work p w P f)
def lastReads (w : ℕ) (t : Id p) (l : Loc) := Block.ro 1 l ∨ plane w t true l
abbrev Last (P : Machine (Id p)) (t : Id p) (w : ℕ) (f : Data) :=
  Lane P t (lastReads w t) (work p w P f) (result p w P f)
abbrev Run (P : Machine (Id p)) (t : Id p) (w : ℕ) (f : Data) :=
  Lane P t (reads w t) P.init (result p w P f)
def Finished (P : Machine (Id p)) (t : Id p) (w : ℕ) (f : Data) :=
  ∃ a, Run P t w f (P.env t).start a (writes w t) ∧
    a.pc = (P.env t).code.length ∧ a.fault = false

theorem again {sp : Win} {k a v : ℕ}
    (rd : Load (P.env t) (Block.ro 1) P.init sp k a v) :
    Load (P.env t) (lastReads w t) (work p w P f) sp k a v :=
  rd.transport (fun _ => Or.inl) (fun _ h => (on_ro p w f _ _ h).symm)

theorem finish {a b : Thread} {pc : ℕ} {ρ : SymRegs} {code : List PInstr}
    (ha : Active t) (first : First P t w f (P.env t).start a (plane w t false))
    (copy : CopyWithArgs P t w f a b (plane w t true))
    (last : Last P t w f b s (outgoing w t))
    (hs : Abs s pc ρ) (hc : (P.env t).code = code)
    (ex : code[pc]? = some (none,.exit)) : Finished P t w f := by
  have exit : (P.env t).code[s.pc]? = some (none,.exit) := by rw [hc,hs.2.1];exact ex
  have tailRun := last.after (Lane.exit hs.1 exit) (outgoing_free w t)
  have front := Spec.seq first copy (by
    rintro l (h|h) hn
    · exact (on_ro p w f _ _ h).symm
    · exact (hn h).elim) (fun _ _ _ => rfl)
  have all := Spec.seq front tailRun (by
    intro l hl hw
    rcases hl with h|h
    · exact (on_ro p w f _ _ h).symm
    · exact (hw (.inr h)).elim) (by
      rintro l (⟨_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩) _ <;> rfl)
  have hw : writes w t =
      fun l => (plane w t false l ∨ plane w t true l) ∨ outgoing w t l := by
    funext l;simp [writes,ha]
  refine ⟨{s with pc := (P.env t).code.length},?_,rfl,hs.1⟩
  rw [hw]
  exact all.inputs (by
    rintro l ((h|h|h)|(h|h))
    · exact .inl h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h))

theorem idle {pc : ℕ} {ρ : SymRegs} {code : List PInstr}
    (ha : ¬ Active t) (run : First P t w f (P.env t).start s blank)
    (hs : Abs s pc ρ) (hc : (P.env t).code = code)
    (ex : code[pc]? = some (none,.exit)) : Finished P t w f := by
  have exit : (P.env t).code[s.pc]? = some (none,.exit) := by rw [hc,hs.2.1];exact ex
  have full := run.before (Lane.exit hs.1 exit)
  have hw : writes w t = blank := by funext l;simp [writes,blank,ha]
  refine ⟨{s with pc := (P.env t).code.length},?_,rfl,hs.1⟩
  rw [hw]
  exact (full.toSpec rfl rfl (fun _ _ => rfl) (fun _ h => h.elim)).inputs
    (fun _ => Or.inl)

theorem execute (D : Device p w d P L f) (h : independent d.body)
    (go : ∀ t, Finished P t w f) :
    Executes P (p.sizes w) 0 (fun _ => p.output w f) := by
  unfold Finished at go
  choose stop run halt using go
  let W (l : Loc) := ∃ t : Id p, writes w t l
  let last : State (Id p) := ⟨stop,result p w P f⟩
  have split : Partition (fun _ => True) (fun _ => True) W
      (fun (t v : Id p) => v = t) (reads w) (writes w) :=
    ⟨fun t => ⟨fun _ => ⟨t,rfl⟩,fun _ => trivial⟩,fun _ _ _ a b => a.symm.trans b,
      fun _ _ _ => trivial,fun _ => Iff.rfl,fun _ _ _ => unique⟩
  have per : Spec P (fun _ => True) 0 (fun _ => True) W (initial P) last :=
    Spec.parallel split (fun t => (run t).toSpec rfl rfl (fun _ _ => rfl) (fun _ _ => rfl))
      (fun t _ => .inl (halt t).1)
  refine per.readback D.codeEq h ?_ halt D.zero (fun _ => Raw.length D.hw p.outputsN _)
    ?_ ?_
  · rintro l ⟨t,_,(⟨_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩)|⟨_,_,_,_,rfl⟩⟩
    · exact D.privateSpace t _
    · exact D.privateSpace t _
    · rfl
  · rintro l (⟨_,_,rfl⟩|⟨i,_,_,rfl⟩)
    · rfl
    · fin_cases i;rfl
  · intro i j hj hw
    fin_cases i
    exact (hw (covered hj)).elim

theorem terminates (sig : Image w d) (h : independent d.body) (fits : p.Fits w) (f : Data)
    (proof : ∀ {P : Machine (Id p)} {L : Layout}, Device p w d P L f →
      ∀ t, Finished P t w f) :
    (p.bind w).Executes (p.call w f) d ByteArray.empty (Reply.single 0 (p.output w f)) := by
  refine ⟨p.dim.gx,p.dim.gy,p.dim.gz,p.dim.bx,Nat.zero_lt_one,Nat.zero_lt_one,?_⟩
  intro L ok scratch outs
  have D := device (scratch := scratch) (outs := outs) sig fits ok
  exact ⟨admission sig ok,execute D h (proof D)⟩

end SigabaNeo.Lattices.GPU.Project
