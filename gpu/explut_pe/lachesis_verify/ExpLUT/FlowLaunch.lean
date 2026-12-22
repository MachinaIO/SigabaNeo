import ExpLUT.FlowAdvance

/-! Link the register checks to all launched threads. The two sample sites in each profile use a success flag and its complementary test. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

def samplerRules (wide : Bool) : Facts :=
  if wide then
    [⟨203,true,437,0,65536⟩, ⟨439,false,437,0,65536⟩,
     ⟨5550,true,5776,0,65536⟩, ⟨5202,false,5776,0,65536⟩,
     ⟨5201,false,5776,6253,6268⟩]
  else
    [⟨202,true,432,0,65536⟩, ⟨434,false,432,0,65536⟩,
     ⟨4825,true,5051,0,65536⟩, ⟨4477,false,5051,0,65536⟩,
     ⟨4476,false,5051,5393,5408⟩]

/-- Check the initial mask against the actual list of special registers.
    No incoming predicate is assumed false. A tracked key must start undefined. -/
def initialOK (d : KDecoded) (p : Plan) : Bool :=
  covers (mask (List.range d.sregs.length)) (need p.live 0) &&
    p.facts.all (fun r => d.sregs.length ≤ r.key)

def verified (d : KDecoded) (rs : Facts := []) (rounds : Nat := 16) : Bool :=
  match certify rs d.body rounds with
  | none => false
  | some p => initialOK d p

theorem Good.registers {s : S} {ds : List Reg}
    (h : ∀ r ∈ ds, Has s r) : Good s (mask ds) := by
  induction ds with
  | nil => exact Good.zero s
  | cons d ds ih =>
    rw [mask, Good.or, Good.single]
    exact ⟨h _ (by simp), ih (fun r hr => h _ (List.mem_cons_of_mem _ hr))⟩

theorem first {d : KDecoded} {p : Plan} (hc : p.check) (hi : initialOK d p)
    (l : KLaunch) (c t : Nat) : Live p (l.env d c t).start := by
  obtain ⟨mi,ri⟩ := Bool.and_eq_true_iff.mp hi
  have lt := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2
  refine ⟨of_decide_eq_true lt,rfl,(Good.registers ?_).weaken mi,?_⟩
  · intro r hr
    have hs : r < d.sregs.length := List.mem_range.mp hr
    unfold Has
    simp only [Env.start,KLaunch.env,threadEnv,List.getElem?_eq_getElem hs,Option.map_some]
    exact ⟨_,rfl⟩
  · intro r hr _ v hv
    have hs : d.sregs.length ≤ r.key := of_decide_eq_true (List.all_eq_true.mp ri r hr)
    simp [Env.start,KLaunch.env,threadEnv,List.getElem?_eq_none hs] at hv

/-- States attainable through an arbitrary finite sequence of non-exit
    Lachesis steps. Loads need not be fixed to a particular byte image. -/
def Reached (e : E) : S → Prop :=
  Relation.ReflTransGen (fun s t => ∃ out, out ≠ done ∧ Valid e s out t) e.start

theorem Live.reached {p : Plan} {e : E} {s : S}
    (h : Live p e.start) (hc : p.check) (he : e.code = p.code)
    (r : Reached e s) : Live p s := by
  induction r with
  | refl => exact h
  | tail _ a ih =>
    obtain ⟨out,ne,step⟩ := a
    exact (ih.valid hc he step).resolve_left fun k => ne k.1

/-- A code-bound certificate covers every CTA and thread under every launch.
    Each reachable PC is in bounds and all read operands have a value. Every
    arithmetic operation there has the specified arity and no open result. -/
theorem verified_registers {d : KDecoded} {rs : Facts} {rounds : Nat}
    (h : verified d rs rounds) (l : KLaunch) (c t : Nat) (s : S)
    (r : Reached (l.env d c t) s) :
    s.fault = false ∧ ∃ op : Line, d.body[s.pc]? = some op.ptx ∧ Ready (l.env d c t) s op := by
  unfold verified at h
  split at h
  · contradiction
  · rename_i p hp
    obtain ⟨hc,hp',_⟩ := certify_sound hp
    have hl := (first hc h l c t).reached hc hp'.symm r
    obtain ⟨op,_,ho,_,hready⟩ := hl.fetch hc (e := l.env d c t) hp'.symm
    exact ⟨hl.fresh,op,ho,hready⟩

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.Good.registers
#print axioms Flow.first
#print axioms Flow.Live.reached
#print axioms Flow.verified_registers
end ExpLUT
