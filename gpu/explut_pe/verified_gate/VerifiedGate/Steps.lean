import VerifiedGate.Layout
import Proofs.Kit.Flow.Private
import Proofs.Kit.Solo
import Proofs.Kit.Step

/-! Straight-line progress, parameter reads and exclusive output ownership. -/
namespace VerifiedGate
open Lachesis Lachesis.Front

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

abbrev Receipt := Option (List Loc × Nat)

def mark (r : StepOut Loc) : Receipt :=
  match r.own with
  | [[.acc ⟨fp, .write .weak n⟩]] => some (fp,n)
  | _ => none

/-- A witness gives progress on every prefix and records all writes on exit.
The only premise for advancing is an input value supplied by the memory model. -/
inductive Witness (e : ExpLUT.E) (P Q : StepOut Loc → Prop) :
    ExpLUT.S → List Receipt → Prop where
  | finish {s} (he : Exited e s) : Witness e P Q s []
  | step {s t k ks} (progress : ∃ r z, Valid e s r z)
      (post : ∀ r z, Valid e s r z → P r → z = t ∧ Q r ∧ r.Plain ∧ mark r = k)
      (tail : Witness e P Q t ks) : Witness e P Q s (k :: ks)

variable {e : ExpLUT.E} {P Q : StepOut Loc → Prop} {s : ExpLUT.S} {ks : List Receipt}

theorem Witness.bound (h : Witness e P Q s ks) :
    Flow.BoundedFrom e P Q ks.length s := by
  induction h with
  | finish he =>
    intro rs u hr _
    obtain ⟨rfl,rfl⟩ := run_exited hr he
    exact ⟨le_rfl,by simp,.inl he⟩
  | step progress post _ ih =>
    apply Flow.BoundedFrom.step progress
    intro r z hv hi
    obtain ⟨rfl,hq,_⟩ := post r z hv hi
    exact ⟨hq,ih⟩

theorem Witness.full (h : Witness e P Q s ks) {rs z}
    (hr : Run e s rs z) (hz : Exited e z) (hi : ∀ r ∈ rs, P r) :
    (∀ r ∈ rs, r.Plain) ∧ rs.map mark = ks := by
  induction h generalizing rs with
  | finish he =>
    obtain ⟨rfl,_⟩ := run_exited hr he
    exact ⟨by simp,rfl⟩
  | step progress post _ ih =>
    cases rs with
    | nil =>
      change z = _ at hr
      subst z
      obtain ⟨r,u,hv⟩ := progress
      unfold Valid at hv
      rw [hz] at hv
      contradiction
    | cons r rs =>
      obtain ⟨u,hv,ht⟩ := hr
      obtain ⟨rfl,_,hp,hm⟩ := post r u hv (hi _ (.head _))
      obtain ⟨hall,hmap⟩ := ih ht (fun _ h => hi _ (.tail _ h))
      exact ⟨List.forall_mem_cons.mpr ⟨hp,hall⟩,by rw [List.map_cons,hm,hmap]⟩

def region (l : Loc) : Prop := l ∈ outputBytes

variable {a : Address} {p : Packet} {c t : Nat}

abbrev Track (a : Address) (p : Packet) (c t : Nat) :=
  Witness ((launch a p).env kernel c t) (Flow.Inputs (launch a p) kernel)
    (Flow.Private kernel region)

private theorem quiet_private : Flow.Private kernel region ⟨[],[]⟩ := by
  simp [Flow.Private]

private theorem exit_private : Flow.Private kernel region ⟨[[.exit]],[]⟩ := by
  simp [Flow.Private]

theorem quit (hc : e.code[s.pc]? = some (none,.exit)) (hf : s.fault = false) :
    Witness e P (Flow.Private kernel region) s [none] := by
  refine .step (t := {s with pc := e.code.length})
    ⟨_,_,valid_of (c := ()) hc hf rfl⟩ ?_ (.finish (List.getElem?_eq_none le_rfl))
  intro r z hv _
  obtain ⟨rfl,rfl⟩ := valid_exit hc hv
  exact ⟨rfl,exit_private,⟨rfl,.inr ⟨_,rfl,.inl rfl⟩⟩,rfl⟩

theorem compute (o : AluOp) (d : Nat) (srcs : List (Src Nat)) (xs : List Nat)
    (hc : e.code[s.pc]? = some (none,.alu o d srcs)) (hf : s.fault = false)
    (hr : srcs.mapM (s.val e) = some xs) (ha : srcs.length = o.arity)
    (hu : o.unspec xs = none)
    (tail : Witness e P (Flow.Private kernel region) (s.set d (o.apply xs)).adv ks) :
    Witness e P (Flow.Private kernel region) s (none :: ks) := by
  refine .step ⟨⟨[],[]⟩, (s.set d (o.apply xs)).adv,valid_of (c := o.apply xs) hc hf ?_⟩ ?_ tail
  · simp [Instr.step, hr, ha, AluOp.gives, hu]
  intro r z hv _
  have he := TState.map_num_of_mapM hr
  obtain ⟨rfl,_,hz⟩ := valid_alu hc hv (by rw [he]; exact hu)
  rw [he] at hz
  exact ⟨hz,quiet_private,⟨rfl,.inl rfl⟩,rfl⟩

def fieldBytes (q : Var) :=
  (List.range q.size).map fun j => Loc.byte q.name none (0+j)

theorem load (hp : p.Valid) (i : Nat) (q : Var)
    (hq : kernel.params[i]? = some q) (hk : 0 < q.size)
    (hb : kernel.bytes q.size q.size q.base = some (fieldBytes q))
    (hc : ((launch a p).env kernel c t).code[s.pc]? =
      some (none,.ld .weak (.sp .param) q.size [i] (.imm q.base))) (hf : s.fault = false)
    (tail : Track a p c t (s.set i ((launch a p).arg i)).adv ks) :
    Track a p c t s (none :: ks) := by
  let env := (launch a p).env kernel c t
  have he := ((launch a p).kenv kernel c t).bytes _ _ _ _ hb
  have hv : s.val env (.imm q.base) = some q.base := rfl
  refine .step ⟨⟨[[.acc ⟨fieldBytes q,.read .weak .ret (.num 0)⟩]],[]⟩, (s.set i 0).adv,
    valid_of (c := [(.num 0,0)]) hc hf ?_⟩ ?_ tail
  · simp [Instr.step, loadStep, TState.val, Env.elems_one, he, Loaded]
  intro r z hs hi
  obtain ⟨l,v,n,rfl,hb',hl,rfl⟩ := valid_ld hc hs
  rw [TState.num_of_val hv, he] at hb'
  obtain rfl := Option.some.inj hb'.symm
  have hn := hi (o := 0) hq hk hl rfl
  rw [KLaunch.field_arg (admits hp a) hq] at hn
  subst n
  refine ⟨rfl,?_,⟨rfl,.inr ⟨_,rfl,.inr ⟨fieldBytes q,?_,.inl ⟨v,rfl⟩⟩⟩⟩,rfl⟩
  · simp only [Flow.Private, List.mem_singleton, forall_eq]
    intro fp op hx
    cases hx
    intro l h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact ⟨fun _ => .inl ⟨q,List.mem_of_getElem? hq,0+j,by simpa using List.mem_range.mp hj,rfl⟩,
           fun hw => by cases hw⟩
  · intro l h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rfl

theorem store (addr x : Src Nat) (v : Nat)
    (hc : ((launch a p).env kernel c t).code[s.pc]? =
      some (none,.st .weak (.sp .global) 8 addr [x])) (hf : s.fault = false)
    (hr : s.val ((launch a p).env kernel c t) addr = some a.val)
    (hw : s.val ((launch a p).env kernel c t) x = some v)
    (tail : Track a p c t s.adv ks) :
    Track a p c t s (some (outputBytes,v % 2^64) :: ks) := by
  have he := aligned_result a p c t
  refine .step ⟨⟨[[.acc ⟨outputBytes,.write .weak (v % 2^64)⟩]],[]⟩,s.adv,
    valid_of (c := ()) hc hf ?_⟩ ?_ tail
  · simp [Instr.step, hr, he, hw, Env.elems_one]
  intro r z hs _
  obtain ⟨l,rfl,hb,rfl⟩ := valid_st hc hs
  rw [TState.num_of_val hr, he] at hb
  obtain rfl := Option.some.inj hb.symm
  rw [TState.num_of_val hw]
  refine ⟨rfl,?_,⟨rfl,.inr ⟨_,rfl,.inr ⟨outputBytes,?_,.inr ⟨_,rfl⟩⟩⟩⟩,rfl⟩
  · simp only [Flow.Private, List.mem_singleton, forall_eq]
    intro fp op hx
    cases hx
    exact fun l h => ⟨(fun hr => by cases hr),fun _ => h⟩
  · intro l h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rfl

#print axioms Witness.bound
#print axioms Witness.full

end VerifiedGate
