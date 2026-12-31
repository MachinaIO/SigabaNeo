import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttInverseControl

/-!
# Read and store steps of the inverse transform kernel above an arbitrary register tail

`Block.straight` and `Block.block` return only the registers named in their
postcondition. A butterfly pass must also return the launch registers and the
unknown tail below them. `reading` is the read-only fragment of
`Block.evaluate`: integer instructions and scalar loads. `Reached.reads` runs an
interval of the decoded kernel with it and keeps the listed registers together
with the frame below 145. `save` is one scalar store that leaves all registers.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Inverse
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {a : Thread} {pc : ℕ} {ρ κ : SymRegs}

/-- One integer instruction or one scalar load. -/
def readOne (e : Env Reg Loc) (R : WriteSet) (M : Mem) :
    PInstr → SymRegs → List UInt64 → (SymRegs → List UInt64 → Prop) → Prop
  | (none,.alu o d as), ρ, vs, K =>
      match (sources ρ as).bind (eval o) with
      | some v => K ((d,v)::ρ) vs
      | none => False
  | (none,.ld .weak sp w [d] a), ρ, v::vs, K =>
      match src ρ a with
      | some x => Load e R M sp w x.toNat v.toNat ∧ K ((d,v)::ρ) vs
      | none => False
  | _,_,_,_ => False

/-- A straight interval without stores. Every load consumes one listed value. -/
def reading (e : Env Reg Loc) (R : WriteSet) (M : Mem) :
    List PInstr → SymRegs → List UInt64 → (SymRegs → Prop) → Prop
  | [], ρ, [], Q => Q ρ
  | [], _, _, _ => False
  | i::is, ρ, vs, Q => readOne e R M i ρ vs fun σ ws => reading e R M is σ ws Q

theorem readOne_ok {b : Thread} {i : PInstr} {vs : List UInt64}
    {K : SymRegs → List UInt64 → Prop} (h : Abs b pc ρ) (hw : (P.env t).window = 0)
    (hc : (P.env t).code[b.pc]? = some i) (hp : readOne (P.env t) R M i ρ vs K) :
    ∃ z σ ws, Lane P t R M N b z blank ∧ Abs z (pc+1) σ ∧ K σ ws := by
  unfold readOne at hp
  split at hp
  · split at hp
    · rename_i v hv
      obtain ⟨xs,hs,ho⟩ := Option.bind_eq_some_iff.mp hv
      obtain ⟨val,unspec,arity⟩ := eval_ok ho
      obtain ⟨hvals,hlen⟩ := sources_ok h hw hs
      have step := ptx_step_alu h.1 hc (hlen.trans arity) hvals unspec
      rw [val] at step
      exact ⟨_,_,_,Lane.pure (fun sc => by cases sc <;> simp [reached,hc]) step,h.set _ v,hp⟩
    · contradiction
  · split at hp
    · rename_i x hx
      exact ⟨_,_,_,Lane.load h.1 hc (src_ok h hw hx) hp.1,h.set _ _,hp.2⟩
    · contradiction
  · contradiction

theorem reading_ok {b : Thread} {is : List PInstr} {vs : List UInt64} {Q : SymRegs → Prop}
    (h : Abs b pc ρ) (hw : (P.env t).window = 0)
    (hc : ∀ j (hj : j < is.length), (P.env t).code[pc+j]? = some is[j])
    (hp : reading (P.env t) R M is ρ vs Q) :
    ∃ z σ, Lane P t R M N b z blank ∧ Abs z (pc+is.length) σ ∧ Q σ := by
  induction is generalizing b pc ρ vs with
  | nil =>
    cases vs <;> simp only [reading] at hp
    exact ⟨b,ρ,.nil b,h,hp⟩
  | cons i is ih =>
    have now : (P.env t).code[b.pc]? = some i := by rw [h.2.1]; exact hc 0 (by simp)
    rw [reading] at hp
    obtain ⟨d,σ,ws,first,hd,hp'⟩ := readOne_ok (N := N) h hw now hp
    have rest : ∀ j (hj : j < is.length), (P.env t).code[pc+1+j]? = some is[j] := by
      intro j hj
      rw [show pc+1+j = pc+(j+1) by omega]
      exact hc (j+1) (Nat.succ_lt_succ hj)
    obtain ⟨z,σ',more,hz,hq⟩ := ih hd rest hp'
    rw [List.length_cons,show pc+(is.length+1) = pc+1+is.length by omega]
    exact ⟨z,σ',first.before more,hz,hq⟩

/-- Run `n` instructions without a store. The listed registers and every
register of the frame remain. -/
theorem Reached.reads (h : Reached P t R M N a pc ρ) (hk : Loaded P t) (n : ℕ)
    (vs : List UInt64) (live : SymRegs)
    (len : ((ntt_inverse_kernel.body.drop pc).take n).length = n)
    (ok : reading (P.env t) R M ((ntt_inverse_kernel.body.drop pc).take n) ρ vs
      (fun σ => Live σ live ∧ Frame σ κ))
    (hκ : ∀ r v, look κ r = some v → r < 145) :
    Reached P t R M N a (pc+n) (live ++ κ) := by
  obtain ⟨b,l,hb⟩ := h
  obtain ⟨z,σ,m,hz,hl,hf⟩ := reading_ok (N := N) hb hk.window (fun j hj => by
    rw [hk.code,List.getElem_take,List.getElem_drop]
    exact List.getElem?_eq_getElem _) ok
  rw [len] at hz
  exact Reached.prune ⟨z,l.before m,hz⟩ live hl hf hκ

/-- One scalar store. It reads no byte and changes no register. -/
theorem save {b : Thread} {sp : Win} {w : ℕ} {dst val : Src Reg} {U : WriteSet}
    (x y : UInt64) (h : Abs b pc ρ) (hk : Loaded P t)
    (hi : ntt_inverse_kernel.body[pc]? = some (none,.st .weak sp w dst [val]))
    (hx : src ρ dst = some x) (hy : src ρ val = some y)
    (st : Store (P.env t) N sp w x.toNat y.toNat U) :
    ∃ z, Lane P t blank M N b z U ∧ Abs z (pc+1) ρ := by
  have hc : (P.env t).code[b.pc]? = some (none,.st .weak sp w dst [val]) := by
    rw [hk.code,h.2.1]
    exact hi
  exact ⟨_,Lane.store h.1 hc (src_ok h hk.window hx) (src_ok h hk.window hy) st,
    h.1,congrArg (·+1) h.2.1,h.2.2⟩

/-- Close the unchanged entries of a `Live` list. -/
macro "ntt_kept" : tactic =>
  `(tactic| repeat (first | exact trivial | refine ⟨rfl,?_⟩))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Inverse
