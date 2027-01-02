import SigabaNeoStd.GPU.PTX.Block.VectorWrite
import SigabaNeoStd.GPU.PTX.Launch

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! A proof-producing symbolic executor for instructions between
rendezvous points. Loads and stores require separate memory certificates.
It never guesses a missing or unspecified instruction. -/

abbrev WriteSet := Loc → Prop
def written : List WriteSet → WriteSet
  | [] => blank
  | w :: ws => fun l => w l ∨ written ws l

private def advanceOne (e : Env Reg Loc) (R : Loc → Prop) (M N : Mem) :
    PInstr → SymRegs → List UInt64 → List WriteSet →
      (SymRegs → List UInt64 → List WriteSet → Prop) → Prop
  | (none,.alu o d as), ρ, vs, ws, K =>
      match (sources ρ as).bind (eval o) with
      | some v => K ((d,v)::ρ) vs ws
      | none => False
  | (none,.ld .weak sp w [d] a), ρ, v::vs, ws, K =>
      match src ρ a with
      | some x => Load e R M sp w x.toNat v.toNat ∧ K ((d,v)::ρ) vs ws
      | none => False
  | (none,.st .weak sp w a [b]), ρ, vs, u::ws, K =>
      match src ρ a, src ρ b with
      | some x,some v => Store e N sp w x.toNat v.toNat u ∧ K ρ vs ws
      | _,_ => False
  | (none,.ld .weak sp w (d::d'::ds) a), ρ, vs, ws, K =>
      let n := (d::d'::ds).length
      match src ρ a with
      | some x => n = (vs.take n).length ∧ ReadVector e R M sp w x.toNat (vs.take n) ∧
          K (loaded ρ (d::d'::ds) (vs.take n)) (vs.drop n) ws
      | none => False
  | (none,.st .weak sp w a (b::b'::bs)), ρ, vs, u::ws, K =>
      match src ρ a, sources ρ (b::b'::bs) with
      | some x,some xs => WriteVector e N sp w x.toNat xs u ∧ K ρ vs ws
      | _,_ => False
  | (none,.unpack 32 [lo,hi] (.reg a)), ρ, vs, ws, K =>
      match look ρ a with
      | some x => K ((hi,UInt64.ofNat (bits x.toNat 32 32))::(lo,UInt64.ofNat (bits x.toNat 0 32))::ρ) vs ws
      | none => False
  | (some (p,true),.bra _), ρ, vs, ws, K => look ρ p = some 0 ∧ K ρ vs ws
  | _,_,_,_,_ => False

/-- When the block operates in place, an input remains readable only
until its own store. A later load must then use a different location. -/
def available (inPlace : Bool) (R : Loc → Prop) (ws : List WriteSet) :=
  if inPlace then fun l => R l ∨ written ws l else R

def separate : List WriteSet → Prop
  | [] => True
  | w :: rest => (∀ l, w l → ¬ written rest l) ∧ separate rest

def evaluate (inPlace : Bool) (e : Env Reg Loc) (R : Loc → Prop) (M N : Mem) :
    List PInstr → SymRegs → List UInt64 → List WriteSet → (SymRegs → Prop) → Prop
  | [], ρ, [], [], Q => Q ρ
  | [], _, _, _, _ => False
  | i::is, ρ, vs, ws, Q =>
      advanceOne e (available inPlace R ws) M N i ρ vs ws fun ρ' vs' ws' =>
        evaluate inPlace e R M N is ρ' vs' ws' Q

abbrev check := evaluate false

variable {T : Type} {P : Machine T} {t : T}
  {s : Thread} {ρ : SymRegs} {pc : ℕ} {R : Loc → Prop} {M N : Mem}
  {i : PInstr} {vs : List UInt64} {ws : List WriteSet}
  {C : List PInstr}

/-- Split a 64-bit register into its low and high words. -/
theorem unpack32 {x : UInt64} {src lo hi : Reg} (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (hi' : C[pc]? = some (none,.unpack 32 [lo,hi] (.reg src)))
    (hx : look ρ src = some x) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (pc+1) ((hi,UInt64.ofNat (bits x.toNat 32 32))::(lo,UInt64.ofNat (bits x.toNat 0 32))::ρ) := by
  have hr : (P.env t).code[s.pc]? = some (none,.unpack 32 [lo,hi] (.reg src)) := by
    rw [hc,h.2.1,hi']
  have a := loaded_ok (ds := [lo,hi])
    (vs := [UInt64.ofNat (bits x.toNat 0 32),UInt64.ofNat (bits x.toNat 32 32)]) h
  refine ⟨_,Lane.pure (fun sc => by cases sc <;> simp [reached,hr]) ?_,a⟩
  have ht (k : ℕ) : (UInt64.ofNat (bits x.toNat k 32)).toNat = bits x.toNat k 32 :=
    by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold bits; omega)]
  simp [Valid,hr,Lachesis.step,Instr.step,h.1,Guard.eval,TState.val,h.2.2 _ _ hx,
    putRegs,choices,ht,recPure]

private theorem one_ok (h : Abs s pc ρ) (hw : (P.env t).window = 0)
    (hc : (P.env t).code[s.pc]? = some i) {K : SymRegs → List UInt64 → List WriteSet → Prop}
    (hp : advanceOne (P.env t) R M N i ρ vs ws K) :
    ∃ z σ vs' ws' u, Lane P t R M N s z u ∧ Abs z (pc+1) σ ∧ K σ vs' ws' ∧
      ((u = blank ∧ ws = ws') ∨ ws = u::ws') := by
  unfold advanceOne at hp
  split at hp
  · rename_i o d as
    split at hp
    · rename_i v hv
      obtain ⟨xs,hs,ho⟩ := Option.bind_eq_some_iff.mp hv
      obtain ⟨val,unspec,arity⟩ := eval_ok ho
      obtain ⟨hvals,hlen⟩ := sources_ok h hw hs
      have step := ptx_step_alu h.1 hc (hlen.trans arity) hvals unspec
      rw [val] at step
      exact ⟨_,_,_,_,_,Lane.pure (fun sc => by cases sc <;> simp [reached,hc]) step, h.set d v,
        hp,.inl ⟨rfl,rfl⟩⟩
    · contradiction
  · rename_i sp w d a v rest
    split at hp
    · rename_i x hx
      exact ⟨_,_,_,_,_,Lane.load h.1 hc (src_ok h hw hx) hp.1,h.set d v,hp.2,
        .inl ⟨rfl,rfl⟩⟩
    · contradiction
  · rename_i sp w a b u rest
    split at hp
    · rename_i x v hx hv
      exact ⟨_,ρ,_,_,_,Lane.store h.1 hc (src_ok h hw hx) (src_ok h hw hv) hp.1,
        ⟨h.1,congrArg (·+1) h.2.1,h.2.2⟩,hp.2,.inr rfl⟩
    · contradiction
  · rename_i sp w d d' ds a
    dsimp only at hp
    split at hp
    · rename_i x hx
      exact ⟨_,_,_,_,_,Lane.loadVector h.1 hc (src_ok h hw hx) hp.1 hp.2.1,loaded_ok h,
        hp.2.2,.inl ⟨rfl,rfl⟩⟩
    · contradiction
  · rename_i sp w a b b' bs u rest
    split at hp
    · rename_i x xs hx hxs
      obtain ⟨values,len⟩ := sources_ok h hw hxs
      exact ⟨_,ρ,_,_,_,Lane.storeVector h.1 hc (src_ok h hw hx) values len hp.1,
        ⟨h.1,congrArg (·+1) h.2.1,h.2.2⟩,hp.2,.inr rfl⟩
    · contradiction
  · rename_i lo hi a
    split at hp
    · rename_i x hx
      have hr : (P.env t).code[pc]? = some (none,.unpack 32 [lo,hi] (.reg a)) := by
        rw [← h.2.1]
        exact hc
      obtain ⟨z,run,hz⟩ := unpack32 (P := P) (t := t) (R := R) (M := M) (N := N) h rfl hr hx
      exact ⟨z,_,_,_,_,run,hz,hp,.inl ⟨rfl,rfl⟩⟩
    · contradiction
  · rename_i p target
    have step := ptx_step_bra_fall h.1 hc (by simp [Guard.eval,TState.val,h.2.2 _ _ hp.1])
    exact ⟨_,ρ,_,_,_,Lane.pure (fun sc => by cases sc <;> simp [reached,hc]) step,
      ⟨h.1,congrArg (·+1) h.2.1,h.2.2⟩,hp.2,.inl ⟨rfl,rfl⟩⟩
  · contradiction

private theorem check_ok {inPlace : Bool} {is : List PInstr} {Q : SymRegs → Prop}
    (h : Abs s pc ρ) (hw : (P.env t).window = 0)
    (hc : ∀ j (hj : j < is.length), (P.env t).code[pc+j]? = some is[j])
    (free : ∀ l, written ws l → ¬ R l)
    (pairs : inPlace = true → separate ws)
    (hp : evaluate inPlace (P.env t) R M N is ρ vs ws Q) :
    ∃ z σ, Lane P t (available inPlace R ws) M N s z (written ws) ∧ Abs z (pc+is.length) σ ∧ Q σ := by
  induction is generalizing s pc ρ vs ws with
  | nil =>
    cases vs <;> cases ws <;> simp only [evaluate] at hp
    exact ⟨s,ρ,.nil s,h,hp⟩
  | cons i is ih =>
    have now : (P.env t).code[s.pc]? = some i := by rw [h.2.1]; exact hc 0 (by simp)
    rw [evaluate] at hp
    obtain ⟨a,σ,vs',ws',u,first,ha,hp',hu⟩ := one_ok h hw now hp
    have rest : ∀ j (hj : j < is.length), (P.env t).code[pc+1+j]? = some is[j] := by
      intro j hj
      rw [show pc+1+j = pc+(j+1) by omega]
      exact hc (j+1) (Nat.succ_lt_succ hj)
    rcases hu with ⟨rfl,rfl⟩|rfl
    · obtain ⟨z,σ',more,hz,hq⟩ := ih ha rest free pairs hp'
      rw [List.length_cons,show pc+(is.length+1) = pc+1+is.length by omega]
      exact ⟨z,σ',first.before more,hz,hq⟩
    · have tail : inPlace = true → separate ws' := fun hi => (show _ ∧ separate ws' from pairs hi).2
      obtain ⟨z,σ',more,hz,hq⟩ := ih ha rest (fun l hl => free l (Or.inr hl)) tail hp'
      have subset : ∀ l, available inPlace R ws' l → available inPlace R (u::ws') l := by
        cases inPlace
        · exact fun _ => id
        · exact fun _ h => Or.imp id Or.inr h
      have apart : ∀ l, u l → ¬available inPlace R ws' l := by
        intro l hl
        cases inPlace
        · exact free l (Or.inl hl)
        · exact fun hh => Or.elim hh (free l (Or.inl hl)) ((show _ ∧ separate ws' from pairs rfl).1 l hl)
      rw [List.length_cons,show pc+(is.length+1) = pc+1+is.length by omega]
      exact ⟨z,σ',first.follow more subset apart,hz,hq⟩

theorem block (h : Abs s pc ρ) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (n : ℕ) (inputs : List UInt64) (writes : List WriteSet) (out : SymRegs)
    (len : ((C.drop pc).take n).length = n)
    (free : ∀ l, written writes l → ¬ R l)
    (ok : check (P.env t) R M N ((C.drop pc).take n) ρ inputs writes (fun σ => Live σ out)) :
    ∃ z, Lane P t R M N s z (written writes) ∧ Abs z (pc+n) out := by
  obtain ⟨z,σ,r,hz,post⟩ := check_ok (inPlace := false) h hw (fun j hj => by
    rw [hc,List.getElem_take,List.getElem_drop]; exact List.getElem?_eq_getElem _) free (by simp) ok
  rw [len] at hz
  exact ⟨z,r,hz.sub post.sub⟩

/-- A lane may interleave reads and writes to in-place butterflies as
long as it reads each byte before overwriting it, with disjoint stores. -/
theorem overwrite (h : Abs s pc ρ) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (n : ℕ) (inputs : List UInt64) (writes : List WriteSet) (out : SymRegs)
    (len : ((C.drop pc).take n).length = n)
    (free : ∀ l, written writes l → ¬ R l)
    (pairs : separate writes)
    (ok : evaluate true (P.env t) R M N ((C.drop pc).take n) ρ inputs writes (fun σ => Live σ out)) :
    ∃ z, Lane P t (fun l => R l ∨ written writes l) M N s z (written writes) ∧ Abs z (pc+n) out := by
  obtain ⟨z,σ,r,hz,post⟩ := check_ok h hw (fun j hj => by
    rw [hc,List.getElem_take,List.getElem_drop]; exact List.getElem?_eq_getElem _) free (fun _ => pairs) ok
  rw [len] at hz
  exact ⟨z,r,hz.sub post.sub⟩

theorem straight (h : Abs s pc ρ) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (n : ℕ) (inputs : List UInt64) (out : SymRegs)
    (len : ((C.drop pc).take n).length = n)
    (ok : check (P.env t) R M N ((C.drop pc).take n) ρ inputs [] (fun σ => Live σ out)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+n) out :=
  block h hc hw n inputs [] out len (fun _ h' => h'.elim) ok

/-- All loads in the first interval precede the stores of the second.
This allows a butterfly to overwrite exactly its own input words. -/
theorem Lane.publish {z a : Thread} {W : Loc → Prop}
    (h : Lane P t R M N s a blank) (k : Lane P t blank M N a z W) :
    Lane P t R M N s z W :=
  h.before (Spec.inputs k fun _ b => b.elim)

theorem branch (h : Abs s pc ρ) (hc : (P.env t).code = C) {dest : ℕ} {g : Guard Reg}
    (hi : C[pc]? = some (g,.bra dest))
    (hg : Guard.eval (P.env t) s g = some true) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z dest ρ := by
  have he : (P.env t).code[s.pc]? = some (g,.bra dest) := by rw [hc,h.2.1]; exact hi
  exact ⟨_,Lane.pure (fun sc => by cases sc <;> simp [reached,he]) (ptx_step_bra_taken h.1 he hg),
    h.1,rfl,h.2.2⟩

theorem taken (h : Abs s pc ρ) (hc : (P.env t).code = C) {dest p : ℕ} {v : UInt64}
    (hi : C[pc]? = some (some (p,true),.bra dest))
    (hr : look ρ p = some v) (hv : v ≠ 0) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z dest ρ := by
  have hn : v.toNat ≠ 0 := fun e => hv (UInt64.toNat_inj.mp e)
  exact branch h hc hi (by simp [Guard.eval,TState.val,h.2.2 _ _ hr,hn])

theorem fall (h : Abs s pc ρ) (hc : (P.env t).code = C) {dest p : ℕ}
    (hi : C[pc]? = some (some (p,true),.bra dest))
    (hr : look ρ p = some 0) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ρ := by
  have he : (P.env t).code[s.pc]? = some (some (p,true),.bra dest) := by rw [hc,h.2.1]; exact hi
  have step := ptx_step_bra_fall h.1 he (by simp [Guard.eval,TState.val,h.2.2 _ _ hr])
  exact ⟨_,Lane.pure (fun sc => by cases sc <;> simp [reached,he]) step,
    h.1,congrArg (·+1) h.2.1,h.2.2⟩

end PtxSym.Block
