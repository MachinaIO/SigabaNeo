import SigabaNeoStd.GPU.PTX.Block.Eval

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! Vector instructions use *one* aligned address check and a list of
individual element events, as in Lachesis.loadStep. -/

set_option maxHeartbeats 1000000

variable {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop} {M N m m' : Mem}
  {s : Thread} {e : Env Reg Loc} {sp : Win} {w addr : ℕ}
  {ds : List Reg} {a : Src Reg} {ls : List (List Loc)} {vs : List UInt64}

inductive Reads (R : Loc → Prop) (M : Mem) (w : ℕ) :
    List (List Loc) → List UInt64 → Prop
  | nil : Reads R M w [] []
  | cons {l ls v vs} (width : List.length l = w) (range : ∀ p ∈ l, R p)
      (size : UInt64.toNat v < 2^(8*w))
      (value : ∀ j p, l[j]? = some p → M p = .num (bits v.toNat (8*j) 8))
      (tail : Reads R M w ls vs) : Reads R M w (l::ls) (v::vs)

def ReadVector (e : Env Reg Loc) (R : Loc → Prop) (M : Mem) (sp : Win)
    (w addr : ℕ) (vs : List UInt64) : Prop :=
  ∃ ls, e.elems sp w vs.length addr = some ls ∧ Reads R M w ls vs

def choices (vs : List UInt64) : List (Val × ℕ) := vs.map fun v => (.num v.toNat,v.toNat)
def gets (ls : List (List Loc)) (cs : List (Val × ℕ)) : List (Ev Loc) :=
  (ls.zip cs).map fun (l,v,_) => .acc ⟨l,.read .weak .ret v⟩

def putRegs (s : Thread) (ds : List Reg) (cs : List (Val × ℕ)) :=
  (ds.zip cs).foldl (fun z (d,_,v) => z.set d v) s

namespace Reads

theorem valid (h : Reads R M w ls vs) : ∀ c ∈ choices vs, Loaded w c.1 c.2 := by
  induction h with
  | nil => simp [choices]
  | cons _ _ hv _ _ ih =>
    intro c hc
    rcases List.mem_cons.mp (show _ ∈ _ :: choices _ from hc) with rfl|hc
    · exact (Nat.mod_eq_of_lt hv).symm
    · exact ih c hc

theorem moves (h : Reads R M w ls vs) (hm : ∀ l, R l → M l = m l) :
    Access m (gets ls (choices vs)) m ∧ ∀ e ∈ gets ls (choices vs), within R blank e := by
  induction h with
  | nil => exact ⟨.nil,by simp [gets]⟩
  | cons hl hr hv he _ ih =>
    refine ⟨.load (hl.symm ▸ hv) ?_ ih.1,?_⟩
    · intro j p hp
      exact (hm p (hr p (List.mem_of_getElem? hp))).symm.trans (he _ _ hp)
    · intro e he
      rcases List.mem_cons.mp he with rfl|h
      · exact hr
      · exact ih.2 _ h

theorem unique {cs : List (Val × ℕ)} (h : Reads R M w ls vs)
    (hm : ∀ l, R l → M l = m l)
    (len : cs.length = vs.length) (valid : ∀ c ∈ cs, Loaded w c.1 c.2)
    (read : Access m (gets ls cs) m') : cs = choices vs ∧ m' = m := by
  induction h generalizing cs with
  | nil =>
    obtain rfl : cs = [] := List.eq_nil_of_length_eq_zero len
    cases read
    exact ⟨rfl,rfl⟩
  | @cons l ls v vs hl hr hv he tail ih =>
    cases cs with
    | nil => simp at len
    | cons c cs =>
      obtain ⟨rv,n⟩ := c
      cases read with
      | @load _ _ z _ _ hz rd more =>
        have eq : z = v.toNat := by
          apply eq_of_bits_eight hz (hl.symm ▸ hv)
          intro j hj
          have hj' := List.getElem?_eq_getElem hj
          exact Val.num.inj ((rd _ _ hj').symm.trans
            ((hm _ (hr _ (List.getElem_mem hj))).symm.trans (he _ _ hj')))
        subst z
        have eq : n = v.toNat := (valid _ List.mem_cons_self).trans (Nat.mod_eq_of_lt hv)
        obtain ⟨rfl,rfl⟩ := ih (Nat.succ.inj len)
          (fun c hc => valid _ (List.mem_cons_of_mem _ hc)) more
        subst n
        exact ⟨rfl,rfl⟩

end Reads

theorem Transfer.list {es : List (Ev Loc)} (h : Transfer m ⟨[es],[]⟩ m')
    (ne : es ≠ [.exit]) : Access m es m' := by
  cases h with
  | exit => contradiction
  | memory h => exact h

theorem Lane.loadVector (hf : s.fault = false)
    (hc : (P.env t).code[s.pc]? = some (none, .ld .weak sp w ds a))
    (ha : s.val (P.env t) a = some addr) (hlen : ds.length = vs.length)
    (hr : ReadVector (P.env t) R M sp w addr vs) :
    Lane P t R M N s (putRegs s ds (choices vs)).adv blank := by
  obtain ⟨ls,he,read⟩ := hr
  have valid : Valid (P.env t) s ⟨[gets ls (choices vs)],[]⟩ (putRegs s ds (choices vs)).adv := by
    unfold Valid
    rw [hc]
    refine ⟨choices vs,?_⟩
    have ok := read.valid
    have len : (choices vs).length = vs.length := List.length_map _
    unfold step Instr.step loadStep
    simp only [hf, Guard.eval, ha, hlen, he, len, true_and, guard, ↓reduceIte,
      Option.bind, Bind.bind, Option.pure_def]
    rw [ite_eq_left ok]
    rfl
  refine Lane.single (fun sc => by cases sc <;> simp [reached,hc]) valid
    (by simpa [fits] using (read.moves (m := M) (fun _ _ => rfl)).2) fun m hm =>
      ⟨⟨_,.memory (read.moves hm).1⟩, ?_⟩
  intro r z b hz hb
  unfold Valid at hz
  rw [hc] at hz
  obtain ⟨cs,run⟩ := hz
  unfold step Instr.step loadStep at run
  simp only [hf,Guard.eval,↓reduceIte,
    ha,hlen,he,Bind.bind,Option.bind,Option.pure_def,guard] at run
  split_ifs at run with ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj run)
  have hx : Access m (gets ls cs) b := hb.list (by
    change gets ls cs ≠ _
    unfold gets
    cases ls.zip cs <;> simp)
  obtain ⟨rfl,rfl⟩ := read.unique hm ok.1 ok.2 hx
  exact ⟨rfl,rfl,fun _ _ => rfl,fun _ h => h.elim⟩

def loaded (ρ : SymRegs) (ds : List Reg) (vs : List UInt64) :=
  (ds.zip vs).foldl (fun σ p => p::σ) ρ

theorem loaded_ok {pc : ℕ} {ρ : SymRegs} (h : Abs s pc ρ) :
    Abs (putRegs s ds (choices vs)).adv (pc+1) (loaded ρ ds vs) := by
  suffices aux : ∀ (ds : List Reg) (vs : List UInt64) (s : Thread) (ρ : SymRegs),
      Abs s pc ρ → Abs (putRegs s ds (choices vs)) pc (loaded ρ ds vs) from
    let z := aux ds vs s ρ h
    ⟨z.1,congrArg (·+1) z.2.1,z.2.2⟩
  intro ds
  induction ds with
  | nil => exact fun _ _ _ a => a
  | cons d ds ih =>
    intro vs s ρ a
    cases vs with
    | nil => exact a
    | cons v vs =>
      exact ih vs (s.set d v.toNat) ((d,v)::ρ) ⟨a.1,a.2.1,(a.set d v).2.2⟩

end PtxSym.Block
