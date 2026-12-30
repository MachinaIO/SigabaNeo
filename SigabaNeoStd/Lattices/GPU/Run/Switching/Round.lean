import SigabaNeoStd.Lattices.GPU.Run.Switching.Fan
import SigabaNeoStd.Lattices.GPU.Run.Switching.Registers

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! The operand order chosen by nvcc for DIT and DIF differs.
A single equality of operators accounts for the commutations, including
the correction addend in modular subtraction. -/

def chooseLt (x y a b : UInt64) :=
  if (if x.toNat < y.toNat then (1:UInt64) else 0) = 0 then b else a

def reduce (q x : UInt64) := x - chooseLt x q 0 q

theorem choose_eq (x y a b : UInt64) :
    chooseLt x y a b = if x.toNat < y.toNat then a else b := by
  unfold chooseLt
  by_cases h : x.toNat < y.toNat
  · rw [ite_eq_left h,ite_eq_left h];rfl
  · rw [ite_eq_right h,ite_eq_right h];rfl

theorem reduce_eq (q x : UInt64) : reduce q x = correct q x := by
  rw [reduce,choose_eq];rfl

def machine (inv : Bool) : ButterflyOps UInt64 :=
  ⟨fun q a b => reduce q (a+b),
   fun q a b => if inv then a-b+chooseLt a b q 0 else chooseLt a b q 0+(a-b),
   fun q a b s => reduce q ((if inv then b*a else a*b)-hi64 a s*q)⟩

theorem machine_eq (inv : Bool) : machine inv = raw := by
  unfold machine raw
  congr 1
  · funext q a b
    exact reduce_eq _ _
  · funext q a b
    rw [choose_eq,Matrix.sub]
    cases inv
    · exact UInt64.add_comm _ _
    · rfl
  · funext q a b s
    rw [reduce_eq,shoup]
    cases inv
    · rfl
    · rw [ite_eq_left (by rfl),UInt64.mul_comm b a]

variable {m : Mode}

def Param.tableFor (p : Param m) (inv : Bool) (c : ℕ) :=
  if inv then p.invLimb c else p.col c

def Param.weights (p : Param m) (inv : Bool) (c : ℕ) := p.tab inv (p.tableFor inv c)

namespace Pass

def args (b : Pass) (inv : Bool) (c j : ℕ) (tab : Roots UInt64) (v : Values) :=
  let u := v (b.place j 0)
  let y := v (b.place j 1)
  let root := b.root c j
  let tw := tab.tw root
  let sh := tab.sh root
  if b = .s1 then [u,y,sh,tw] else if inv then [sh,y,tw,u] else [y,u,sh,tw]

def inputs (b : Pass) (inv : Bool) (c j : ℕ) (tab : Roots UInt64) (v : Values) :=
  (List.range 4).flatMap fun r => b.args inv c (j+256*r) tab v

def pending (b : Pass) (inv : Bool) (c j r : ℕ) :=
  (b.writes "smem" inv c j).drop (if b = .s1 ∧ inv = true then r else 2*r)

def reads (b : Pass) (inv : Bool) (c j r : ℕ) := available true (ro 1) (b.pending inv c j r)

theorem allow (b : Pass) (inv : Bool) (c j : ℕ) {r k : ℕ} (hr : r < 4) (hk : k < 2)
    (l : Loc) (h : cell "smem" b.tile c (b.place (j+256*r) k) l) : b.reads inv c j r l := by
  apply Or.inr
  unfold pending writes
  by_cases vector : b = .s1 ∧ inv = true
  · rw [ite_eq_left vector,ite_eq_left vector]
    obtain ⟨rfl,_⟩ := vector
    rw [first] at h
    interval_cases r <;> interval_cases k
    all_goals first | exact Or.inl (Or.inl h) | exact Or.inl (Or.inr h)
  · rw [ite_eq_right vector,ite_eq_right vector]
    interval_cases r <;> interval_cases k
    all_goals first | exact Or.inl h | exact Or.inr (Or.inl h)

end Pass

def active {m : Mode} (p : Param m) (inv : Bool) (c : Fin p.grid) :=
  inv = true → c.val < 4*p.rows

theorem active.idx {p : Param m} {inv : Bool} {c : Fin p.grid} (h : active p inv c) :
    p.tableFor inv c < m.tables p.l := by
  cases inv
  · exact p.col_table c
  · exact p.inv_table c (h rfl)

structure Round {m : Mode} (p : Param m) (P : Machine (GridId p))
    (x : Data) (L : Layout m) (t : GridId p) (inv : Bool) (b : Pass)
    (v : Values) (M N : Mem) : Prop where
  dev : Device p P x L
  valid : active p inv t.1
  stable : Stable P M
  source : holds "smem" b.tile t.1 v M
  target : holds "smem" b.tile t.1 (Switching.stage (p.weights inv t.1) inv t.1 b v) N

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

variable {M N : Mem} {v : Values} {b : Pass} {inv : Bool} {r k addr : ℕ}

def pid (j r : ℕ) := j+256*r

theorem pid_lt (j : Fin 256) (hr : r < 4) : pid j r < 1024 := by unfold pid;omega

namespace Round

theorem input (a : Round p P x L t inv b v M N) (r k : ℕ) (hr : r < 4) (hk : k < 2)
    (eq : addr = addressOf b.tile (b.place (pid t.2 r) k)) :
    Load (P.env t) (b.reads inv t.1 t.2 r) M (.sp .shared) 8 addr
      (v (b.place (pid t.2 r) k)).toNat := by
  rw [eq]
  exact a.source.load (a.dev.array t) (b.place_lt (pid_lt t.2 hr) hk)
    (b.allow inv t.1 t.2 hr hk)

theorem input2 (a : Round p P x L t inv .s1 v M N) (r : ℕ) (hr : r < 4)
    (eq : addr = addressOf .line (2*pid t.2 r)) :
    ReadVector (P.env t) (Pass.s1.reads inv t.1 t.2 r) M (.sp .shared) 8 addr
      [v (Pass.s1.place (pid t.2 r) 0),v (Pass.s1.place (pid t.2 r) 1)] := by
  rw [eq,Pass.first,Pass.first,Nat.add_zero]
  apply holds.read2 a.source (a.dev.array t) (pid_lt t.2 hr)
  intro l h
  rcases h with q|q
  · apply Pass.s1.allow inv t.1 t.2 hr (by decide : 0 < 2)
    rwa [Pass.first,Nat.add_zero]
  · apply Pass.s1.allow inv t.1 t.2 hr (by decide : 1 < 2)
    rwa [Pass.first]

def out (p : Param m) (t : GridId p) (inv : Bool) (b : Pass) (v : Values) (r : ℕ) :=
  pair (machine inv) (p.weights inv t.1) inv t.1 b v (pid t.2 r)

theorem first (a : Round p P x L t inv b v M N) (r : ℕ) (hr : r < 4)
    (eq : addr = addressOf b.tile (b.place (pid t.2 r) 0)) :
    Store (P.env t) N (.sp .shared) 8 addr (out p t inv b v r).1.toNat
      (cell "smem" b.tile t.1 (b.place (pid t.2 r) 0)) := by
  have a' := a.target.store (a.dev.array t) (b.place_lt (pid_lt t.2 hr) (by decide : 0 < 2))
  rw [stage_at _ _ _ _ _ _ (by decide : 0 < 2),ite_eq_left rfl] at a'
  rw [eq,out,machine_eq]
  exact a'

theorem second (a : Round p P x L t inv b v M N) (r : ℕ) (hr : r < 4)
    (eq : addr = addressOf b.tile (b.place (pid t.2 r) 1)) :
    Store (P.env t) N (.sp .shared) 8 addr (out p t inv b v r).2.toNat
      (cell "smem" b.tile t.1 (b.place (pid t.2 r) 1)) := by
  have a' := a.target.store (a.dev.array t) (b.place_lt (pid_lt t.2 hr) (by decide : 1 < 2))
  rw [stage_at _ _ _ _ _ _ (by decide : 1 < 2),ite_eq_right (by decide : (1:ℕ) ≠ 0)] at a'
  rw [eq,out,machine_eq]
  exact a'

theorem output2 (a : Round p P x L t true .s1 v M N) (r : ℕ) (hr : r < 4)
    (eq : addr = addressOf .line (2*pid t.2 r)) :
    WriteVector (P.env t) N (.sp .shared) 8 addr
      [(out p t true .s1 v r).1,(out p t true .s1 v r).2] (adjacent "smem" t.1 (pid t.2 r)) := by
  have a' := holds.write2 a.target (a.dev.array t) (pid_lt t.2 hr)
  have stage' := @stage_at (p.weights true t.1) true t.1 .s1 v (pid t.2 r)
  have h := @stage' 0 (by decide : 0 < 2)
  have k := @stage' 1 (by decide : 1 < 2)
  rw [Pass.first,Nat.add_zero,ite_eq_left rfl] at h
  rw [Pass.first,ite_eq_right (by decide : (1:ℕ) ≠ 0)] at k
  rw [h,k] at a'
  rw [eq,out,machine_eq]
  exact a'

def factor (p : Param m) (L : Layout m) (t : GridId p) (inv : Bool) (b : Pass) (r : ℕ)
    (shoup : Bool) :=
  address (u (L.inAddrs m.tab)) (49168*p.tableFor inv t.1 +
    ((twBase inv + if shoup then 4096 else 0) + b.root t.1 (pid t.2 r)))

theorem tw (a : Round p P x L t inv b v M N) (r : ℕ) {ws : List WriteSet}
    (eq : addr = (factor p L t inv b r false).toNat) :
    Load (P.env t) (available true (ro 1) ws) M .generic 8 addr
      ((p.weights inv t.1).tw (b.root t.1 (pid t.2 r))).toNat := by
  rw [eq]
  have := b.root_lt t.1 (pid t.2 r)
  exact a.dev.table a.stable t a.valid.idx
    (show twBase inv + b.root t.1 (pid t.2 r) < 49168 by unfold twBase;split <;> omega)
    (fun _ h => Or.inl h)

theorem sh (a : Round p P x L t inv b v M N) (r : ℕ) {ws : List WriteSet}
    (eq : addr = (factor p L t inv b r true).toNat) :
    Load (P.env t) (available true (ro 1) ws) M .generic 8 addr
      ((p.weights inv t.1).sh (b.root t.1 (pid t.2 r))).toNat := by
  rw [eq]
  have := b.root_lt t.1 (pid t.2 r)
  exact a.dev.table a.stable t a.valid.idx
    (show twBase inv + 4096 + b.root t.1 (pid t.2 r) < 49168 by unfold twBase;split <;> omega)
    (fun _ h => Or.inl h)

end Round

end SigabaNeo.Lattices.GPU.Switching
