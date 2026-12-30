import SigabaNeoStd.GPU.PTX.Coop.Signal
import SigabaNeoStd.GPU.PTX.Block.Symbolic
import SigabaNeoStd.GPU.PTX.Block.View

namespace PtxSym.Block.Coop
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


/-! The seven control instructions starting with the arrival RMW.
This certificate ties both signed acquire loops and all three branch
targets to the decoded kernel. Only the registers below the temporary
range may be carried across the rendezvous. -/
variable {ptrReg : Reg}
variable {n : ℕ} [NeZero n] {P : Machine (Threads n)} {x y z : State (Threads n)}
  {c : Fin n} {s : Thread} {h old : Bool} {k v : ℕ} {e : Event (Threads n)}

variable {C : List PInstr} {pc d : ℕ} {ρ : SymRegs} {a : UInt64} {t : Threads n}

structure Site (C : List PInstr) (pc d : ℕ) (ptrReg : Reg := 7) : Prop where
  add : C[pc]? = some (none,addInstr ptrReg d (d-1))
  cmp : C[pc+1]? = some (none,.alu (.setp .gt 32 true) (d+1) [.reg d,.imm 4294967295])
  select : C[pc+2]? = some (some (d+1,true),.bra (pc+4))
  neg : C[pc+3]? = some (none,.bra (pc+6))
  low : C[pc+4]? = some (none,spinInstr ptrReg false (d+2) (d+3))
  skip : C[pc+5]? = some (none,.bra (pc+7))
  high : C[pc+6]? = some (none,spinInstr ptrReg true (d+4) (d+5))

namespace Site

def arrive (d : ℕ) (c : Fin n) (ρ : SymRegs) : SymRegs :=
  (d-1,UInt64.ofNat (delta c)) :: ρ

def loop (pc : ℕ) (old : Bool) := pc + if old then 6 else 4

private theorem lt_of_look {b : ℕ} (hb : below b ρ = true) {r : ℕ}
    (h : look ρ r = some a) : r < b := by
  have hmem : (r,a) ∈ ρ := by
    clear hb
    induction ρ with
    | nil => cases h
    | cons kv xs ih =>
      obtain ⟨i,v⟩ := kv
      unfold look at h
      cases he : Nat.beq i r <;> rw [he] at h
      · exact List.mem_cons_of_mem _ (ih h)
      · obtain rfl := Nat.eq_of_beq_eq_true he
        cases h
        exact List.mem_cons_self
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hb _ hmem)

private theorem keep {i : ℕ} {u : UInt64} (hb : below (d-1) ρ = true) (hi : d-1 ≤ i)
    (hs : Abs s pc ((i,u)::ρ)) : Abs s pc ρ := by
  apply hs.sub
  intro r v hv
  have hne : Nat.beq i r = false := by
    cases he : Nat.beq i r with
    | false => rfl
    | true =>
      have := Nat.eq_of_beq_eq_true he
      have := lt_of_look hb hv
      omega
  rw [look,hne]
  exact hv

private theorem pointer (E : Env Reg Loc) (hs : Abs s pc ρ) (ha : look ρ ptrReg = some a) :
    s.val E (counterAddr ptrReg) = some a.toNat := by
  rw [counterAddr,tstate_val_disp,hs.2.2 _ _ ha]
  exact congrArg some (ofInt_add_nat_u64 a.toNat 0 a.toNat_lt)

omit [NeZero n] in
private theorem compare (hC : (P.env t).code = C) (site : Site C pc d ptrReg)
    (hf : s.fault = false) (hp : s.pc = pc) (hv : Sense h v) (m : Mem) :
    Lane P t blank m m (s.set d v).adv
      (((s.set d v).adv.set (d+1) (if h then 0 else 1)).adv) blank := by
  have ins : (P.env t).code[(s.set d v).adv.pc]? =
      some (none,.alu (.setp .gt 32 true) (d+1) [.reg d,.imm 4294967295]) := by
    rw [hC,tstate_adv_pc,tstate_set_pc,hp]
    exact site.cmp
  have step := ptx_step_alu (s := (s.set d v).adv) (vals := [v,4294967295]) hf ins rfl
    (by simp [List.mapM_cons]) rfl
  have eq : AluOp.apply (.setp .gt 32 true) [v,4294967295] = if h then 0 else 1 := by
    change (if Cmp.gt.on 32 true v 4294967295 then 1 else 0) = _
    rw [positive_test hv]
    cases h <;> rfl
  rw [eq] at step
  exact Lane.pure (fun sc => by cases sc <;> rw [reached,ins] <;> simp) step

theorem send (hC : (P.env (c,0)).code = C) (site : Site C pc d ptrReg)
    (hb : below (d-1) ρ = true) (ha : look ρ ptrReg = some a)
    (bytes : (P.env (c,0)).bytes .generic 4 4 a.toNat = some locations)
    (hs : Abs s pc (arrive d c ρ)) (h : Bool) :
    AtAdd P h c s (fun z => Abs z (loop pc h) ρ) := by
  have orig := keep hb (i := d-1) le_rfl hs
  refine ⟨ptrReg,d,d-1,a.toNat,hs.1,by rw [hC,hs.2.1];exact site.add,
    pointer _ orig ha,?_,bytes,?_⟩
  · have eq := hs.2.2 (d-1) (UInt64.ofNat (delta c)) (by simp [arrive,look])
    rwa [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by have := delta_bound c;omega)] at eq
  intro v hv m
  have one := orig.set d (UInt64.ofNat v)
  rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by have := hv.1;omega)] at one
  have two := (keep hb (by omega : d-1 ≤ d) one).set (d+1) (if h then 0 else 1)
  have cmp := compare hC site hs.1 hs.2.1 hv m
  cases h
  · obtain ⟨z,take,hz⟩ := taken (R := blank) (M := m) (N := m) two hC site.select
      (v := 1) (by simp [look]) (by decide)
    exact ⟨z,cmp.before take,keep hb (by omega : d-1 ≤ d+1) hz⟩
  · obtain ⟨u,skip,hu⟩ := fall (R := blank) (M := m) (N := m) two hC site.select
      (by simp [look])
    obtain ⟨z,jump,hz⟩ := branch (R := blank) (M := m) (N := m) hu hC site.neg rfl
    exact ⟨z,cmp.before (skip.before jump),keep hb (by omega : d-1 ≤ d+1) hz⟩

private theorem polled {i j p : ℕ} (hb : below (d-1) ρ = true) (hs : Abs s p ρ)
    (hi : d ≤ i) (hj : d ≤ j) (h : Bool) (v : ℕ) :
    Abs (afterPoll s h i j v) (p+1) ρ := by
  refine ⟨hs.1,congrArg (·+1) hs.2.1,?_⟩
  intro r w hr
  have := lt_of_look hb hr
  rw [afterPoll,tstate_adv_regs,tstate_set_regs_ne _ (by omega : r ≠ j),
    tstate_set_regs_ne _ (by omega : r ≠ i)]
  exact hs.2.2 _ _ hr

omit [NeZero n] in
theorem wait (hC : (P.env (c,0)).code = C) (site : Site C pc d ptrReg)
    (hb : below (d-1) ρ = true) (ha : look ρ ptrReg = some a)
    (bytes : (P.env (c,0)).bytes .generic 4 4 a.toNat = some locations)
    {Q : Thread → Prop} (tail : ∀ u, Abs u (pc+7) ρ → MoveTo P (c,0) Q u)
    (hs : Abs s (loop pc h) ρ) : AtPoll P h c s Q := by
  cases h
  · refine ⟨ptrReg,d+2,d+3,a.toNat,hs.1,by rw [hC,hs.2.1];exact site.low,
      pointer _ hs ha,bytes,?_⟩
    intro v _ m
    have one := polled hb hs (by omega : d ≤ d+2) (by omega : d ≤ d+3) false v
    obtain ⟨u,jump,hu⟩ := branch (R := blank) (M := m) (N := m) one hC site.skip rfl
    obtain ⟨z,rest,hz⟩ := tail u hu m
    exact ⟨z,jump.before rest,hz⟩
  · refine ⟨ptrReg,d+4,d+5,a.toNat,hs.1,by rw [hC,hs.2.1];exact site.high,
      pointer _ hs ha,bytes,?_⟩
    exact fun v _ => tail _ (polled hb hs (by omega : d ≤ d+4) (by omega : d ≤ d+5) true v)

def gate (site : Site C pc d ptrReg) (h : Bool) (ρ : Threads n → SymRegs)
    (R : Condition n) (hC : ∀ t, (P.env t).code = C)
    (hb : ∀ c, below (d-1) (ρ (c,0)) = true) (a : UInt64)
    (ha : ∀ c, look (ρ (c,0)) ptrReg = some a)
    (bytes : ∀ c, (P.env (c,0)).bytes .generic 4 4 a.toNat = some locations)
    (tail : ∀ t u, Abs u (pc+7) (ρ t) → MoveTo P t (R t) u)
    (done : ∀ t u, R t u → u.fault = false ∧ reached (P.env t) u .cta) :
    Gate P h where
  sent c s := Abs s pc (arrive d c (ρ (c,0)))
  poll c s := Abs s (loop pc h) (ρ (c,0))
  rest := R
  add c _ hs := site.send (hC _) (hb c) (ha c) (bytes c) hs h
  wait c _ hs := site.wait (hC _) (hb c) (ha c) (bytes c) (tail _) hs
  ready := done

end Site

end PtxSym.Block.Coop
