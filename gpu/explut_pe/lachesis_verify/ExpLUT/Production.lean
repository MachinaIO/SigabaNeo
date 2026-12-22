import ExpLUT.Dispatch

/-! The two inlined peDecode layouts, through the last store of result->phase.
    Induction follows the unrolled coefficient code and the four trips around
    the row loop. The mixed-radix bit test starts after this prefix. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

structure PhaseInput where
  res : Nat
  ct : Nat
  pk : Nat
  ring : Nat
  modulus : Nat → Nat
  y : Nat → Nat
  z : Nat → Nat
  row : Nat → Nat → Nat

namespace PhaseInput

def q (p : PhaseInput) (i : Nat) := p.modulus (i / 16)

def Canonical (p : PhaseInput) (n : Nat) :=
  ∀ i < n, p.y i < p.q i ∧ p.z i < p.q i ∧ 2 * p.q i < B ∧
    ∀ r < 4, p.row r i < p.q i

/-- Flatten the q towers in coefficient order. The initial subtraction uses
    the second public message row. Each step subtracts one peDec result. -/
def phase (p : PhaseInput) (i : Nat) : Nat → Nat
  | 0 => (p.y i + p.q i - p.z i) % p.q i
  | r+1 => (p.phase i r + p.q i - p.row r i) % p.q i

end PhaseInput

private def blocks {α : Type} (f : Nat → List α) (i : Nat) : Nat → List α
  | 0 => []
  | k+1 => f i ++ blocks f (i+1) k

private theorem certifyBlocks {e : E} {cut : S → Prop} {s : S} {i k n : Nat}
    {tail : Code} {rest : List Access} {body : Nat → Code} {trace : Nat → List Access}
    (inv : Nat → S → Prop) (hn : i+k = n) (h : inv i s)
    (step : ∀ j < n, ∀ t, inv j t → ∀ u v,
      (∀ t', inv (j+1) t' → Cert e cut t' u v) →
       Cert e cut t (body j ++ u) (trace j ++ v))
    (finish : ∀ t, inv n t → Cert e cut t tail rest) :
    Cert e cut s (blocks body i k ++ tail) (blocks trace i k ++ rest) := by
  induction k generalizing i s with
  | zero => exact finish s (by simpa [← hn] using h)
  | succ k ih =>
    rw [blocks, blocks, List.append_assoc, List.append_assoc]
    apply step i (by omega) s h
    exact fun t ht => ih (by omega) ht

private def qr (i : Nat) := 17 + 113 * (i / 16)
private def xr (i : Nat) := 24 + 7*i + i/16

private def msg (ct pk : Int) (i : Nat) : Code :=
  let x := xr i
  let q := qr i
  (if i%16 = 0 then [(none,.ld .weak (.sp .global) 8 [q] (.disp 16 64 (8*(i/16 : Nat))))] else []) ++
  [(none,.ld .weak (.sp .global) 8 [x-6] (.disp 14 64 (ct+8*i))),
   (none,.ld .weak (.sp .global) 8 [x-5] (.disp 15 64 (pk+8*i))),
   (none,.alu (.add 64) (x-4) [.reg (x-6),.reg q]),
   (none,.alu (.sub 64) (x-3) [.reg (x-4),.reg (x-5)]),
   (none,.alu (.setp .lt 64 false) (x-2) [.reg (x-3),.reg q]),
   (none,.alu .selp (x-1) [.imm 0,.reg q,.reg (x-2)]),
   (none,.alu (.sub 64) x [.reg (x-3),.reg (x-1)])]

private def msgReads (p : PhaseInput) (ct pk : Int) (i : Nat) : List Access :=
  (if i%16 = 0 then [.read (.sp .global) 8 (address p.ring (8*(i/16 : Nat))) (p.q i)] else []) ++
  [.read (.sp .global) 8 (address p.ct (ct+8*i)) (p.y i),
   .read (.sp .global) 8 (address p.pk (pk+8*i)) (p.z i)]

private def saved (p : PhaseInput) (i : Nat) (s : S) :=
  s.pc = 15 + 7*i + (i+15)/16 ∧
  s.regs 8 = some p.res ∧ s.regs 14 = some p.ct ∧
  s.regs 15 = some p.pk ∧ s.regs 16 = some p.ring ∧
  ∀ j < i, s.regs (qr j) = some (p.q j) ∧ s.regs (xr j) = some (p.phase j 0)

private theorem msgStep {e : E} {cut : S → Prop} {p : PhaseInput} {n : Nat}
    (hc : p.Canonical n) (ct pk : Int) (i : Nat) (hi : i < n) (s : S)
    (hs : saved p i s) (u : Code) (v : List Access)
    (finish : ∀ t, saved p (i+1) t → Cert e cut t u v) :
    Cert e cut s (msg ct pk i ++ u) (msgReads p ct pk i ++ v) := by
  obtain ⟨hpc,hr,hy,hz,ha,hprev⟩ := hs
  have hdiff : diff (p.y i) (p.z i) (p.q i) = p.phase i 0 :=
    diff_eq (hc i hi).1 (hc i hi).2.1 (hc i hi).2.2.1
  have hx : qr i < xr i - 6 := by unfold qr xr; omega
  have hp : 16 < qr i := by unfold qr; omega
  unfold msg msgReads
  dsimp only
  suffices work : ∀ t : S, t.pc = 16 + 7*i + i/16 →
      t.regs 8 = some p.res → t.regs 14 = some p.ct → t.regs 15 = some p.pk →
      t.regs 16 = some p.ring → t.regs (qr i) = some (p.q i) →
      (∀ j < i, t.regs (qr j) = some (p.q j) ∧ t.regs (xr j) = some (p.phase j 0)) →
      Cert e cut t ((msg ct pk i).drop (if i%16 = 0 then 1 else 0) ++ u)
        ((msgReads p ct pk i).drop (if i%16 = 0 then 1 else 0) ++ v) by
    by_cases h : i%16 = 0
    · simp only [h, ite_true, List.cons_append, List.nil_append]
      refine Cert.load (by simp [TState.val,ha,address]) ?_
      simp only [msg,msgReads,h,ite_true,List.cons_append,List.nil_append,List.drop_succ_cons,
        List.drop_zero] at work
      apply work
      · change s.pc + 1 = _; omega
      · simpa [TState.adv,TState.set,show 8 ≠ qr i by omega]
      · simpa [TState.adv,TState.set,show 14 ≠ qr i by omega]
      · simpa [TState.adv,TState.set,show 15 ≠ qr i by omega]
      · simpa [TState.adv,TState.set,show 16 ≠ qr i by omega]
      · simp [TState.adv,TState.set]
      · intro j hj
        have a : qr j ≠ qr i := by unfold qr; omega
        have b : xr j ≠ qr i := by unfold qr xr; omega
        simpa [TState.adv,TState.set,a,b] using hprev j hj
    · simp only [msg,msgReads,h,ite_false,List.drop_zero] at work
      simp only [h,ite_false]
      apply work s (by omega) hr hy hz ha _ hprev
      have a : qr i = qr (i-1) := by unfold qr; omega
      have b : p.q i = p.q (i-1) := by unfold PhaseInput.q; congr 1; omega
      rw [a,b]
      exact (hprev _ (by omega)).1
  intro t ht tr ty tz ta tq tp
  have ex : xr i ≥ 24 := by unfold xr; omega
  simp only [msg,msgReads]
  split <;> simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  all_goals
    refine Cert.load (by simp [TState.val,ty,address]) ?_
    refine Cert.load (by simp [TState.val,TState.adv,TState.set,tz,address, show 15 ≠ xr i - 6 by omega]) ?_
    refine Cert.alu [p.y i,p.q i] ?_ rfl rfl ?_
    · simp [TState.val,TState.adv,TState.set,tq, show xr i-6 ≠ xr i-5 by omega,
        show qr i ≠ xr i-5 by omega, show qr i ≠ xr i-6 by omega]
    refine Cert.alu [add (p.y i) (p.q i),p.z i] ?_ rfl rfl ?_
    · simp [TState.val,TState.adv,TState.set,add, show xr i-5 ≠ xr i-4 by omega]
    refine Cert.alu [sub (add (p.y i) (p.q i)) (p.z i),p.q i] ?_ rfl rfl ?_
    · simp [TState.val,TState.adv,TState.set,tq,sub, show qr i ≠ xr i-3 by omega,
        show qr i ≠ xr i-4 by omega,show qr i ≠ xr i-5 by omega,show qr i ≠ xr i-6 by omega]
    refine Cert.alu [0,p.q i,lt (sub (add (p.y i) (p.q i)) (p.z i)) (p.q i)] ?_ rfl rfl ?_
    · simp [TState.val,TState.adv,TState.set,tq,lt,show qr i ≠ xr i-2 by omega,
        show qr i ≠ xr i-3 by omega,show qr i ≠ xr i-4 by omega,
        show qr i ≠ xr i-5 by omega,show qr i ≠ xr i-6 by omega]
    refine Cert.alu [sub (add (p.y i) (p.q i)) (p.z i),sel 0 (p.q i) (lt (sub (add (p.y i) (p.q i)) (p.z i)) (p.q i))] ?_ rfl rfl ?_
    · simp [TState.val,TState.adv,TState.set,sel,sub,show xr i-3 ≠ xr i-1 by omega,show xr i-3 ≠ xr i-2 by omega]
    apply finish
    unfold saved
    generalize ht' : TState.adv _ = t'
    have mem (j : Nat) (hj : j < xr i-6) : t'.regs j = t.regs j := by
      rw [← ht']
      simp only [TState.adv,TState.set,ite_false,(show j ≠ xr i by omega),
        (show j ≠ xr i - 1 by omega),(show j ≠ xr i - 2 by omega),
        (show j ≠ xr i - 3 by omega),(show j ≠ xr i - 4 by omega),
        (show j ≠ xr i - 5 by omega),(show j ≠ xr i - 6 by omega)]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [← ht']; change t.pc+7 = _; omega
    · rwa [mem _ (by omega)]
    · rwa [mem _ (by omega)]
    · rwa [mem _ (by omega)]
    · rwa [mem _ (by omega)]
    intro j hj
    by_cases hji : j = i
    · subst j
      constructor
      · rwa [mem _ (by omega)]
      · rw [← ht']; simp only [TState.adv,TState.set,ite_true]
        exact congrArg some hdiff
    have h1 : qr j < xr i - 6 := by unfold qr xr; omega
    have h2 : xr j < xr i - 6 := by unfold xr; omega
    obtain ⟨a,b⟩ := tp j (by omega)
    rw [mem _ h1,mem _ h2]; exact ⟨a,b⟩

private def corr (a b : Nat) (d : Int) (i : Nat) : Code :=
  let x := xr i
  let q := qr i
  let t := b + 5*i
  [(none,.ld .weak (.sp .global) 8 [t] (.disp a 64 (8*i-d))),
   (none,.alu (.add 64) (t+1) [.reg x,.reg q]),
   (none,.alu (.sub 64) (t+2) [.reg (t+1),.reg t]),
   (none,.alu (.setp .lt 64 false) (t+3) [.reg (t+2),.reg q]),
   (none,.alu .selp (t+4) [.imm 0,.reg q,.reg (t+3)]),
   (none,.alu (.sub 64) x [.reg (t+2),.reg (t+4)])]

private def corrReads (p : PhaseInput) (base : Nat) (d : Int) (r i : Nat) : List Access :=
  [.read (.sp .global) 8 (address base (8*i-d)) (p.row r i)]

private def correcting (p : PhaseInput) (n a c base pc r i : Nat) (s : S) :=
  s.pc = pc + 6*i ∧ s.regs 8 = some p.res ∧ s.regs a = some base ∧ s.regs c = some r ∧
  ∀ j < n, s.regs (qr j) = some (p.q j) ∧
    s.regs (xr j) = some (p.phase j (if j < i then r+1 else r))

private theorem corrStep {e : E} {cut : S → Prop} {p : PhaseInput} {n : Nat}
    (hc : p.Canonical n) (a b c base pc r : Nat) (d : Int) (hr : r < 4)
    (ha : xr (n-1) < a) (hb : a < b) (hca : xr (n-1) < c) (hcb : c < b)
    (i : Nat) (hi : i < n) (s : S)
    (hs : correcting p n a c base pc r i s) (u : Code) (v : List Access)
    (finish : ∀ t, correcting p n a c base pc r (i+1) t → Cert e cut t u v) :
    Cert e cut s (corr a b d i ++ u) (corrReads p base d r i ++ v) := by
  obtain ⟨hpc,hres,hbase,hrc,hprev⟩ := hs
  obtain ⟨tq,tx⟩ := hprev i hi
  simp only [lt_self_iff_false,ite_false] at tx
  have hx : xr i ≤ xr (n-1) := by unfold xr; omega
  have hq : qr i < xr i := by unfold qr xr; omega
  have hdiff : diff (p.phase i r) (p.row r i) (p.q i) = p.phase i (r+1) := by
    refine diff_eq ?_ ((hc i hi).2.2.2 r hr) (hc i hi).2.2.1
    have hp := Nat.zero_lt_of_lt (hc i hi).1
    cases r <;> rw [PhaseInput.phase] <;> exact Nat.mod_lt _ hp
  let x := p.phase i r
  let y := p.row r i
  let q := p.q i
  let z := sub (add x q) y
  refine Cert.load (by simp [TState.val,hbase,address]) ?_
  refine Cert.alu [x,q] ?_ rfl rfl ?_
  · simp [TState.val,TState.adv,TState.set,tx,tq,x,q,
      show xr i ≠ b+5*i by omega, show qr i ≠ b+5*i by omega]
  refine Cert.alu [add x q,y] ?_ rfl rfl ?_
  · simp [TState.val,TState.adv,TState.set,add,y]
  refine Cert.alu [z,q] ?_ rfl rfl ?_
  · simp [TState.val,TState.adv,TState.set,tq,z,sub,q,
      show qr i ≠ b+5*i+2 by omega,show qr i ≠ b+5*i+1 by omega,show qr i ≠ b+5*i by omega]
  refine Cert.alu [0,q,lt z q] ?_ rfl rfl ?_
  · simp [TState.val,TState.adv,TState.set,tq,lt,q,show qr i ≠ b+5*i+3 by omega,
      show qr i ≠ b+5*i+2 by omega,show qr i ≠ b+5*i+1 by omega,show qr i ≠ b+5*i by omega]
  refine Cert.alu [z,sel 0 q (lt z q)] ?_ rfl rfl ?_
  · simp [TState.val,TState.adv,TState.set,sel,z,sub]
  apply finish
  unfold correcting
  generalize ht : TState.adv _ = t
  have mem (j : Nat) (hj : j < b) (hne : j ≠ xr i) : t.regs j = s.regs j := by
    rw [← ht]
    simp only [TState.adv,TState.set,hne,show j ≠ b+5*i+4 by omega,show j ≠ b+5*i+3 by omega,
      show j ≠ b+5*i+2 by omega,show j ≠ b+5*i+1 by omega,show j ≠ b+5*i by omega,
      ite_false]
  have hmin : 8 < xr i := by unfold xr; omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← ht]; change s.pc+6 = _; omega
  · rwa [mem _ (by omega) (by omega)]
  · rwa [mem _ (by omega) (by omega)]
  · rwa [mem _ (by omega) (by omega)]
  intro j hj
  have hxj : xr j ≤ xr (n-1) := by unfold xr; omega
  have hqj : qr j < xr j := by unfold qr xr; omega
  have hne : qr j ≠ xr i := by
    unfold qr xr
    by_cases h : j/16 ≤ i/16 <;> omega
  obtain ⟨hq',hx'⟩ := hprev j hj
  rw [mem _ (by omega) hne]
  refine ⟨hq',?_⟩
  by_cases hji : j = i
  · subst j
    rw [← ht]
    simp only [TState.adv,TState.set,ite_true,Nat.lt_succ_self]
    exact congrArg some hdiff
  simp only [mem _ (by omega) (show xr j ≠ xr i by unfold xr; omega),
    show (j < i + 1) = (j < i) by exact propext (by omega)]
  exact hx'

private def computed (p : PhaseInput) (n r : Nat) (s : S) :=
  ∀ i < n, s.regs (qr i) = some (p.q i) ∧ s.regs (xr i) = some (p.phase i r)

private def writes (n a z i : Nat) : Code :=
  [(none,.st .weak (.sp .global) 8 (.disp a 64 (64*n+8*i))
    [.reg (if i < n then xr i else z)])]

private def phaseWrites (p : PhaseInput) (n i : Nat) : List Access :=
  [.write (address p.res (64*n+8*i)) ((if i < n then p.phase i 4 else 0) % B)]

private theorem storeAll {e : E} {cut : S → Prop} {p : PhaseInput} {n : Nat}
    (a z : Nat) (s : S) (ha : s.regs a = some p.res) (hz : s.regs z = some 0)
    (hs : computed p n 4 s) (tail : Code)
    (finish : ∀ t : S, t.pc = s.pc + 2*n → t.regs = s.regs → cut t) :
    Cert e cut s (blocks (writes n a z) 0 (2*n) ++ tail) (blocks (phaseWrites p n) 0 (2*n)) := by
  rw [← List.append_nil (blocks (phaseWrites p n) _ _)]
  refine certifyBlocks (fun i t => t.pc = s.pc+i ∧ t.regs = s.regs)
    (n := 2*n) (by omega) ⟨rfl,rfl⟩ ?_ ?_
  · intro i _ t ht u v k
    refine Cert.store (if i < n then p.phase i 4 else 0) ?_ ?_ ?_
    · simp [TState.val,ht.2,ha,address]
    · simp only [TState.val,ht.2]
      split
      · exact (hs i (by assumption)).2
      · exact hz
    exact k _ ⟨by change t.pc+1 = _; omega,ht.2⟩
  · exact fun t ht => Cert.reached (finish t ht.1 ht.2)

private def smallCode : Code :=
  blocks (corr 469 471 256) 0 64 ++
  [(none,.alu (.add 64) 469 [.reg 469,.imm 1024]),
   (none,.alu (.add 32) 470 [.reg 470,.imm 1]),
   (none,.alu (.setp .ne 32 true) 791 [.reg 470,.imm 4]),
   (some (791,true),.bra 469)]

private def noisyCode : Code :=
  [(none,.alu (.mulWide 32 true) 809 [.reg 808,.imm 1792]),
   (none,.alu (.add 64) 810 [.reg 8,.reg 809])] ++
  blocks (corr 810 811 0) 0 112 ++
  [(none,.alu (.add 32) 808 [.reg 808,.imm 1]),
   (none,.alu (.setp .ne 32 true) 1371 [.reg 808,.imm 4]),
   (some (1371,true),.bra 807)]

private def smallBase (res : Nat) : Nat → Nat
  | 0 => add res 256
  | r+1 => add (smallBase res r) 1024

private def noisyBase (res r : Nat) :=
  add res (AluOp.apply (.mulWide 32 true) [r,1792])

private def rowTrace (p : PhaseInput) (n : Nat) (base : Nat → Nat) (d : Int) (r : Nat) :=
  blocks (corrReads p (base r) d r) 0 n

private theorem addOne (r : Nat) (hr : r ≤ 3) :
    AluOp.apply (.add 32) [r,1] = r+1 := by
  change (r+1)%2^32 = r+1
  exact Nat.mod_eq_of_lt (by omega)

private theorem again (r : Nat) (hr : r < 3) :
    AluOp.apply (.setp .ne 32 true) [r+1,4] = 1 := by
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases this with rfl|rfl|rfl <;> rfl

private theorem smallLoop {e : E} {cut : S → Prop} {p : PhaseInput} {tail : Code}
    {rest : List Access} (hc : p.Canonical 64) (hb : e.code.drop 469 = smallCode ++ tail)
    (finish : ∀ t : S, t.pc = 857 → t.regs 8 = some p.res → computed p 64 4 t →
      Cert e cut t tail rest)
    (k r : Nat) (hk : r+k = 3) (s : S) (hpc : s.pc = 469)
    (hs : s.regs 8 = some p.res) (ha : s.regs 469 = some (smallBase p.res r))
    (hcount : s.regs 470 = some r) (hx : computed p 64 r s) :
    Cert e cut s (smallCode ++ tail)
      (blocks (rowTrace p 64 (smallBase p.res) 256) r (k+1) ++ rest) := by
  induction k generalizing r s with
  | zero | succ k =>
    rw [blocks,rowTrace,smallCode,List.append_assoc,List.append_assoc]
    refine certifyBlocks (correcting p 64 469 470 (smallBase p.res r) 469 r)
      (n := 64) rfl ⟨hpc,hs,ha,hcount,by simpa [computed] using hx⟩
      (corrStep hc 469 471 470 _ _ r 256 (by omega) (by decide) (by decide)
        (by decide) (by decide)) ?_
    intro t ht
    obtain ⟨htpc,hres,hbase,hr,vals⟩ := ht
    refine Cert.alu [smallBase p.res r,1024] (by simp [TState.val,hbase]) rfl rfl ?_
    refine Cert.alu [r,1] (by simp [TState.val,TState.set,TState.adv,hr]) rfl rfl ?_
    rw [addOne r (by omega)]
    refine Cert.alu [r+1,4] rfl rfl rfl ?_
    have hv : computed p 64 (r+1) t := by
      intro j hj
      simpa [hj] using vals j hj
    first
    | (have hr3 : r = 3 := by omega
       subst r
       refine Cert.skip rfl (finish _ ?_ ?_ ?_)
       · change t.pc+4 = _; omega
       · exact hres
       intro j hj
       have hq : qr j ≤ 356 := by unfold qr; omega
       have hxj : xr j ≤ 468 := by unfold xr; omega
       simpa [TState.adv,TState.set,show qr j ≠ 469 by omega,show qr j ≠ 470 by omega,
         show qr j ≠ 791 by omega,show xr j ≠ 469 by omega,show xr j ≠ 470 by omega,
         show xr j ≠ 791 by omega] using hv j hj)
    | (rename_i ih
       refine Cert.take (congrArg some (again r (by omega))) ?_
       rw [hb]
       refine ih (r+1) (by omega) _ rfl hres ?_ rfl ?_
       · rw [smallBase]; rfl
       intro j hj
       have hq : qr j ≤ 356 := by unfold qr; omega
       have hxj : xr j ≤ 468 := by unfold xr; omega
       simpa [TState.adv,TState.set,show qr j ≠ 469 by omega,show qr j ≠ 470 by omega,
         show qr j ≠ 791 by omega,show xr j ≠ 469 by omega,show xr j ≠ 470 by omega,
         show xr j ≠ 791 by omega] using hv j hj)

private theorem noisyLoop {e : E} {cut : S → Prop} {p : PhaseInput} {tail : Code}
    {rest : List Access} (hc : p.Canonical 112) (hb : e.code.drop 807 = noisyCode ++ tail)
    (finish : ∀ t : S, t.pc = 1484 → t.regs 8 = some p.res → computed p 112 4 t →
      Cert e cut t tail rest)
    (k r : Nat) (hk : r+k = 3) (s : S) (hpc : s.pc = 807)
    (hs : s.regs 8 = some p.res) (hcount : s.regs 808 = some r) (hx : computed p 112 r s) :
    Cert e cut s (noisyCode ++ tail)
      (blocks (rowTrace p 112 (noisyBase p.res) 0) r (k+1) ++ rest) := by
  induction k generalizing r s with
  | zero | succ k =>
    rw [blocks,rowTrace,noisyCode,List.append_assoc,List.append_assoc]
    refine Cert.alu [r,1792] (by simp [TState.val,hcount]) rfl rfl ?_
    refine Cert.alu [p.res,AluOp.apply (.mulWide 32 true) [r,1792]]
      (by simp [TState.val,TState.adv,TState.set,hs]) rfl rfl ?_
    refine certifyBlocks (correcting p 112 810 808 (noisyBase p.res r) 809 r)
      (n := 112) rfl ⟨?_,?_,rfl,?_,?_⟩
      (corrStep hc 810 811 808 _ _ r 0 (by omega) (by decide) (by decide)
        (by decide) (by decide)) ?_
    · change s.pc+2 = _; omega
    · exact hs
    · exact hcount
    · intro j hj
      have hq : qr j ≤ 695 := by unfold qr; omega
      have hxj : xr j ≤ 807 := by unfold xr; omega
      simpa [TState.adv,TState.set,show qr j ≠ 809 by omega,show qr j ≠ 810 by omega,
        show xr j ≠ 809 by omega,show xr j ≠ 810 by omega] using hx j hj
    intro t ht
    obtain ⟨htpc,hres,hbase,hr,vals⟩ := ht
    refine Cert.alu [r,1] (by simp [TState.val,hr]) rfl rfl ?_
    rw [addOne r (by omega)]
    refine Cert.alu [r+1,4] rfl rfl rfl ?_
    have hv : computed p 112 (r+1) t := by
      intro j hj
      simpa [hj] using vals j hj
    first
    | (have hr3 : r = 3 := by omega
       subst r
       refine Cert.skip rfl (finish _ ?_ hres ?_)
       · change t.pc+3 = _; omega
       intro j hj
       have hq : qr j ≤ 695 := by unfold qr; omega
       have hxj : xr j ≤ 807 := by unfold xr; omega
       simpa [TState.adv,TState.set,show qr j ≠ 808 by omega,show qr j ≠ 1371 by omega,
         show xr j ≠ 808 by omega,show xr j ≠ 1371 by omega] using hv j hj)
    | (rename_i ih
       refine Cert.take (congrArg some (again r (by omega))) ?_
       rw [hb]
       refine ih (r+1) (by omega) _ rfl hres rfl ?_
       intro j hj
       have hq : qr j ≤ 695 := by unfold qr; omega
       have hxj : xr j ≤ 807 := by unfold xr; omega
       simpa [TState.adv,TState.set,show qr j ≠ 808 by omega,show qr j ≠ 1371 by omega,
         show xr j ≠ 808 by omega,show xr j ≠ 1371 by omega] using hv j hj)

private def front (n exitPC : Nat) (ct pk : Int) : Code :=
  (decodeHead exitPC ct pk).take 15 ++ blocks (msg ct pk) 0 n

private def frontReads (p : PhaseInput) (n : Nat) (ct pk : Int) :=
  decodeArgs p.res p.ct p.pk p.ring ++ blocks (msgReads p ct pk) 0 n

private theorem frontCert {e : E} {cut : S → Prop} {p : PhaseInput} {n : Nat}
    (exitPC : Nat) (ct pk : Int) (hc : p.Canonical n)
    (h0 : e.initial 0 = some 32) (h1 : e.initial 1 = some 0) (h2 : e.initial 2 = some 0)
    (he : e.entry = 0) (tail : Code) (rest : List Access)
    (finish : ∀ t : S, t.pc = 15 + 7*n + (n+15)/16 → t.regs 8 = some p.res →
       computed p n 0 t → Cert e cut t tail rest) :
    Cert e cut e.start (front n exitPC ct pk ++ tail) (frontReads p n ct pk ++ rest) := by
  rw [front,frontReads,List.append_assoc,List.append_assoc]
  refine Cert.load rfl (Cert.load rfl (Cert.load rfl (Cert.load rfl (Cert.load rfl ?_))))
  refine Cert.alu _ rfl rfl rfl ?_
  refine Cert.alu [32] ?_ rfl rfl (Cert.alu [0] ?_ rfl rfl (Cert.alu [0] ?_ rfl rfl ?_))
  · simp [Env.start,TState.set,TState.adv,TState.val,h0]
  · simp [Env.start,TState.set,TState.adv,TState.val,h1]
  · simp [Env.start,TState.set,TState.adv,TState.val,h2]
  refine Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl (Cert.skip rfl ?_))
  refine Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl ?_))
  refine certifyBlocks (saved p) (n := n) (by omega)
    ⟨?_,rfl,rfl,rfl,rfl,by intro i hi; omega⟩ (msgStep hc ct pk) ?_
  · change e.entry + 15 = 15
    rw [he]
  · exact fun t ht => finish t ht.1 ht.2.1 ht.2.2.2.2.2

private def smallInit : Code :=
  [(none,.alu (.add 64) 469 [.reg 8,.imm 256]), (none,.alu .mov 470 [.imm 0])]

private def noisyInit : Code := [(none,.alu .mov 808 [.imm 0])]

private def smallStore : Code :=
  [(none,.ld .weak (.sp .param) 8 [792] (.imm 262144)),
   (none,.alu .mov 793 [.reg 792]),
   (none,.ld .weak (.sp .param) 8 [794] (.imm 262168)),
   (none,.alu .mov 795 [.reg 794]),
   (none,.alu .mov 796 [.imm 0])] ++ blocks (writes 64 795 796) 0 128

private def noisyStore : Code :=
  [(none,.ld .weak (.sp .param) 8 [1372] (.imm 262144)),
   (none,.alu .mov 1373 [.reg 1372]),
   (none,.alu .mov 1374 [.imm 0])] ++ blocks (writes 112 8 1374) 0 224

/-- Prefix checked against the complete production bodies for L=4 and L=7. -/
def phaseHead (L exitPC : Nat) (ct pk : Int) : Code :=
  if L = 4 then
    (front 64 exitPC ct pk ++ smallInit) ++ smallCode ++ smallStore
  else
    (front 112 exitPC ct pk ++ noisyInit) ++ noisyCode ++ noisyStore

/-- Ordered numeric memory contract. The layout has n words over q and
    n auxiliary words. The latter are written as zero. -/
def phaseTrace (p : PhaseInput) (L : Nat) (ct pk : Int) : List Access :=
  if L = 4 then
    frontReads p 64 ct pk ++
    (blocks (rowTrace p 64 (smallBase p.res) 256) 0 4 ++
    ([.read (.sp .param) 8 262144 p.ring,.read (.sp .param) 8 262168 p.res] ++
    blocks (phaseWrites p 64) 0 128))
  else
    frontReads p 112 ct pk ++
    (blocks (rowTrace p 112 (noisyBase p.res) 0) 0 4 ++
    ([.read (.sp .param) 8 262144 p.ring] ++ blocks (phaseWrites p 112) 0 224))

def PhaseReady (p : PhaseInput) (n pc ringReg resReg : Nat) (s : S) :=
  s.pc = pc ∧ s.regs ringReg = some p.ring ∧ s.regs resReg = some p.res ∧
  ∀ i < n, s.regs (xr i) = some (p.phase i 4)

private theorem smallStores {e : E} {p : PhaseInput} (s : S) (tail : Code)
    (hpc : s.pc = 857) (_hr : s.regs 8 = some p.res) (hx : computed p 64 4 s) :
    Cert e (boundary (PhaseReady p 64 990 793 795)) s (smallStore ++ tail)
      ([.read (.sp .param) 8 262144 p.ring,.read (.sp .param) 8 262168 p.res] ++
      blocks (phaseWrites p 64) 0 128) := by
  rw [smallStore,List.append_assoc]
  refine Cert.load rfl (Cert.alu _ rfl rfl rfl (Cert.load rfl
    (Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl ?_))))
  refine storeAll (n := 64) 795 796 _ rfl rfl ?_ tail ?_
  · intro i hi
    have hq : qr i ≤ 356 := by unfold qr; omega
    have hv : xr i ≤ 468 := by unfold xr; omega
    simpa [TState.adv,TState.set,show qr i ≠ 792 by omega,show qr i ≠ 793 by omega,
      show qr i ≠ 794 by omega,show qr i ≠ 795 by omega,show qr i ≠ 796 by omega,
      show xr i ≠ 792 by omega,show xr i ≠ 793 by omega,show xr i ≠ 794 by omega,
      show xr i ≠ 795 by omega,show xr i ≠ 796 by omega] using hx i hi
  intro t ht ht'
  change t.pc = s.pc+5+128 at ht
  left
  unfold PhaseReady
  rw [ht']
  refine ⟨by omega,rfl,rfl,?_⟩
  intro i hi
  have hv : xr i ≤ 468 := by unfold xr; omega
  simpa [TState.adv,TState.set,show xr i ≠ 792 by omega,show xr i ≠ 793 by omega,
    show xr i ≠ 794 by omega,show xr i ≠ 795 by omega,show xr i ≠ 796 by omega] using (hx i hi).2

private theorem noisyStores {e : E} {p : PhaseInput} (s : S) (tail : Code)
    (hpc : s.pc = 1484) (hr : s.regs 8 = some p.res) (hx : computed p 112 4 s) :
    Cert e (boundary (PhaseReady p 112 1711 1373 8)) s (noisyStore ++ tail)
      ([.read (.sp .param) 8 262144 p.ring] ++ blocks (phaseWrites p 112) 0 224) := by
  rw [noisyStore,List.append_assoc]
  refine Cert.load rfl (Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl ?_))
  refine storeAll (n := 112) 8 1374 _ ?_ rfl ?_ tail ?_
  · exact hr
  · intro i hi
    have hq : qr i ≤ 695 := by unfold qr; omega
    have hv : xr i ≤ 807 := by unfold xr; omega
    simpa [TState.adv,TState.set,show qr i ≠ 1372 by omega,show qr i ≠ 1373 by omega,
      show qr i ≠ 1374 by omega,show xr i ≠ 1372 by omega,show xr i ≠ 1373 by omega,
      show xr i ≠ 1374 by omega] using hx i hi
  intro t ht ht'
  change t.pc = s.pc+3+224 at ht
  left
  unfold PhaseReady
  rw [ht']
  refine ⟨by omega,rfl,hr,?_⟩
  intro i hi
  have hv : xr i ≤ 807 := by unfold xr; omega
  simpa [TState.adv,TState.set,show xr i ≠ 1372 by omega,show xr i ≠ 1373 by omega,
    show xr i ≠ 1374 by omega] using (hx i hi).2

/-- Active small profile. Every coefficient includes all four row corrections. -/
theorem decode_small_phase (e : E) (tail : Code) (p : PhaseInput) (hc : p.Canonical 64)
    (h0 : e.initial 0 = some 32) (h1 : e.initial 1 = some 0) (h2 : e.initial 2 = some 0)
    (hb : e.code = phaseHead 4 1289 36864 74752 ++ tail) (he : e.entry = 0)
    (ok : ∀ a ∈ phaseTrace p 4 36864 74752, Access.backed e a) :
    Path e (boundary (PhaseReady p 64 990 793 795)) e.start (phaseTrace p 4 36864 74752) := by
  refine prefixCert ?_ hb he ok
  have hloop : e.code.drop 469 = smallCode ++ (smallStore ++ tail) := by
    rw [hb,phaseHead,ite_eq_left rfl,List.append_assoc,List.append_assoc]
    have len : (front 64 1289 36864 74752 ++ smallInit).length = 469 := by decide
    rw [← len,List.drop_left]
  rw [phaseHead,phaseTrace,ite_eq_left rfl,ite_eq_left rfl,List.append_assoc,List.append_assoc,List.append_assoc]
  refine frontCert _ _ _ hc h0 h1 h2 he _ _ ?_
  intro t ht hr hx
  refine Cert.alu [p.res,256] (by simp [TState.val,hr]) rfl rfl (Cert.alu [0] rfl rfl rfl ?_)
  refine smallLoop hc hloop (fun t => smallStores t tail) 3 0 rfl _ ?_ ?_ rfl rfl ?_
  · change t.pc+2 = _; omega
  · exact hr
  intro i hi
  have hq : qr i ≤ 356 := by unfold qr; omega
  have hv : xr i ≤ 468 := by unfold xr; omega
  simpa [TState.adv,TState.set,show qr i ≠ 469 by omega,show qr i ≠ 470 by omega,
    show xr i ≠ 469 by omega,show xr i ≠ 470 by omega] using hx i hi

/-- Active smallNoisy profile, including the signed wide row stride. -/
theorem decode_noisy_phase (e : E) (tail : Code) (p : PhaseInput) (hc : p.Canonical 112)
    (h0 : e.initial 0 = some 32) (h1 : e.initial 1 = some 0) (h2 : e.initial 2 = some 0)
    (hb : e.code = phaseHead 7 2652 263424 528640 ++ tail) (he : e.entry = 0)
    (ok : ∀ a ∈ phaseTrace p 7 263424 528640, Access.backed e a) :
    Path e (boundary (PhaseReady p 112 1711 1373 8)) e.start (phaseTrace p 7 263424 528640) := by
  refine prefixCert ?_ hb he ok
  have hloop : e.code.drop 807 = noisyCode ++ (noisyStore ++ tail) := by
    rw [hb,phaseHead,ite_eq_right (by decide : 7 ≠ 4),List.append_assoc,List.append_assoc]
    have len : (front 112 2652 263424 528640 ++ noisyInit).length = 807 := by decide
    rw [← len,List.drop_left]
  simp only [phaseHead,phaseTrace,show (7:Nat) ≠ 4 by decide,ite_false,List.append_assoc]
  refine frontCert _ _ _ hc h0 h1 h2 he _ _ ?_
  intro t ht hr hx
  refine Cert.alu [0] rfl rfl rfl ?_
  refine noisyLoop hc hloop (fun t => noisyStores t tail) 3 0 rfl _ ?_ ?_ rfl ?_
  · change t.pc+1 = _; omega
  · exact hr
  intro i hi
  have hq : qr i ≤ 695 := by unfold qr; omega
  have hv : xr i ≤ 807 := by unfold xr; omega
  simpa [TState.adv,TState.set,show qr i ≠ 808 by omega,show xr i ≠ 808 by omega] using hx i hi

#print axioms decode_small_phase
#print axioms decode_noisy_phase

set_option maxRecDepth 12000

/-- Only the constant coefficients of the q towers feed the bit computation.
    The static tail checker rejects access to any other initial word. -/
def PhaseInput.constantWords (p : PhaseInput) : TailCmd.Words :=
  fun r => p.phase (16*(r/113)) 4

private theorem finishDecode {e : E} {p : PhaseInput} {L pc ring res : Nat}
    {table : Int → Nat} {tr : List Access} (t : DecodeTail) (off : Int)
    (path : Path e (boundary (PhaseReady p (16*L) pc ring res)) e.start tr)
    (ht : e.code.drop pc = t.body ring res off)
    (hv : t.checked ring res (tailMarks L) = true) (nz : ∀ k, table k % B ≠ 0)
    (ok : ∀ a ∈ t.trace p.ring p.res off table p.constantWords, Access.backed e a) :
    Progress e e.start (tr ++ t.trace p.ring p.res off table p.constantWords) := by
  apply path.resume
  intro s hf hs
  obtain ⟨hpc,ha,hb,hx⟩ := hs
  refine segmentCert (t.cert off nz s (tailMarks L) p.constantWords ?_ ha hb hv)
    (by rw [hpc]; exact ht) hf ok
  intro r b hr
  unfold tailMarks at hr
  split at hr
  · rename_i h
    have hreg : xr (16*(r/113)) = r := by unfold xr; omega
    have hword := hx (16*(r/113)) (by omega)
    rw [hreg] at hword
    exact ⟨hword,by simp_all⟩
  contradiction

/-- Full active small trace, including the one-byte decision and exit.
    The decision is the validated integer dataflow on the computed phase
    and the given ring table. -/
theorem decode_small (e : E) (t : DecodeTail) (p : PhaseInput) (table : Int → Nat)
    (hc : p.Canonical 64) (nz : ∀ k, table k % B ≠ 0)
    (h0 : e.initial 0 = some 32) (h1 : e.initial 1 = some 0) (h2 : e.initial 2 = some 0)
    (hb : e.code = phaseHead 4 1289 36864 74752 ++ t.body 793 795 5120) (he : e.entry = 0)
    (hv : t.checked 793 795 (tailMarks 4) = true)
    (ok : ∀ a ∈ phaseTrace p 4 36864 74752 ++ t.trace p.ring p.res 5120 table p.constantWords,
       Access.backed e a) :
    Progress e e.start
      (phaseTrace p 4 36864 74752 ++ t.trace p.ring p.res 5120 table p.constantWords) := by
  have path := decode_small_phase e _ p hc h0 h1 h2 hb he
    (fun a ha => ok a (List.mem_append_left _ ha))
  refine finishDecode (L := 4) t 5120 path ?_ hv nz (fun a ha => ok a (List.mem_append_right _ ha))
  have len : (phaseHead 4 1289 36864 74752).length = 990 := by decide
  rw [hb,← len,List.drop_left]

/-- Full active smallNoisy trace with its own register and output layout. -/
theorem decode_noisy (e : E) (t : DecodeTail) (p : PhaseInput) (table : Int → Nat)
    (hc : p.Canonical 112) (nz : ∀ k, table k % B ≠ 0)
    (h0 : e.initial 0 = some 32) (h1 : e.initial 1 = some 0) (h2 : e.initial 2 = some 0)
    (hb : e.code = phaseHead 7 2652 263424 528640 ++ t.body 1373 8 8960) (he : e.entry = 0)
    (hv : t.checked 1373 8 (tailMarks 7) = true)
    (ok : ∀ a ∈ phaseTrace p 7 263424 528640 ++ t.trace p.ring p.res 8960 table p.constantWords,
       Access.backed e a) :
    Progress e e.start
      (phaseTrace p 7 263424 528640 ++ t.trace p.ring p.res 8960 table p.constantWords) := by
  have path := decode_noisy_phase e _ p hc h0 h1 h2 hb he
    (fun a ha => ok a (List.mem_append_left _ ha))
  refine finishDecode (L := 7) t 8960 path ?_ hv nz (fun a ha => ok a (List.mem_append_right _ ha))
  have len : (phaseHead 7 2652 263424 528640).length = 1711 := by decide
  rw [hb,← len,List.drop_left]

#print axioms decode_small
#print axioms decode_noisy
end ExpLUT
