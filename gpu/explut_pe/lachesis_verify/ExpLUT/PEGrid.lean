import ExpLUT.Machine

/-! The two small production profiles use one signed 32-bit index per lane.
The front end numbers registers in order of first use. Check consecutive
destinations, the count load, the index computation and its branch to exit. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

inductive PEPrep where
  | alu (op : AluOp) (args : List (Src Reg))
  | scalar (k addr : Nat)
  | pair (addr : Nat)
  | quad (addr : Nat)

namespace PEPrep

def width : PEPrep → Nat
  | .pair .. => 2
  | .quad .. => 4
  | _ => 1

def emit (d : Nat) : PEPrep → Guard Reg × Instr Reg
  | .alu op args => (none,.alu op d args)
  | .scalar k a => (none,.ld .weak (.sp .param) k [d] (.imm a))
  | .pair a => (none,.ld .weak (.sp .param) 4 [d,d+1] (.imm a))
  | .quad a => (none,.ld .weak (.sp .param) 1 [d,d+1,d+2,d+3] (.imm a))

def parse : Guard Reg × Instr Reg → Option PEPrep
  | (none,.alu op _ args) => some (.alu op args)
  | (none,.ld .weak (.sp .param) k [_] (.imm a)) => some (.scalar k a)
  | (none,.ld .weak (.sp .param) 4 [_,_] (.imm a)) => some (.pair a)
  | (none,.ld .weak (.sp .param) 1 [_,_,_,_] (.imm a)) => some (.quad a)
  | _ => none

def code (d : Nat) : List PEPrep → Code
  | [] => []
  | c :: cs => c.emit d :: code (d+c.width) cs

def total : AluOp → Bool
  | .mov | .add _ | .sub _ | .setp .. | .selp => true
  | _ => false

def defined (d : Nat) : Src Reg → Bool
  | .reg r => r < d
  | .imm _ => true
  | _ => false

def safe (d cr : Nat) : PEPrep → Bool
  | .alu op args => d != cr && total op && args.length == op.arity && args.all (defined d)
  | .scalar k a => decide (d = cr → k = 4 ∧ a = 524288)
  | .pair _ => decide (cr < d ∨ d+2 ≤ cr)
  | .quad _ => decide (cr < d ∨ d+4 ≤ cr)

def checked (cr base d : Nat) : List PEPrep → Bool
  | [] => d == base && decide (cr < d)
  | c :: cs => c.safe d cr && checked cr base (d+c.width) cs

/-- Each parameter element is given by its first byte address. -/
def backed (e : E) (arg : Nat → Nat) : PEPrep → Prop
  | .alu .. => True
  | .scalar k a => arg a < 2^(8*k) ∧ ∃ l, e.elems (.sp .param) k 1 a = some [l]
  | .pair a => arg a < 2^32 ∧ arg (a+4) < 2^32 ∧
      ∃ u v, e.elems (.sp .param) 4 2 a = some [u,v]
  | .quad a => arg a < 256 ∧ arg (a+1) < 256 ∧ arg (a+2) < 256 ∧ arg (a+3) < 256 ∧
      ∃ u v w z, e.elems (.sp .param) 1 4 a = some [u,v,w,z]

def record (e : E) (arg : Nat → Nat) : PEPrep → StepOut Loc
  | .alu .. => quiet
  | .scalar k a => Access.record e (.read (.sp .param) k a (arg a))
  | .pair a => Access.record e (.readPair (.sp .param) 4 a (arg a) (arg (a+4)))
  | .quad a =>
      let locs := (e.elems (.sp .param) 1 4 a).getD []
      ⟨[(locs.zip [arg a,arg (a+1),arg (a+2),arg (a+3)]).map fun (ls,v) =>
        .acc ⟨ls,.read .weak .ret (.num v)⟩],[]⟩

private def Ready (ini : Reg → Option Nat) (cr count d : Nat) (s : S) :=
  3 ≤ d ∧ (∀ r < 3, s.regs r = ini r) ∧
  (∀ r < d, ∃ v, s.regs r = some v) ∧ (cr < d → s.regs cr = some count)

private theorem extend {ini cr count d s} (h : Ready ini cr count d s)
    (v : Nat) (eq : d = cr → v = count) :
    Ready ini cr count (d+1) (s.set d v) := by
  obtain ⟨hd,hi,hs,hc⟩ := h
  refine ⟨by omega,?_,?_,?_⟩
  · intro r hr
    have hne : r ≠ d := Nat.ne_of_lt (Nat.lt_of_lt_of_le hr hd)
    simpa [TState.set,hne] using hi r hr
  · intro r hr
    by_cases he : r = d
    · exact ⟨v,by simp [TState.set,he]⟩
    simpa [TState.set,he] using hs r (by omega)
  · intro hr
    by_cases he : cr = d
    · simp [TState.set,he,eq he.symm]
    simpa [TState.set,he] using hc (by omega)

private theorem values {ini cr count d s} (h : Ready ini cr count d s)
    (e : E) (args : List (Src Reg)) (ok : args.all (defined d) = true) :
    ∃ xs, args.mapM (s.val e) = some xs := by
  induction args with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨tail,ht⟩ := ih ok.2
    have one : ∃ v, s.val e x = some v := by
      cases x with
      | reg r => exact h.2.2.1 r (of_decide_eq_true ok.1)
      | imm n => exact ⟨n,rfl⟩
      | _ => simp [defined] at ok
    obtain ⟨v,hv⟩ := one
    exact ⟨v::tail,by simp [ht,hv]⟩

private theorem one {ini cr d s} {e : E} {arg : Nat → Nat} {c : PEPrep}
    (h : Ready ini cr (arg 524288) d s) (hf : s.fault = false)
    (pc : e.code[s.pc]? = some (c.emit d))
    (ok : c.safe d cr = true) (hb : c.backed e arg) :
    ∃ t, Valid e s (c.record e arg) t ∧ t.fault = false ∧ t.pc = s.pc+1 ∧
      Ready ini cr (arg 524288) (d+c.width) t := by
  unfold Valid
  rw [pc]
  cases c with
  | alu op args =>
    simp only [safe,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
    obtain ⟨⟨⟨hne,tot⟩,arity⟩,known⟩ := ok
    obtain ⟨xs,vals⟩ := values h e args known
    have spec : op.unspec xs = none := by cases op <;> first | rfl | simp [total] at tot
    refine ⟨(s.set d (op.apply xs)).adv,?_,hf,rfl,extend h _ (fun he => (hne he).elim)⟩
    refine ⟨op.apply xs,?_⟩
    simp [step,hf,Guard.eval,Instr.step,vals,arity,AluOp.gives,spec,record,quiet]
  | scalar k a =>
    obtain ⟨hx,l,he⟩ := hb
    have eq (hd : d = cr) : arg a = arg 524288 := congrArg arg ((of_decide_eq_true ok) hd).2
    refine ⟨(s.set d (arg a)).adv,?_,hf,rfl,extend h _ eq⟩
    refine ⟨[(.num (arg a),arg a)],?_⟩
    simp [step,hf,Guard.eval,Instr.step,loadStep,TState.val,he,Loaded,Nat.mod_eq_of_lt hx,
      record,Access.record,locations]
  | pair a =>
    obtain ⟨hx,hy,u,v,he⟩ := hb
    change arg a < 4294967296 at hx
    change arg (a+4) < 4294967296 at hy
    simp only [safe,decide_eq_true_eq] at ok
    refine ⟨((s.set d (arg a)).set (d+1) (arg (a+4))).adv,?_,hf,rfl,
      extend (extend h _ (by omega)) _ (by omega)⟩
    refine ⟨[(.num (arg a),arg a),(.num (arg (a+4)),arg (a+4))],?_⟩
    simp [step,hf,Guard.eval,Instr.step,loadStep,TState.val,he,Loaded,
      Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,record,Access.record,pairLocations]
  | quad a =>
    obtain ⟨hx,hy,hz,ht,u,v,w,z,he⟩ := hb
    simp only [safe,decide_eq_true_eq] at ok
    refine ⟨((((s.set d (arg a)).set (d+1) (arg (a+1))).set (d+2) (arg (a+2))).set
      (d+3) (arg (a+3))).adv,?_,hf,rfl,
      extend (extend (extend (extend h _ (by omega)) _ (by omega)) _ (by omega)) _ (by omega)⟩
    refine ⟨[(.num (arg a),arg a),(.num (arg (a+1)),arg (a+1)),
        (.num (arg (a+2)),arg (a+2)),(.num (arg (a+3)),arg (a+3))],?_⟩
    simp [step,hf,Guard.eval,Instr.step,loadStep,TState.val,he,Loaded,
      Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hz,Nat.mod_eq_of_lt ht,record]

private theorem run {ini cr base d s} {e : E} {arg : Nat → Nat} (cs : List PEPrep)
    (h : Ready ini cr (arg 524288) d s) (hf : s.fault = false)
    (tail : Code) (pc : e.code.drop s.pc = code d cs ++ tail)
    (ok : checked cr base d cs = true) (hb : ∀ c ∈ cs, c.backed e arg) :
    ∃ t, Run e s (cs.map (record e arg)) t ∧ t.fault = false ∧
      t.pc = s.pc + cs.length ∧ e.code.drop t.pc = tail ∧
      Ready ini cr (arg 524288) base t ∧ cr < base := by
  induction cs generalizing d s with
  | nil =>
    simp only [checked,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    exact ⟨s,rfl,hf,rfl,pc,ok.1 ▸ h,ok.1 ▸ ok.2⟩
  | cons c cs ih =>
    simp only [checked,Bool.and_eq_true] at ok
    obtain ⟨t,v,ft,pt,rt⟩ := one h hf (c := c) (by simpa [code] using congrArg List.head? pc)
      ok.1 (hb c List.mem_cons_self)
    obtain ⟨u,run,fu,pu,drop,ru,lt⟩ := ih rt ft (by rw [pt,← List.drop_drop,pc,code]; rfl)
      ok.2 (fun z hz => hb z (List.mem_cons_of_mem _ hz))
    refine ⟨u,⟨t,v,run⟩,fu,?_,drop,ru,lt⟩
    simp only [List.length_cons]
    omega

end PEPrep

structure PEGrid where
  prep : List PEPrep
  countReg : Nat
  base : Nat
  splitMul : Bool
  exitPC : Nat

namespace PEGrid

def indexReg (g : PEGrid) := g.base + (if g.splitMul then 4 else 3)
def activePC (g : PEGrid) := g.prep.length + (if g.splitMul then 7 else 6)

def test (idx cr exitPC : Nat) : Code := [
  (none,.alu (.setp .ge 32 true) (idx+1) [.reg idx,.reg cr]),
  (some (idx+1,true),.bra exitPC)]

def guardCode (g : PEGrid) : Code :=
  let d := g.base
  [(none,.alu .mov d [.reg 0]),(none,.alu .mov (d+1) [.reg 1])] ++
  (if g.splitMul then [
    (none,.alu (.mulLo 32) (d+2) [.reg (d+1),.reg d]),
    (none,.alu .mov (d+3) [.reg 2]),
    (none,.alu (.add 32) (d+4) [.reg (d+2),.reg (d+3)])]
   else [
    (none,.alu .mov (d+2) [.reg 2]),
    (none,.alu (.madLo 32) (d+3) [.reg (d+1),.reg d,.reg (d+2)])]) ++
  test g.indexReg g.countReg g.exitPC

def code (g : PEGrid) := PEPrep.code 3 g.prep ++ g.guardCode

def valid (g : PEGrid) := 3 ≤ g.countReg && PEPrep.checked g.countReg g.base 3 g.prep

/-- Find the first branch, then reconstruct all instructions including the
    last six or seven instructions of the index computation and guard. -/
def extract (body : Code) : Option PEGrid := do
  let head := (body.take 40).takeWhile fun line => match line.2 with
    | .bra .. => false
    | _ => true
  let some (_, .bra exitPC) := body[head.length]? | none
  let (_, .alu (.setp .ge 32 true) _ [.reg idx,.reg cr]) :: (_, .alu op _ _) :: _ :=
    head.reverse | none
  let splitMul := match op with
    | .add 32 => true
    | _ => false
  let prep ← (head.take (head.length - (if splitMul then 6 else 5))).mapM PEPrep.parse
  return ⟨prep,cr,idx - (if splitMul then 4 else 3),splitMul,exitPC⟩

def cut (g : PEGrid) (i n : Nat) : S → Prop :=
  if i < n then boundary (fun s => s.pc = g.activePC ∧ s.regs g.indexReg = some i)
  else fun _ => False

private theorem testCert {g : PEGrid} {i n : Nat} {e : E} {s : S} {tail : Code}
    (hi : i < 2^31) (hn : n < 2^31)
    (pc : s.pc+2 = g.activePC) (idx : s.regs g.indexReg = some i)
    (count : s.regs g.countReg = some n) (exit : e.code[g.exitPC]? = some (none,.exit)) :
    Cert e (g.cut i n) s (test g.indexReg g.countReg g.exitPC ++ tail) [] := by
  have cmp : AluOp.apply (.setp .ge 32 true) [i,n] = if i < n then 0 else 1 := by
    simp [AluOp.apply,Cmp.on,Cmp.test,toInt]
    split_ifs <;> omega
  refine Cert.alu [i,n] (by simp [TState.val,idx,count]) rfl rfl ?_
  rw [cmp]
  by_cases act : i < n
  · rw [ite_eq_left act,cut,ite_eq_left act]
    refine Cert.skip ?_ (Cert.reached (.inl ⟨pc,?_⟩))
    · simp [TState.adv,TState.set]
    · simp [TState.adv,TState.set,idx]
  rw [ite_eq_right act,cut,ite_eq_right act]
  exact Cert.early rfl (by simp [TState.adv,TState.set]) exit

private theorem guardCert {g : PEGrid} {c dim t n : Nat} {e : E} {s : S} {tail : Code}
    (hi : c*dim+t < 2^31) (hn : n < 2^31)
    (pc : s.pc = g.prep.length) (h0 : s.regs 0 = some dim) (h1 : s.regs 1 = some c)
    (h2 : s.regs 2 = some t) (count : s.regs g.countReg = some n)
    (base : 3 ≤ g.base) (cr : g.countReg < g.base)
    (exit : e.code[g.exitPC]? = some (none,.exit)) :
    Cert e (g.cut (c*dim+t) n) s (g.guardCode ++ tail) [] := by
  have mul : AluOp.apply (.mulLo 32) [c,dim] = c*dim := Nat.mod_eq_of_lt (by omega)
  have mad : AluOp.apply (.madLo 32) [c,dim,t] = c*dim+t := Nat.mod_eq_of_lt (by omega)
  have add : AluOp.apply (.add 32) [c*dim,t] = c*dim+t := Nat.mod_eq_of_lt (by omega)
  have h1' : g.base ≠ 1 := by omega
  have h2' : g.base ≠ 2 := by omega
  have h3' : g.base+1 ≠ 2 := by omega
  have h4' : g.base ≠ 0 := by omega
  have ne0 : g.countReg ≠ g.base := by omega
  have ne1 : g.countReg ≠ g.base+1 := by omega
  have ne2 : g.countReg ≠ g.base+2 := by omega
  have ne3 : g.countReg ≠ g.base+3 := by omega
  have ne4 : g.countReg ≠ g.base+4 := by omega
  rw [guardCode]
  refine Cert.alu [dim] (by simp [TState.val,h0]) rfl rfl ?_
  refine Cert.alu [c] (by simp [TState.val,TState.adv,TState.set,Ne.symm h1',h1]) rfl rfl ?_
  cases hs : g.splitMul with
  | false =>
    refine Cert.alu [t] (by simp [TState.val,TState.adv,TState.set,Ne.symm h2',Ne.symm h3',h2])
      rfl rfl ?_
    refine Cert.alu [c,dim,t] (by simp [TState.val,TState.adv,TState.set,AluOp.apply]) rfl rfl ?_
    refine testCert hi hn ?_ ?_ ?_ exit
    · simp [TState.adv,TState.set,pc,activePC,hs]
    · simp [TState.adv,TState.set,indexReg,hs,mad]
    · simp [TState.adv,TState.set,ne0,ne1,ne2,ne3,count]
  | true =>
    refine Cert.alu [c,dim] (by simp [TState.val,TState.adv,TState.set,AluOp.apply]) rfl rfl ?_
    refine Cert.alu [t] (by simp [TState.val,TState.adv,TState.set,Ne.symm h2',Ne.symm h3',
      h4',h2]) rfl rfl ?_
    refine Cert.alu [c*dim,t] ?_ rfl rfl ?_
    · simp [TState.val,TState.adv,TState.set,mul]
      rfl
    refine testCert hi hn ?_ ?_ ?_ exit
    · simp [TState.adv,TState.set,pc,activePC,hs]
    · simp [TState.adv,TState.set,indexReg,hs,add]
    · simp [TState.adv,TState.set,ne0,ne1,ne2,ne3,ne4,count]

end PEGrid

def checkPEGrid [DecidableEq (Instr Reg)] (d : KDecoded) : Bool :=
  match PEGrid.extract d.body with
  | none => false
  | some g => d.sregs == [.ntid .x,.ctaid .x,.tid .x] && g.valid &&
      decide (d.body.take g.code.length = g.code) &&
      decide (d.body[g.exitPC]? = some (none,.exit))

/-- Every pre-guard record is either silent or a parameter read. On an
    active lane, the path ends at the first body instruction with the exact
    linear index. Otherwise the forced guard path includes the exit. -/
theorem pe_grid (g : PEGrid) (e : E) (arg : Nat → Nat) (dim c t : Nat)
    (hi : c*dim+t < 2^31) (hn : arg 524288 < 2^31)
    (h0 : e.initial 0 = some dim) (h1 : e.initial 1 = some c)
    (h2 : e.initial 2 = some t) (he : e.entry = 0)
    (hb : e.code.take g.code.length = g.code)
    (exit : e.code[g.exitPC]? = some (none,.exit))
    (valid : g.valid = true) (back : ∀ cmd ∈ g.prep, cmd.backed e arg) :
    ∃ s, Run e e.start (g.prep.map (PEPrep.record e arg)) s ∧
      Path e (g.cut (c*dim+t) (arg 524288)) s [] := by
  simp only [PEGrid.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have init : PEPrep.Ready e.initial g.countReg (arg 524288) 3 e.start := by
    refine ⟨by decide,fun _ _ => rfl,?_,by omega⟩
    intro r hr
    change (r : Nat) < 3 at hr
    have cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases cases with rfl|rfl|rfl
    · exact ⟨dim,h0⟩
    · exact ⟨c,h1⟩
    · exact ⟨t,h2⟩
  let suffix := e.code.drop g.code.length
  have pc : e.code.drop e.start.pc = PEPrep.code 3 g.prep ++ (g.guardCode ++ suffix) := by
    rw [show e.start.pc = 0 from he,List.drop_zero,← List.append_assoc]
    change e.code = g.code ++ suffix
    exact (List.take_append_drop g.code.length e.code).symm.trans
      (congrArg (fun cs => cs ++ suffix) hb)
  obtain ⟨s,run,hf,ps,drop,ready,cr⟩ := PEPrep.run g.prep init rfl _ pc valid.2 back
  have hpc : s.pc = g.prep.length := by simpa [Env.start,he] using ps
  have regs := ready.2.1
  exact ⟨s,run,segmentCert (PEGrid.guardCert hi hn hpc
    ((regs 0 (by decide)).trans h0) ((regs 1 (by decide)).trans h1)
    ((regs 2 (by decide)).trans h2) (ready.2.2.2 cr) ready.1 cr exit)
    drop hf (by simp)⟩

/-- Instantiate the checker directly in the production launch geometry.
    The count bound keeps n+31 in signed range in the host launch code. -/
theorem pe_grid_launch [DecidableEq (Instr Reg)] (d : KDecoded) (l : KLaunch)
    (g : PEGrid) (arg : Nat → Nat)
    (parsed : PEGrid.extract d.body = some g) (checked : checkPEGrid d = true)
    (block : l.block = (32,1,1)) (grid : l.grid = ((arg 524288+31)/32,1,1))
    (hn : arg 524288+31 < 2^31) (i : Nat) (hi : i < l.grid.1*l.block.1)
    (back : ∀ cmd ∈ g.prep, cmd.backed (l.env d (i/32) (i%32)) arg) :
    let e := l.env d (i/32) (i%32)
    ∃ s, Run e e.start (g.prep.map (PEPrep.record e arg)) s ∧
      Path e (g.cut i (arg 524288)) s [] := by
  simp only [checkPEGrid,parsed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at checked
  obtain ⟨⟨⟨sregs,valid⟩,body⟩,exit⟩ := checked
  rw [block] at hi
  change i < l.grid.1*32 at hi
  have hc : i/32 < l.grid.1 := by omega
  have bound : i < 2^31 := by
    rw [grid] at hi
    change i < (arg 524288+31)/32*32 at hi
    omega
  have h := pe_grid g (l.env d (i/32) (i%32)) arg 32 (i/32) (i%32)
    (by omega) (by omega) (by simp [KLaunch.env,threadEnv,sregs,sregOf,coord,block])
    (by simp [KLaunch.env,threadEnv,sregs,sregOf,coord,pos,KLaunch.clusters,Nat.mod_eq_of_lt hc])
    (by simp [KLaunch.env,threadEnv,sregs,sregOf,coord,pos,block]) rfl body exit valid back
  rw [show i/32*32+i%32 = i by omega] at h
  exact h

private theorem grid_append {e : E} {s t u : S} {xs ys : List (StepOut Loc)}
    (x : Run e s xs t) (y : Run e t ys u) : Run e s (xs ++ ys) u := by
  induction xs generalizing s with
  | nil => cases (show t = s from x); exact y
  | cons a xs ih =>
    obtain ⟨v,hv,hx⟩ := x
    exact ⟨v,hv,ih hx⟩

/-- For a padded lane the only records after the prologue are silent
    steps and exit. There is no access to the job's global buffers. -/
theorem pe_grid_padding [DecidableEq (Instr Reg)] (d : KDecoded) (l : KLaunch)
    (g : PEGrid) (arg : Nat → Nat)
    (parsed : PEGrid.extract d.body = some g) (checked : checkPEGrid d = true)
    (block : l.block = (32,1,1)) (grid : l.grid = ((arg 524288+31)/32,1,1))
    (hn : arg 524288+31 < 2^31) (i : Nat) (hi : i < l.grid.1*l.block.1)
    (inactive : arg 524288 ≤ i)
    (back : ∀ cmd ∈ g.prep, cmd.backed (l.env d (i/32) (i%32)) arg) :
    let e := l.env d (i/32) (i%32)
    ∃ s t rs, Run e e.start (g.prep.map (PEPrep.record e arg) ++ rs) t ∧
      Progress e s [] ∧ Run e s rs t ∧ t.pc = e.code.length ∧ t.fault = false := by
  obtain ⟨s,run,path⟩ := pe_grid_launch d l g arg parsed checked block grid hn i hi back
  rw [PEGrid.cut,ite_eq_right (Nat.not_lt.mpr inactive)] at path
  obtain ⟨rs,t,final,pc,ok,_⟩ := Progress.run path
  exact ⟨s,t,rs,grid_append run final,path,final,pc,ok⟩

#print axioms pe_grid
#print axioms pe_grid_launch
#print axioms pe_grid_padding
end ExpLUT
