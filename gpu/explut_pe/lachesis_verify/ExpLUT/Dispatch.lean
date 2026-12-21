import ExpLUT.Arithmetic

namespace ExpLUT
open Lachesis Lachesis.Front

/-- Prefix shared by the small and smallNoisy peDecode kernels in the
    production translation unit. The offsets are for the two message fields. -/
def decodeHead (exitPC : Nat) (ctOffset pkOffset : Int) : Code := [
  (none,.ld .weak (.sp .param) 4 [3] (.imm 524288)),
  (none,.ld .weak (.sp .param) 8 [4] (.imm 262168)),
  (none,.ld .weak (.sp .param) 8 [5] (.imm 262160)),
  (none,.ld .weak (.sp .param) 8 [6] (.imm 262152)),
  (none,.ld .weak (.sp .param) 8 [7] (.imm 262144)),
  (none,.alu .mov 8 [.reg 4]),
  (none,.alu .mov 9 [.reg 0]),
  (none,.alu .mov 10 [.reg 1]),
  (none,.alu .mov 11 [.reg 2]),
  (none,.alu (.madLo 32) 12 [.reg 10,.reg 9,.reg 11]),
  (none,.alu (.setp .ge 32 true) 13 [.reg 12,.reg 3]),
  (some (13,true),.bra exitPC),
  (none,.alu .mov 14 [.reg 5]),
  (none,.alu .mov 15 [.reg 6]),
  (none,.alu .mov 16 [.reg 7]),
  (none,.ld .weak (.sp .global) 8 [17] (.disp 16 64 0)),
  (none,.ld .weak (.sp .global) 8 [18] (.disp 14 64 ctOffset)),
  (none,.ld .weak (.sp .global) 8 [19] (.disp 15 64 pkOffset)),
  (none,.alu (.add 64) 20 [.reg 18,.reg 17]),
  (none,.alu (.sub 64) 21 [.reg 20,.reg 19]),
  (none,.alu (.setp .lt 64 false) 22 [.reg 21,.reg 17]),
  (none,.alu .selp 23 [.imm 0,.reg 17,.reg 22]),
  (none,.alu (.sub 64) 24 [.reg 21,.reg 23])]

def decodeArgs (res ct pk ring : Nat) : List Access := [
  .read (.sp .param) 4 524288 1, .read (.sp .param) 8 262168 res,
  .read (.sp .param) 8 262160 ct, .read (.sp .param) 8 262152 pk,
  .read (.sp .param) 8 262144 ring]

def decodeReads (ctOffset pkOffset : Int) (res ct pk ring q y z : Nat) :=
  decodeArgs res ct pk ring ++ [.read (.sp .global) 8 (address ring 0) q,
    .read (.sp .global) 8 (address ct ctOffset) y,
    .read (.sp .global) 8 (address pk pkOffset) z]

/-- launch(1, peDecode) runs a single CTA of width 32. Every other thread
    exits with no global access. -/
theorem decode_inactive (e : E) (tail : Code) (exitPC : Nat) (ctOffset pkOffset : Int)
    (res ct pk ring t : Nat) (ht : 0 < t) (ht' : t < 32)
    (h0 : e.initial 0 = some 32) (h1 : e.initial 1 = some 0) (h2 : e.initial 2 = some t)
    (hb : e.code = decodeHead exitPC ctOffset pkOffset ++ tail) (he : e.entry = 0)
    (hx : e.code[exitPC]? = some (none,.exit))
    (ok : ∀ a ∈ decodeArgs res ct pk ring, Access.backed e a) :
    Progress e e.start (decodeArgs res ct pk ring) := by
  refine prefixCert ?_ hb he ok
  repeat first | refine Cert.alu _ rfl rfl rfl ?_ | refine Cert.load rfl ?_
  refine Cert.alu [32] ?_ rfl rfl (Cert.alu [0] ?_ rfl rfl (Cert.alu [t] ?_ rfl rfl ?_))
  · simp [Env.start, TState.set, TState.adv, TState.val, h0]
  · simp [Env.start, TState.set, TState.adv, TState.val, h1]
  · simp [Env.start, TState.set, TState.adv, TState.val, h2]
  refine Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl (Cert.early rfl ?_ hx))
  have h : AluOp.apply (.setp .ge 32 true) [AluOp.apply (.madLo 32) [0,32,t],1] = 1 := by
    simp [AluOp.apply, Cmp.on, Cmp.test, toInt]
    split_ifs <;> omega
  exact congrArg some h

/-- The active thread computes (ct.message - pk.message[1]) for tower and
    coefficient zero in register 24. Subsequent row subtraction and decoding
    still require a proof for the tail. -/
theorem decode_active (e : E) (tail : Code) (exitPC : Nat) (ctOffset pkOffset : Int)
    (res ct pk ring q y z : Nat) (hy : y < q) (hz : z < q) (hq : 2*q < B)
    (h0 : e.initial 0 = some 32) (h1 : e.initial 1 = some 0) (h2 : e.initial 2 = some 0)
    (hb : e.code = decodeHead exitPC ctOffset pkOffset ++ tail) (he : e.entry = 0)
    (ok : ∀ a ∈ decodeReads ctOffset pkOffset res ct pk ring q y z, Access.backed e a) :
    Path e (fun s => s.pc = 23 ∧ s.regs 24 = some ((y+q-z)%q))
      e.start (decodeReads ctOffset pkOffset res ct pk ring q y z) := by
  refine prefixCert ?_ hb he ok
  repeat first | refine Cert.alu _ rfl rfl rfl ?_ | refine Cert.load rfl ?_
  refine Cert.alu [32] ?_ rfl rfl (Cert.alu [0] ?_ rfl rfl (Cert.alu [0] ?_ rfl rfl ?_))
  · simp [Env.start, TState.set, TState.adv, TState.val, h0]
  · simp [Env.start, TState.set, TState.adv, TState.val, h1]
  · simp [Env.start, TState.set, TState.adv, TState.val, h2]
  refine Cert.alu _ rfl rfl rfl (Cert.alu _ rfl rfl rfl (Cert.skip rfl ?_))
  repeat first | refine Cert.alu _ rfl rfl rfl ?_ | refine Cert.load rfl ?_
  refine Cert.reached ⟨?_, congrArg some (diff_eq hy hz hq)⟩
  change e.entry + 23 = 23
  rw [he]

#print axioms decode_inactive
#print axioms decode_active
end ExpLUT

namespace ExpLUT
open Lachesis Lachesis.Front

/-- Straight-line dataflow of peDecode after the phase stores. Only table
    loads and total word instructions are accepted. A remainder's divisor
    must come directly from a nonzero table load. -/
inductive TailCmd where
  | load (dest : Nat) (off : Int)
  | alu (dest : Nat) (op : AluOp) (args : List (Src Reg))

namespace TailCmd

def dest : TailCmd → Nat
  | .load d _ | .alu d .. => d

def emit (ring : Nat) : TailCmd → Guard Reg × Instr Reg
  | .load d off => (none,.ld .weak (.sp .global) 8 [d] (.disp ring 64 off))
  | .alu d op args => (none,.alu op d args)

def extract : Guard Reg × Instr Reg → Option TailCmd
  | (none,.ld .weak (.sp .global) 8 [d] (.disp _ 64 off)) => some (.load d off)
  | (none,.alu op d args) => some (.alu d op args)
  | _ => none

abbrev Marks := Nat → Option Bool
abbrev Words := Nat → Nat

def known (m : Marks) : Src Reg → Bool
  | .reg r => (m r).isSome
  | .imm _ => true
  | _ => false

def read (w : Words) : Src Reg → Nat
  | .reg r => w r
  | .imm n => n
  | _ => 0

def total (m : Marks) (args : List (Src Reg)) : AluOp → Bool
  | .add _ | .sub _ | .mulLo _ | .mulHi .. | .shl _ | .shr .. | .setp .. | .selp |
    .xor _ | .and _ | .or _ | .mov => true
  | .rem 64 false => match args with
    | [_,.reg r] => m r == some true
    | _ => false
  | _ => false

def safe (m : Marks) : TailCmd → Bool
  | .load .. => true
  | .alu _ op args => args.all (known m) && args.length == op.arity && total m args op

def tag : TailCmd → Bool
  | .load .. => true
  | .alu .. => false

def advance (m : Marks) (c : TailCmd) : Marks :=
  fun r => if r = c.dest then some c.tag else m r

def value (table : Int → Nat) (w : Words) : TailCmd → Nat
  | .load _ off => table off
  | .alu _ op args => op.apply (args.map (read w))

def update (table : Int → Nat) (w : Words) (c : TailCmd) : Words :=
  fun r => if r = c.dest then c.value table w else w r

def access (ring : Nat) (table : Int → Nat) : TailCmd → List Access
  | .load _ off => [.read (.sp .global) 8 (address ring off) (table off)]
  | .alu .. => []

def Agree (m : Marks) (w : Words) (s : S) :=
  ∀ r b, m r = some b → s.regs r = some (w r) ∧ (b = true → w r % B ≠ 0)

private theorem agreeRead {m : Marks} {w : Words} {s : S} (e : E)
    (h : Agree m w s) (args : List (Src Reg)) (ok : args.all (known m) = true) :
    args.mapM (s.val e) = some (args.map (read w)) := by
  induction args with
  | nil => rfl
  | cons a args ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have hr : s.val e a = some (read w a) := by
      cases a with
      | reg r =>
        cases hm : m r with
        | none => simp [known,hm] at ok
        | some b => exact (h _ _ hm).1
      | imm => rfl
      | _ => simp [known] at ok
    simp [hr,ih ok.2]

private theorem determinate {m : Marks} {w : Words} {s : S}
    (h : Agree m w s) (op : AluOp) (args : List (Src Reg)) (ok : total m args op = true) :
    op.unspec (args.map (read w)) = none := by
  cases op <;> try rfl
  all_goals try simp [total] at ok
  rename_i n b
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp at ok
  rename_i eqn _ _ _
  cases eqn
  simp [AluOp.unspec,read]
  exact (h _ _ ok).2 rfl

private theorem next {m : Marks} {w : Words} {s : S}
    (h : Agree m w s) (table : Int → Nat) (c : TailCmd)
    (nz : c.tag = true → c.value table w % B ≠ 0) :
    Agree (advance m c) (update table w c) (s.set c.dest (c.value table w)).adv := by
  intro r b hr
  by_cases he : r = c.dest
  · simp [he,advance] at hr
    subst b
    simp [he,TState.adv,TState.set,update]
    exact nz
  simpa [he,TState.adv,TState.set,update] using h r b (by simpa [advance,he] using hr)

def valid (ring res bit : Nat) (m : Marks) : List TailCmd → Bool
  | [] => (m bit).isSome
  | c :: cs => c.dest != ring && c.dest != res && c.safe m &&
      valid ring res bit (advance m c) cs

def ending (res dest bit : Nat) (off : Int) : Code :=
  [(none,.alu .selp dest [.imm 1,.imm 0,.reg bit]),
   (none,.st .weak (.sp .global) 1 (.disp res 64 off) [.reg dest]),
   (none,.exit),(none,.exit)]

def bitValue (x : Nat) := if x = 0 then 0 else 1

private theorem run {e : E} {ring res dest bit a b : Nat} {table : Int → Nat}
    (off : Int) (hne : dest ≠ res)
    (nz : ∀ off, table off % B ≠ 0)
    (cs : List TailCmd) (s : S) (m : Marks) (w : Words)
    (h : Agree m w s) (ha : s.regs ring = some a) (hb : s.regs res = some b)
    (hv : valid ring res bit m cs = true) :
    Cert e (fun _ => False) s (cs.map (emit ring) ++ ending res dest bit off)
      (cs.flatMap (access a table) ++ [.write8 (address b off)
        (bitValue ((cs.foldl (update table) w) bit))]) := by
  induction cs generalizing s m w with
  | nil =>
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hv
    refine Cert.alu [1,0,w bit] (by simp [TState.val,(h _ _ hv).1]) rfl rfl ?_
    have hbit : AluOp.apply .selp [1,0,w bit] % 2^8 = bitValue (w bit) := by
      simp [AluOp.apply,bitValue]
      split <;> decide
    simp only [List.flatMap_nil,List.nil_append,List.foldl_nil,← hbit]
    refine Cert.store8 _ ?_ (by simp [TState.adv,TState.set,TState.val]) (Cert.stop rfl)
    simp [TState.val,TState.adv,TState.set,Ne.symm hne,hb,address]
  | cons c cs ih =>
    simp only [valid,Bool.and_eq_true,bne_iff_ne] at hv
    obtain ⟨⟨⟨hr,hs⟩,ok⟩,hv⟩ := hv
    have cont := ih (s.set c.dest (c.value table w)).adv (advance m c) (update table w c)
      (next h table c (by cases c <;> simp [tag,value]; exact nz _))
      (by simp [TState.adv,TState.set,Ne.symm hr,ha])
      (by simp [TState.adv,TState.set,Ne.symm hs,hb]) hv
    simp only [List.map_cons,List.cons_append,List.flatMap_cons,List.append_assoc,List.foldl_cons]
    cases c with
    | load d k => exact Cert.load (by simp [TState.val,ha,address]) cont
    | alu d op args =>
      simp only [safe,Bool.and_eq_true,beq_iff_eq] at ok
      exact Cert.alu _ (agreeRead e h args ok.1.1) ok.1.2 (determinate h op args ok.2) cont

end TailCmd

structure DecodeTail where
  commands : List TailCmd
  dest : Nat
  bit : Nat

namespace DecodeTail
open TailCmd

def body (t : DecodeTail) (ring res : Nat) (off : Int) :=
  t.commands.map (emit ring) ++ ending res t.dest t.bit off

def checked (t : DecodeTail) (ring res : Nat) (m : Marks) :=
  t.dest != res && valid ring res t.bit m t.commands

def trace (t : DecodeTail) (a b : Nat) (off : Int) (table : Int → Nat) (w : Words) :=
  t.commands.flatMap (access a table) ++ [.write8 (address b off)
    (bitValue ((t.commands.foldl (update table) w) t.bit))]

def extract? (code : Code) : Option DecodeTail := do
  let (none,.alu .selp dest [.imm 1,.imm 0,.reg bit]) :: _ ← pure (code.drop (code.length-4))
    | none
  return ⟨← (code.take (code.length-4)).mapM TailCmd.extract,dest,bit⟩

end DecodeTail
open TailCmd

theorem DecodeTail.cert {e : E} {ring res a b : Nat} {table : Int → Nat}
    (t : DecodeTail) (off : Int) (nz : ∀ k, table k % B ≠ 0)
    (s : S) (m : Marks) (w : Words) (h : Agree m w s)
    (ha : s.regs ring = some a) (hb : s.regs res = some b) (hv : t.checked ring res m = true) :
    Cert e (fun _ => False) s (t.body ring res off) (t.trace a b off table w) := by
  simp only [checked,Bool.and_eq_true,bne_iff_ne] at hv
  exact TailCmd.run off hv.1 nz _ s m w h ha hb hv.2

#print axioms DecodeTail.cert
end ExpLUT

namespace ExpLUT
open Lachesis Lachesis.Front

def tailMarks (L : Nat) : TailCmd.Marks :=
  fun r => if r%113 = 24 ∧ r/113 < L then some false else none

/-- Parse and re-emit every instruction before accepting a suffix. -/
def checkDecodeTail [DecidableEq (Instr Reg)] (L : Nat) (code : Code) : Bool :=
  match DecodeTail.extract? code with
  | none => false
  | some t =>
    let (ring,res,off) := if L = 4 then (793,795,(5120 : Int)) else (1373,8,8960)
    decide (t.body ring res off = code) && t.checked ring res (tailMarks L)

end ExpLUT
