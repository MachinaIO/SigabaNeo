import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetGuard
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReadWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCandidate

/-!
# The two guarded loads of a one- or two-word proposal

A short lane keeps the two zeros. Both loads use the same coefficient
index. The second load uses the following row only for a wide bucket.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Read
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

open Geometric
open LiftFix (lo hi Yields)
open Distance (Trace)
open Distance.Trace (block enter push)
open Entry (Params Id machine coeff lane)

variable {base w e k l : ℕ} {q : Trial.Params} {d : LoopState}
  {p : Params} {t : Id p} {s : Thread} {R : WriteSet} {M N : Mem}

open RadixTrace (words)
open StreamGuard (step_fit half)

variable {j c : ℕ} {f : Compiled.Tape} {x : Word64}

def gate (k l : ℕ) (q : Trial.Params) : LiftFix.Words :=
  [(142,k),(251,l*q.step),(239,q.step)]

def checked (j n : ℕ) (q : Trial.Params) : LiftFix.Words :=
  [(269,0),(270,j),(272,if n < j+q.step then 1 else 0)]

private theorem check (hj : k+l*q.step+q.step < 2^32) (hn : columnWords base w < 2^32) :
    Yields (((kernel base w).body.drop 313).take 4) (gate k l q)
      (checked (k+l*q.step) (columnWords base w) q) := by
  have e : (AluOp.add 32).apply [k,l*q.step] = k+l*q.step :=
    Nat.mod_eq_of_lt (by omega)
  have a : (AluOp.add 32).apply [(AluOp.add 32).apply [k,l*q.step],q.step] = k+l*q.step+q.step := by
    rw [e]
    exact Nat.mod_eq_of_lt hj
  refine ⟨_,rfl,rfl,congrArg some e,?_ ,trivial⟩
  exact congrArg some (by rw [a]; exact StreamGuard.flag hj hn)

def row (t : Id p) (f : Compiled.Tape) (j : ℕ) : Word64 :=
  words p.base p.width f (coeff t) j

def first (t : Id p) (d : LoopState) (q : Trial.Params) (k j : ℕ) (x : Word64) (b : ℕ) :=
  (269,u x.val)::(270,u j)::(272,u b)::Context.ballot t d q k

def initial (t : Id p) (d : LoopState) (q : Trial.Params) (k : ℕ) (r : Trial.Prefix) :=
  push (Candidate.loaded r) (Context.ballot t d q k)

theorem address (coins c : ℕ) (hj : j < 2^22) :
    u coins + shl64 (low32 (shl32 (u j) (UInt64.ofNat 10)) + u c) (UInt64.ofNat 3) =
      addPtr coins (8*(j*1024+c)) := by
  rw [shiftWord hj,low32_ofNat (by omega),← UInt64.ofNat_add,scaleWord]
  rfl

theorem offset (hj : j+2 < 2^22) (a : ℕ) (ha : a ≤ 2) :
    low32 (shl32 (u j) (UInt64.ofNat 10) + u (a*1024)) = u ((j+a)*1024) := by
  rw [shiftWord (by omega),sumWord (by omega),Nat.add_mul]

theorem addressNext (coins c : ℕ) (hj : j+2 < 2^22) (a : ℕ) (ha : a ≤ 2) :
    u coins + shl64 (low32 (low32 (shl32 (u j) (UInt64.ofNat 10) + u (a*1024))) +
      u c) (UInt64.ofNat 3) = addPtr coins (8*((j+a)*1024+c)) := by
  rw [offset hj a ha,low32_ofNat (by omega),← UInt64.ofNat_add,scaleWord]
  rfl

private theorem below {m n : ℕ} (h : m < 2^64) (hn : n+1 < 2^64) :
    (AluOp.setp .lt 64 false).apply [m,n+1] = if n < m then 0 else 1 := by
  simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,decide_eq_true_eq]
  split_ifs <;> omega

private theorem narrow {m : ℕ} (h : m < 2^64) :
    (AluOp.setp .lt 64 false).apply [m,2097153] = if stepWords m = 2 then 0 else 1 := by
  rw [show (2097153:ℕ) = 2^21+1 by decide,below h (by decide)]
  unfold stepWords
  split <;> rfl

private theorem second (h : d.Ready p.base p.width q) (a : Entry.Active t)
    (tape : Tape p f) (hr : ∀ i l, p.coins.field 8 i l → R l)
    (b : ℕ) (hb : b = 0 ∨ b = 1) (room : b = 0 → j+q.step ≤ stop p)
    (hs : Abs s 324 (first t d q k j x b)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧
      Abs z 336 (initial t d q k (x,if b = 0 ∧ q.step = 2 then row t f (j+1) else 0)) := by
  let W := fun i => decide (278 ≤ i ∧ i ≤ 281)
  let σ : LiftFix.Words := [(280,if b = 0 ∧ q.step = 2 then 0 else 1),(279,0),(281,0)]
  have a₁ := enter (P := machine p) (t := t) (R := R) (M := (machine p).init) (N := N)
    (ρ := [(176,2^q.k),(272,b)]) W hs ⟨half h.valid,by omega,trivial⟩ (by live)
  have bit : (AluOp.or 1).apply [(AluOp.setp .lt 64 false).apply [2^q.k,2097153],b] =
      if b = 0 ∧ q.step = 2 then 0 else 1 := by
    rw [narrow (half h.valid)]
    change (AluOp.or 1).apply [if q.step = 2 then 0 else 1,b] = _
    rcases hb with rfl|rfl <;> rcases q.steps with e|e <;> rw [e] <;> rfl
  have a₂ := a₁.more (Entry.code t) 4 rfl (σ := σ)
    ⟨_,rfl,congrArg some bit,rfl,rfl,trivial⟩
  obtain ⟨y,l,hy⟩ := a₂.leave ⟨by split <;> decide,by decide,by decide,trivial⟩ hs (by
    simp [first,Context.ballot,Context.kept,Context.steady,Context.fixed,Context.complete,
      Context.destination,Entry.initial,W])
  by_cases yes : b = 0 ∧ q.step = 2
  · have hj := room yes.1
    rw [yes.2] at hj
    have bound := column_le p.base h.width
    have small : j+2 < 2^22 := by unfold stop at hj; omega
    obtain ⟨u₁,m,hu⟩ := fall (R := R) (M := (machine p).init) (N := N) hy (Entry.code t)
      (p := 280) (dest := 336) rfl (congrArg (fun x => some (u x)) (ite_eq_left yes))
    rw [ite_eq_left yes]
    have ld := readWord tape a (show j+1 < stop p by omega) hr
    rw [← addressNext p.coins.addr (coeff t) small 1 (by decide)] at ld
    obtain ⟨z,n,hz⟩ := straight (R := R) (M := (machine p).init) (N := N)
      hu (Entry.code t) (Entry.window t) 7 [u (row t f (j+1)).val]
      (initial t d q k (x,row t f (j+1))) rfl ⟨ld,by live⟩
    exact ⟨z,l.before (m.before n),hz⟩
  · obtain ⟨z,m,hz⟩ := taken (R := R) (M := (machine p).init) (N := N) hy (Entry.code t)
      (p := 280) (dest := 336) (v := u 1) rfl
      (congrArg (fun x => some (u x)) (ite_eq_right yes)) (by decide)
    rw [ite_eq_right yes]
    exact ⟨z,l.before m,hz.sub (Live.sub (by live))⟩

theorem read (h : d.Ready p.base p.width q) (a : Entry.Active t)
    (tape : Tape p f) (hr : ∀ i l, p.coins.field 8 i l → R l)
    (hk : k+q.step ≤ stop p) (hs : Abs s 313 (Context.ballot t d q k)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧
      Abs z 336 (initial t d q k (prefixAt p q f (coeff t) k (lane t))) := by
  let j := k+lane t*q.step
  have bound : stop p ≤ 2184 := column_le p.base h.width
  have lt := Entry.lane_lt t
  have steps := q.steps
  have small : j+q.step < 2^32 := by
    dsimp [j]
    rcases steps with e|e <;> rw [e] <;> omega
  let W := fun i => decide (269 ≤ i ∧ i ≤ 272)
  have a₁ := enter (P := machine p) (t := t) (R := R) (M := (machine p).init) (N := N)
    (ρ := gate k (lane t) q) W hs ⟨by omega,by dsimp [j] at small; omega,step_fit _,trivial⟩ (by live)
  have a₂ := a₁.segment (Entry.code t) 4 rfl (check small (bound.trans_lt (by decide)))
  obtain ⟨y,l,hy⟩ := a₂.leave ⟨by decide,by omega,by split <;> decide,trivial⟩ hs (by
    intro e he
    have := (Context.ballot_regs e he).1
    simp [W,show ¬269 ≤ e.1 by omega])
  change Abs y 317 (push (checked j (stop p) q) (Context.ballot t d q k)) at hy
  unfold prefixAt Trial.prefixAt
  by_cases fit : j+q.step ≤ stop p
  · rw [ite_eq_left fit]
    simp only [checked,ite_eq_right (not_lt.mpr fit)] at hy
    obtain ⟨v,m,hv⟩ := fall (R := R) (M := (machine p).init) (N := N) hy (Entry.code t)
      (p := 272) (dest := 324) rfl rfl
    have ld := readWord tape a (show j < stop p by omega) hr
    rw [← address p.coins.addr (coeff t) (show j < 2^22 by omega)] at ld
    obtain ⟨y',n,hy'⟩ := straight (R := R) (M := (machine p).init) (N := N) hv (Entry.code t)
      (Entry.window t) 6 [u (row t f j).val] (first t d q k j (row t f j) 0) rfl ⟨ld,by live⟩
    obtain ⟨z,o,hz⟩ := second (N := N) h a tape hr 0 (Or.inl rfl) (fun _ => fit) hy'
    simp only [true_and,eq_self] at hz
    exact ⟨z,l.before (m.before (n.before o)),hz⟩
  · rw [ite_eq_right fit]
    simp only [checked,ite_eq_left (not_le.mp fit)] at hy
    obtain ⟨v,m,hv⟩ := taken (R := R) (M := (machine p).init) (N := N) hy (Entry.code t)
      (p := 272) (dest := 324) (v := u 1) rfl rfl (by decide)
    obtain ⟨z,o,hz⟩ := second (N := N) (x := 0) (k := k) (j := j) h a tape hr 1
      (Or.inr rfl) (by omega) hv
    simp only [one_ne_zero,false_and,ite_false] at hz
    exact ⟨z,l.before (m.before o),hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Read
