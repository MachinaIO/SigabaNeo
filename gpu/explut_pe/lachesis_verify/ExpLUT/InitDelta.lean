import ExpLUT.InitBottom
import ExpLUT.InitSetupEnd

/-! The compact-row subtraction. One modulus load per tower dominates
all sixteen uses and the later final-add pass. Each result is reduced
before the next operation and is saved in its actual compiler register. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Delta

def first (d j : Nat) := d+5*j+(j+15)/16
def qr (d t : Nat) := d+81*t
def ans (d j : Nat) := d+5+5*j+j/16
def value (x y q : Nat → Nat) (j : Nat) := (x j+q (j/16)-y j)%q (j/16)

def setup (d j : Nat) : Code :=
  if j%16 = 0 then [(none,.ld .weak (.sp .global) 8 [qr d (j/16)] (.disp 19 64 (↑(8*(j/16)))))]
  else []

def step (d delta j : Nat) : Code :=
  let a := ans d j
  setup d j ++ [
    (none,.alu (.add 64) (a-4) [.reg (d-1-j),.reg (qr d (j/16))]),
    (none,.alu (.sub 64) (a-3) [.reg (a-4),.reg (delta+j)])] ++
    reduce (a-2) (a-3) (qr d (j/16))

def code (d delta j : Nat) : Nat → Code
  | 0 => []
  | k+1 => step d delta j ++ code d delta (j+1) k

theorem length (d delta j k : Nat) :
    (code d delta j k).length + first d j = first d (j+k) := by
  induction k generalizing j with
  | zero => simp [code]
  | succ k ih =>
    rw [code,List.length_append]
    specialize ih (j+1)
    unfold first at *
    unfold step setup reduce
    split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega

structure Inputs (l : Lane) (m : Bytes) (d delta n : Nat) (x y q : Nat → Nat) : Prop where
  table : Resident l m l.p.cfg (n/16) q
  active : l.i < l.a.n
  size : n%16 = 0
  cfg : 19 < d
  low : delta+n ≤ d
  bounds : ∀ j < n, x j < q (j/16) ∧ y j < q (j/16) ∧ 2*q (j/16) ≤ B

structure Start (l : Lane) (d delta n : Nat) (x y : Nat → Nat) (r : RF) : Prop where
  cfg : r 19 = some l.p.cfg
  xReg : ∀ j < n, r (d-1-j) = some (x j)
  yReg : ∀ j < n, r (delta+j) = some (y j)

structure Saved (d j : Nat) (x y q : Nat → Nat) (r : RF) : Prop where
  qReg : ∀ t < (j+15)/16, r (qr d t) = some (q t)
  diff : ∀ k < j, r (ans d k) = some (value x y q k)

variable {l : Lane} {m : Bytes} {d delta n j : Nat} {x y q : Nat → Nat} {r s : RF}

theorem before (d j : Nat) :
    d ≤ first d j ∧ first d j ≤ ans d j-4 ∧ ans d j < first d (j+1) ∧
    qr d (j/16) < ans d j-4 ∧ 4 < ans d j := by
  unfold first ans qr; omega

theorem getQ (h : Inputs l m d delta n x y q) (src : Start l d delta n x y r)
    (prev : Saved d j x y q r) (lt : j < n) :
    ∃ s, Block (l.w m) r (setup d j) s ∧ Below r s (first d j) ∧
      s (qr d (j/16)) = some (q (j/16)) := by
  unfold setup
  split
  next zero =>
    have index : j/16 < n/16 := by have := h.size; omega
    have head := h.table.read (d := qr d (j/16)) h.active src.cfg index
    refine ⟨_,Block.cons head Block.nil,?_,put_same ..⟩
    intro t ht
    exact put_lt _ _ (by unfold first at ht; unfold qr; omega)
  next nz => exact ⟨_,Block.nil,fun _ _ => rfl,prev.qReg _ (by omega)⟩

theorem minus {a b c u v : Nat} {w : World} (ha : r a = some u) (hb : r b = some v)
    (le : v ≤ u) (fit : u < B) :
    Cycle w r (none,.alu (.sub 64) c [.reg a,.reg b]) (put r c (u-v)) := by
  refine alu [u,v] (u-v) (by simp [arg,ha,hb]) rfl rfl ?_
  unfold B at fit
  simp only [AluOp.apply,ofInt]
  omega

theorem one (h : Inputs l m d delta n x y q) (src : Start l d delta n x y r)
    (prev : Saved d j x y q r) (lt : j < n) :
    ∃ s, Block (l.w m) r (step d delta j) s ∧ Below r s (first d j) ∧
      Saved d (j+1) x y q s := by
  obtain ⟨u,load,keep,qreg⟩ := getQ h src prev lt
  obtain ⟨left,right,fit⟩ := h.bounds j lt
  obtain ⟨dlo,lo,hi,qlow,large⟩ := before d j
  have bound := h.low
  have nonzero := h.cfg
  have xr := (keep _ (by omega : d-1-j < first d j)).trans (src.xReg _ lt)
  have yr := (keep _ (by omega : delta+j < first d j)).trans (src.yReg _ lt)
  have plus := add64 (w := l.w m) (d := ans d j-4) xr qreg (by omega)
  let v := put u (ans d j-4) (x j+q (j/16))
  have yv : v (delta+j) = some (y j) := (put_lt _ _ (by omega)).trans yr
  have sub := minus (w := l.w m) (c := ans d j-3)
    (show v (ans d j-4) = some (x j+q (j/16)) from put_same ..) yv (by omega) (by omega)
  let z := put v (ans d j-3) (x j+q (j/16)-y j)
  have below : Below u z (ans d j-4) := by
    intro t ht
    exact (put_lt _ _ (by omega : t < ans d j-3)).trans (put_lt _ _ ht)
  have qz := (below _ qlow).trans qreg
  obtain ⟨s,red,old,new⟩ := normalize (w := l.w m) (d := ans d j-2)
    (show z (ans d j-3) = some (x j+q (j/16)-y j) from put_same ..) qz
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have stable : Below u s (ans d j-4) := fun t ht =>
    (old _ (by omega)).trans (below _ ht)
  have head : Below r s (first d j) := fun t ht =>
    (stable _ (by omega)).trans (keep _ ht)
  refine ⟨s,(load.append (Block.cons plus (Block.cons sub Block.nil))).append red,head,?_,?_⟩
  · intro t ht
    by_cases now : t = j/16
    · subst t
      exact (stable _ qlow).trans qreg
    have le : t < (j+15)/16 := by omega
    exact (head _ (by unfold first qr; omega)).trans (prev.qReg _ le)
  · intro t ht
    by_cases now : t = j
    · subst t
      rw [show ans d j-2+2 = ans d j by omega] at new
      exact new
    exact (head _ (by unfold first ans; omega)).trans (prev.diff _ (by omega))

theorem loop (h : Inputs l m d delta n x y q) (src : Start l d delta n x y r)
    (prev : Saved d j x y q r) {k : Nat} (len : j+k = n) :
    ∃ s, Block (l.w m) r (code d delta j k) s ∧ Below r s d ∧ Saved d n x y q s := by
  induction k generalizing j r with
  | zero =>
    rw [Nat.add_zero] at len
    subst j
    exact ⟨_,Block.nil,fun _ _ => rfl,prev⟩
  | succ k ih =>
    obtain ⟨u,stage,eq,save⟩ := one h src prev (by omega)
    have dlo := (before d j).1
    have small := h.cfg
    have low := h.low
    have next : Start l d delta n x y u := by
      refine ⟨(eq _ (by omega)).trans src.cfg,fun t ht => ?_,fun t ht => ?_⟩
      · exact (eq _ (by omega)).trans (src.xReg t ht)
      · exact (eq _ (by omega)).trans (src.yReg t ht)
    obtain ⟨s,tail,keep,out⟩ := ih next save (by omega)
    exact ⟨s,stage.append tail,fun t ht => (keep _ ht).trans (eq _ (by omega)),out⟩

theorem run_all (h : Inputs l m d delta n x y q) (src : Start l d delta n x y r) :
    ∃ s, Block (l.w m) r (code d delta 0 n) s ∧ Below r s d ∧ Saved d n x y q s :=
  loop h src ⟨by simp,by simp⟩ (Nat.zero_add n)

end Delta
end ExpLUT.InitPTX
