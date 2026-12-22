import ExpLUT.InitCompanion

/-! Direct companion rows (packages 0 and 1). The destination field is
later in the same ciphertext allocation. All words, including the zero
padding of a low-half polynomial, are actual loads. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Companion

def rowSize (b : Bool) := if b then 75264 else 24576
def poly (b : Bool) := if b then 1792 else 1024
def count (b : Bool) := if b then 224 else 128
def bottomOff (b : Bool) := if b then 566272 else 136192
def rowPC (b : Bool) := if b then 3188 else 2561
def first (b : Bool) := if b then 2477 else 2138
def idx (b : Bool) := first b + count b

def ptr (b : Bool) (ct i : Nat) := ct+pkg b i*rowSize b+slot b i*poly b
def src (b : Bool) (ct i : Nat) := ptr b ct i+bottomOff b

def desc (ptr off d : Nat) : Nat → Code
  | 0 => []
  | n+1 =>
    (none,.ld .weak (.sp .global) 8 [d] (.disp ptr 64 (↑(off+8*n)))) ::
    desc ptr off (d+1) n

theorem length (ptr off d n : Nat) : (desc ptr off d n).length = n := by
  induction n generalizing d <;> simp_all [desc]

def bottomCode (b : Bool) :=
  scaleAddr 40 21 (idx b) (rowSize b) ++ scaleAddr 36 (idx b+1) (idx b+2) (poly b) ++
  desc (idx b+3) (bottomOff b) (first b) (count b)

theorem amount (b : Bool) :
    (mode b).n = 4*(J b*J b) ∧ 8*count b = poly b ∧ rowSize b = J b * poly b ∧
    rowSize b < 2^31 ∧ poly b < 2^31 ∧ J b < 2^31 ∧ 44 < first b ∧
    splitPC b + 2 + 2 + count b = rowPC b := by cases b <;> decide

variable {b : Bool} {m : Bytes} {l : Lane} {f : Replay.Frame}
  {v : Nat → Nat} {r : RF} {ct i d n : Nat}

theorem readBottom (active : l.i < l.a.n)
    (data : Resident l m (src b ct i) (count b) v)
    (lo : 44 < d) (len : d+n = idx b) (size : n ≤ count b)
    (address : r (idx b+3) = some (ptr b ct i)) :
    ∃ s, Block (l.w m) r (desc (idx b+3) (bottomOff b) d n) s ∧ Below r s d ∧
      ∀ j < n, s (idx b-1-j) = some (v j) := by
  induction n generalizing d r with
  | zero => exact ⟨r,Block.nil,fun _ _ => rfl,by simp⟩
  | succ n ih =>
    obtain ⟨small,bytes⟩ := data.values n size
    have align : (src b ct i+8*n)%8 = 0 := by simp [Nat.add_mod,data.align]
    have end' := data.fit
    have head := ld (l := l) (m := m) (d := d) (off := bottomOff b+8*n) address
      (Nat.add_assoc (ptr b ct i) (bottomOff b) (8*n)).symm
      (by change src b ct i + 8*n < B; omega) align
      (fun y lo hi => exterior active data.clear (by unfold src; omega) (by unfold src; omega)) small bytes
    have kept : put r d (v n) (idx b+3) = some (ptr b ct i) := by
      rw [put,ite_eq_right (by omega : idx b + 3 ≠ d),address]
    obtain ⟨s,rest,below,arr⟩ := ih (d := d+1) (by omega) (by omega) (by omega) kept
    refine ⟨s,Block.cons head rest,fun j hj =>
      (below _ (by omega)).trans (put_lt _ _ hj),fun j hj => ?_⟩
    by_cases eq : j = n
    · subst j
      rw [show idx b-1-n = d by omega,below d (by omega),put_same]
    exact arr j (by omega)

theorem bottom (active : l.i < (mode b).n) (eq : l.a = mode b)
    (data : Resident l m (src b l.p.third l.i) (count b) v)
    (routeOK : Ready b l.p l.i r) :
    ∃ s, Block (l.w m) r (bottomCode b) s ∧ Below r s 45 ∧
      ∀ j < count b, s (idx b-1-j) = some (v j) := by
  obtain ⟨_,_,_,row,polyBound,col,lo,_⟩ := amount b
  obtain ⟨_,pkgBound,slotBound,_⟩ := size active
  have lim := data.fit
  unfold src ptr at lim
  have pos : 0 < count b := by cases b <;> decide
  have d : 44 < idx b := by unfold idx; omega
  obtain ⟨u,one,keep,h₁⟩ := scale (w := l.w m) (d := idx b) routeOK.2.2.1 routeOK.2.2.2.2.2.2.1
    (by omega) (by omega) row (by omega)
  have uslot := (keep 36 (by omega)).trans routeOK.2.1
  obtain ⟨z,two,retain,h₂⟩ := scale (w := l.w m) (d := idx b+2) uslot h₁
    (by omega) (by omega) polyBound (by omega)
  obtain ⟨s,tail,below,arr⟩ := readBottom (d := first b) (n := count b)
    (by rw [eq]; exact active) data lo rfl (Nat.le_refl _) h₂
  refine ⟨s,(one.append two).append tail,fun j hj => ?_,arr⟩
  exact (below j (by omega)).trans ((retain j (by omega)).trans (keep j (by omega)))

theorem bottom_sites (b : Bool) (p : Dense.Layout) (steps i : Nat) (st : Stage)
    (act : i < (mode b).n) (lo : pkg b i < 2) :
    src b p.ct i = Dense.ctInit p ((mode b).shape steps) + (4+pkg b i)*rowSize b + slot b i*poly b ∧
    Outside ((mode b).out p steps st) (src b p.ct i) (8*count b) := by
  have sj := (size act).2.2.1
  cases b <;> simp [src,ptr,bottomOff,count,Outside,mode,Mode.out,Dense.targets,peArrays,
    Dense.destination,Mode.shape,Dense.ctInit,Dense.anchor,Dense.poly,Dense.row,Mode.L,Mode.rows,
    Task.op,denseArray,rowSize,poly,J,Nat.add_assoc] at sj ⊢ <;> omega

end Companion
end ExpLUT.InitPTX
