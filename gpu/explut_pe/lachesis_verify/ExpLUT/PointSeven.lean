import ExpLUT.PointFactor

/-! The seven-limb schedule streams each tower through the private depot. Inputs, old sums and updated sums occupy disjoint arrays. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Point
open Mac (Row)
open Switch (Tower unroll Gives)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


open Switch (depot)
def layout7 : Layout := ⟨1691,1700,1701,1708,1709,0,15568,15456,0⟩
def nextReg7 (i : Nat) := 1727+23*(i-1)
def word7 (d a i : Nat) : Guard Reg × Instr Reg :=
  (none,.ld .weak (.sp .local) 8 [d] (.disp a 64 (8*i)))
def save7 (x i : Nat) : Guard Reg × Instr Reg :=
  (none,.st .weak (.sp .local) 8 (.disp 1726 64 (8*i)) [.reg x])
def head7 := firstCode layout7 ++ [word7 1714 1695 0] ++
  term 1715 1694 1714 1701 1713 1708 1725 ++
  [(none,Instr.alu (.add 64) 1726 [.reg 10,.reg 1692]),save7 1725 0]
def step7 (i : Nat) :=
  let d := nextReg7 i
  [word7 d 1693 i] ++ follow layout7 i (d+1) ++ [word7 (d+11) 1695 i] ++
    term (d+12) d (d+11) (d+1) (d+10) 1708 (d+22) ++ [save7 (d+22) i]
def tower7 := head7 ++ unroll step7 1 15

def source7 (j : Nat) := depot+5488+128*j
def old7 (j : Nat) := depot+1904+128*j
def new7 (j : Nat) := depot+128*j
def read7 (a i v : Nat) := Access.read (.sp .local) 8 (address a (8*i)) v
def writes7 (r : Row) (j i : Nat) := Access.localWord (address (new7 j) (8*i)) (updated r i)
def reads7 (r : Row) (j i : Nat) := read7 (source7 j) i (r.a.forward i)
def headEvents7 (p : Data) (r : Row) (j : Nat) :=
  firstAccess layout7 p r ++ [reads7 r j 0,writes7 r j 0]
def stepEvents7 (p : Data) (r : Row) (j i : Nat) :=
  [read7 (old7 j) i (r.acc i)] ++ followAccess layout7 p r i ++ [reads7 r j i,writes7 r j i]
def events7 (p : Data) (r : Row) (j : Nat) := headEvents7 p r j ++ unroll (stepEvents7 p r j) 1 15

def Live7 (s : S) (p : Data) (r : Row) (j : Nat) :=
  Inputs s layout7 p ∧ Table s layout7 r ∧ s.regs 1693 = some (old7 j) ∧
    s.regs 1695 = some (source7 j) ∧ s.regs 1726 = some (new7 j)

variable {p : Data} {r : Row} {j i n : Nat} {s : S} {e : E} {tr cut tail}

private theorem save {d : Nat} (ok : r.Good) (hi : i<16)
    (dst : s.regs 1726 = some (new7 j)) (x : s.regs d = some (updated r i))
    (cont : ∀ t : S, t.regs = s.regs → Cert e cut t tail tr) :
    Cert e cut s (save7 d i :: tail) (writes7 r j i :: tr) := by
  unfold save7 writes7
  rw [← Nat.mod_eq_of_lt (point_value ok hi).2]
  apply Cert.localWord (updated r i)
  · simp [TState.val,dst,address]
  · exact x
  · exact cont _ rfl

private theorem step (ok : r.Good) (hi : i < 16) (live : Live7 s p r j)
    (cont : ∀ t : S, (∀ z : Nat, z < 1727 → t.regs z = s.regs z) → Cert e cut t tail tr) :
    Cert e cut s (step7 i ++ tail) (stepEvents7 p r j i ++ tr) := by
  obtain ⟨⟨ring,digits⟩,⟨residue,recip,q⟩,a,b,c⟩ := live
  have big : 1727 ≤ nextReg7 i := by unfold nextReg7; omega
  simp only [layout7] at ring digits residue recip q
  simp only [step7,stepEvents7,List.append_assoc,List.cons_append,List.nil_append,word7]
  apply Cert.load
  · simp [TState.val,a,address]
  refine point_follow (l := layout7) (by simp [Layout.Valid,layout7])
    ⟨?_,?_⟩ ⟨?_,?_,?_⟩ (by change 1709+4 < _; omega) ?_
  · simp (disch := omega) only [layout7,nextReg,peek,ring]
  · simp (disch := omega) only [layout7,nextReg,peek,digits]
  · simp (disch := omega) only [layout7,nextReg,peek,residue]
  · simp (disch := omega) only [layout7,nextReg,peek,recip]
  · simp (disch := omega) only [layout7,nextReg,peek,q]
  intro t low y f
  have keep (z : Nat) (hz : z < nextReg7 i) : t.regs z = s.regs z := by
    rw [low _ (by omega)]; simp (disch := omega) only [nextReg,peek]
  apply Cert.load
  · simp [TState.val,keep 1695 (by omega),b,address]
  refine point_term ok hi (by omega) (by omega) (by omega) (by omega) (by omega)
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp (disch := omega) only [nextReg,peek,low _ (by omega : nextReg7 i < nextReg7 i+1),atReg]
  · simp only [nextReg,atReg]
  · simp (disch := omega) only [nextReg,peek,y]
  · simp (disch := omega) only [nextReg,peek,f]
  · simp (disch := omega) only [nextReg,peek,keep 1708 (by omega),q]
  intro v keep' wrote
  have same (z : Nat) (hz : z < 1727) : v.regs z = s.regs z := by
    rw [keep' _ (by omega) (by omega)]
    simp (disch := omega) only [nextReg,peek,keep z (by omega)]
  refine save ok hi ((same 1726 (by decide)).trans c) wrote ?_
  exact fun u eq => cont u (by rw [eq]; exact same)

private theorem more (ok : r.Good) (len : i+n = 16) (live : Live7 s p r j)
    (cont : ∀ t : S, (∀ z : Nat, z < 1727 → t.regs z = s.regs z) → Cert e cut t tail tr) :
    Cert e cut s (unroll step7 i n ++ tail) (unroll (stepEvents7 p r j) i n ++ tr) := by
  induction n generalizing i s with
  | zero => exact cont s (fun _ _ => rfl)
  | succ n ih =>
    rw [unroll,unroll,List.append_assoc,List.append_assoc]
    apply step ok (by omega) live
    intro t same
    have next : Live7 t p r j := by
      simp only [Live7,Inputs,Table,layout7] at live ⊢
      simpa only [same _ (by decide : 1691<1727),same _ (by decide : 1700<1727),
        same _ (by decide : 1701+1<1727),same _ (by decide : 1701+3<1727),
        same _ (by decide : 1708<1727),same _ (by decide : 1693<1727),
        same _ (by decide : 1695<1727),same _ (by decide : 1726<1727)] using live
    refine ih (by omega) next ?_
    exact fun u keep => cont u (fun z hz => (keep z hz).trans (same z hz))

end Point
open Point
open Mac (Row)
open Switch (depot)

theorem point_seven {p : Point.Data} {r : Row} {j : Nat} {s : S} {e : E} {tr cut tail}
    (hj : j<7) (ok : r.Good) (inp : Point.Inputs s layout7 p)
    (a : s.regs 1693 = some (old7 j)) (b : s.regs 1695 = some (source7 j))
    (old : s.regs 1694 = some (r.acc 0)) (dep : s.regs 10 = some depot)
    (offset : s.regs 1692 = some (128*j))
    (cont : ∀ t : S, (∀ z : Nat, z < 1701 → t.regs z = s.regs z) → Cert e cut t tail tr) :
    Cert e cut s (tower7 ++ tail) (events7 p r j ++ tr) := by
  simp only [tower7,events7,head7,headEvents7,List.append_assoc,List.cons_append,List.nil_append,word7]
  refine point_first (by simp [Layout.Valid,layout7]) inp ?_
  intro t low tab rhs precomp
  have keep (z : Nat) (hz : z < 1701) := low z hz (by change z ≠ 1708; omega)
  apply Cert.load
  · simp [TState.val,keep 1695 (by decide),b,address]
  refine point_term ok (i := 0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · simp (disch := omega) only [nextReg,peek,keep 1694 (by decide),old]
  · simp only [nextReg,atReg]
  · simp (disch := omega) only [nextReg,peek]; exact rhs
  · simp (disch := omega) only [nextReg,peek]; exact precomp
  · simp (disch := omega) only [nextReg,peek]; exact tab.2.2
  intro v low' wrote
  have same (z : Nat) (hz : z < 1714) : v.regs z = t.regs z := by
    rw [low' _ (by omega) (by omega)]
    simp (disch := omega) only [nextReg,peek]
  have stable (z : Nat) (hz : z < 1701) := (same z (by omega)).trans (keep z hz)
  have base := (stable 10 (by decide)).trans dep
  have off := (stable 1692 (by decide)).trans offset
  lowerALU
  rw [show AluOp.apply (.add 64) [depot,128*j] = new7 j by
    change (786432+128*j)%2^64 = 786432+128*j; omega]
  refine Point.save ok (by decide) ?_ ?_ ?_
  · simp only [nextReg,atReg]
  · simp (disch := omega) only [nextReg,peek,wrote]
  intro u eq
  have frame (z : Nat) (hz : z < 1714) : u.regs z = t.regs z := by
    rw [eq]; simp (disch := omega) only [nextReg,peek,same z hz]
  have below (z : Nat) (hz : z < 1701) := (frame z (by omega)).trans (keep z hz)
  refine Point.more ok rfl ⟨⟨(below _ (by decide)).trans inp.1,(below _ (by decide)).trans inp.2⟩,
    ⟨(frame _ (by decide)).trans tab.1,(frame _ (by decide)).trans tab.2.1,
     (frame _ (by decide)).trans tab.2.2⟩,(below _ (by decide)).trans a,(below _ (by decide)).trans b,?_⟩ ?_
  · rw [eq]; simp only [nextReg,atReg]
  exact fun w low => cont w (fun z hz => (low z (by omega)).trans (below z hz))

#print axioms point_seven
end ExpLUT
