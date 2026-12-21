import ExpLUT.PointFactor

/-! Exact liveness for the unrolled four-limb pointwise operation. Updated sums occupy the original accumulator registers. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Point
open Mac (Row)
open Switch (Tower unroll Gives)


def layout4 (j : Nat) : Layout :=
  let d := if j=0 then 1583 else 1582+323*j
  ⟨19,1582,d,if j=0 then 111 else d+7,d+(if j=0 then 7 else 8),8*j,6976+8*j,6912+8*j,128*j⟩

def acc (j i : Nat) := 42+16*j+i
def left (j i : Nat) := 1578-(16*j+i)
def nextReg4 (j i : Nat) := (layout4 j).frac+15+20*(i-1)
def head4 (j : Nat) :=
  let l := layout4 j
  firstCode l ++ term (l.frac+5) (acc j 0) (left j 0) l.first (l.frac+4) l.q (acc j 0)
def step4 (j i : Nat) :=
  let l := layout4 j
  let d := nextReg4 j i
  follow l i d ++ term (d+10) (acc j i) (left j i) d (d+9) l.q (acc j i)
def tower4 (j : Nat) := head4 j ++ unroll (step4 j) 1 15
def events4 (p : Data) (r : Row) (j : Nat) :=
  firstAccess (layout4 j) p r ++ unroll (followAccess (layout4 j) p r) 1 15

def Live (s : S) (p : Data) (r : Row) (j i : Nat) :=
  Inputs s (layout4 j) p ∧
  (∀ a < 16, s.regs (left j a) = some (r.a.forward a)) ∧
  (∀ a < 16, s.regs (acc j a) = some (if a < i then updated r a else r.acc a))

def Frame (s t : S) (j : Nat) := ∀ z : Nat, z < 1583 → z ≠ (layout4 j).q →
  (z < 42+16*j ∨ 42+16*j+16 ≤ z) → t.regs z = s.regs z

variable {p : Data} {r : Row} {j i n : Nat} {s : S} {e : E} {tr cut tail}

private theorem bounds (hj : j<4) :
    (layout4 j).Valid ∧ 1583 ≤ (layout4 j).first ∧
    ((layout4 j).q = 111 ∨ 1583 < (layout4 j).q) ∧ (layout4 j).ring = 19 ∧
    (layout4 j).digits = 1582 := by
  interval_cases j <;> simp [layout4,Layout.Valid]

private theorem indexes (hj : j<4) (hi : i<16) :
    42 ≤ acc j i ∧ acc j i < 106 ∧ 1515 ≤ left j i ∧ left j i < 1579 := by
  unfold acc left; omega

private theorem transition {t : S} (hj : j < 4) (hi : i < 16) (old : Live s p r j i)
    (keep : ∀ z : Nat, z < 1583 → z ≠ (layout4 j).q → z ≠ acc j i → t.regs z = s.regs z)
    (wrote : t.regs (acc j i) = some (updated r i)) : Frame s t j ∧ Live t p r j (i+1) := by
  have a := bounds hj
  have b := indexes hj hi
  unfold acc at b
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro z hz ne outside
    exact keep _ hz ne (by unfold acc; omega)
  · exact (keep _ (by omega) (by omega) (by unfold acc; omega)).trans old.1.1
  · exact (keep _ (by omega) (by omega) (by unfold acc; omega)).trans old.1.2
  · intro z hz
    have := indexes hj hz
    exact (keep _ (by omega) (by omega) (by unfold acc; omega)).trans (old.2.1 z hz)
  · intro z hz
    by_cases same : z=i
    · subst z; rw [ite_eq_left (by omega)]; exact wrote
    have := indexes hj hz
    rw [keep _ (by omega) (by omega) (by unfold acc; omega),old.2.2 z hz]
    split_ifs <;> first | rfl | omega

private theorem begin (hj : j<4) (ok : r.Good) (old : Live s p r j 0)
    (cont : ∀ t : S, Frame s t j → Live t p r j 1 → Table t (layout4 j) r → Cert e cut t tail tr) :
    Cert e cut s (head4 j ++ tail) (firstAccess (layout4 j) p r ++ tr) := by
  have bd := bounds hj
  have h := bd.1
  unfold Layout.Valid at h
  have ind := indexes hj (show 0<16 by decide)
  rw [head4,List.append_assoc]
  refine point_first bd.1 old.1 ?_
  intro u low tab rhs precomp
  refine point_term ok (i := 0) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    ((low _ (by omega) (by omega)).trans (old.2.2 0 (by decide)))
    ((low _ (by omega) (by omega)).trans (old.2.1 0 (by decide))) rhs precomp tab.2.2 ?_
  intro t keep wrote
  obtain ⟨frame,next⟩ := transition hj (by decide) old
    (fun z hz ne ne' => (keep z (by omega) ne').trans (low z (by omega) ne)) wrote
  exact cont t frame next ⟨(keep _ (by omega) (by omega)).trans tab.1,
    (keep _ (by omega) (by omega)).trans tab.2.1,(keep _ (by omega) (by omega)).trans tab.2.2⟩

private theorem step (hj : j<4) (hi : i<16) (ok : r.Good) (old : Live s p r j i)
    (tab : Table s (layout4 j) r)
    (cont : ∀ t : S, Frame s t j → Live t p r j (i+1) → Table t (layout4 j) r → Cert e cut t tail tr) :
    Cert e cut s (step4 j i ++ tail) (followAccess (layout4 j) p r i ++ tr) := by
  have bd := bounds hj
  have h := bd.1
  unfold Layout.Valid at h
  have ind := indexes hj hi
  have size : (layout4 j).frac+4 < nextReg4 j i := by unfold nextReg4; omega
  rw [step4,List.append_assoc]
  refine point_follow bd.1 old.1 tab size ?_
  intro u low rhs precomp
  have oldSum := old.2.2 i hi
  rw [ite_eq_right (by omega)] at oldSum
  refine point_term ok hi (by omega) (by omega) (by omega) (by omega) (by omega)
    ((low _ (by omega)).trans oldSum)
    ((low _ (by omega)).trans (old.2.1 i hi)) rhs precomp
    ((low _ (by omega)).trans tab.2.2) ?_
  intro t keep wrote
  have same (z : Nat) (hz : z < nextReg4 j i) (ne : z ≠ acc j i) :=
    (keep z (by omega) ne).trans (low z hz)
  obtain ⟨frame,next⟩ := transition hj hi old (fun z hz _ ne => same z (by omega) ne) wrote
  exact cont t frame next ⟨(same _ (by omega) (by omega)).trans tab.1,
    (same _ (by omega) (by omega)).trans tab.2.1,(same _ (by omega) (by omega)).trans tab.2.2⟩

private theorem more (hj : j<4) (len : i+n=16) (ok : r.Good) (old : Live s p r j i)
    (tab : Table s (layout4 j) r)
    (cont : ∀ t : S, Frame s t j → Live t p r j 16 → Table t (layout4 j) r → Cert e cut t tail tr) :
    Cert e cut s (unroll (step4 j) i n ++ tail) (unroll (followAccess (layout4 j) p r) i n ++ tr) := by
  induction n generalizing s i with
  | zero =>
    rw [Nat.add_zero] at len; subst i
    exact cont _ (fun _ _ _ _ => rfl) old tab
  | succ n ih =>
    rw [unroll,unroll,List.append_assoc,List.append_assoc]
    apply step hj (by omega) ok old tab
    intro t keep next table
    refine ih (by omega) next table ?_
    exact fun u low => cont u (fun z hz a b => (low z hz a b).trans (keep z hz a b))

end Point
open Point
open Mac (Row)

theorem point_four {p : Point.Data} {r : Row} {j : Nat} {s : S} {e : E} {tr cut tail}
    (hj : j<4) (ok : r.Good) (old : Live s p r j 0)
    (cont : ∀ t : S, Point.Frame s t j → Live t p r j 16 → Table t (layout4 j) r → Cert e cut t tail tr) :
    Cert e cut s (tower4 j ++ tail) (events4 p r j ++ tr) := by
  rw [tower4,events4,List.append_assoc,List.append_assoc]
  apply Point.begin hj ok old
  intro t keep next table
  refine Point.more hj rfl ok next table ?_
  exact fun u low => cont u (fun z hz a b => (low z hz a b).trans (keep z hz a b))

#print axioms point_four
end ExpLUT
