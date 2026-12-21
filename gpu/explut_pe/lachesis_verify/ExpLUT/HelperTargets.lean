import ExpLUT.HelperCode

/-! Static branch destinations. A tail match permits separate handling of
the ABI vector load before the scalar body. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Helper
open Switch (Tower unroll Gives)


def entry (L : Nat) := if L = 4 then 6 else 2
def restart (L : Nat) := if L = 4 then 37 else 36
def clearPC (L : Nat) := if L = 4 then 28 else 27
def wipePC (L : Nat) := if L = 4 then 1449 else 1745
def towerPC (L : Nat) := if L = 4 then 1459 else 1752
def storesPC (L : Nat) := if L = 4 then 4625 else 5392
def exitPC (L : Nat) := if L = 4 then 4753 else 5616

def endLoop (L : Nat) := copy L ++ (repeatK L ++ finish L)
def towerTail (L : Nat) := tower L ++ endLoop L
def wipeTail (L : Nat) := wipe L ++ towerTail L
def afterSave (L : Nat) := before L ++ wipeTail L
def afterCols (L : Nat) := storeDigits L ++ afterSave L
def finalCol (L : Nat) := [(some (countReg L+1,true),Instr.bra (lastPC L))] ++
  (rounding (lastReg L) (lastX L) (countReg L) (lastPC L) ++
   (emit L (lastReg L) (lastPC L) true ++ afterCols L))
def after14 (L : Nat) := delayed L ++ finalCol L
def after13 (L : Nat) := startCol L 14 ++ after14 L
def many (L i n : Nat) := unroll (col L) i n ++ after13 L
def outer (L : Nat) := index L ++ many L 0 14
def clearTail (L : Nat) := clear L ++ (beginLoop L ++ outer L)

structure Targets (L : Nat) (c : Code) : Prop where
  start : c.drop (entry L) = guard L ++ (init L ++ clearTail L)
  clear : c.drop (clearPC L) = clearTail L
  loop : c.drop (restart L) = outer L
  cols : ∀ i n, i+n = 13 → c.drop (atEmit L i) =
    emit L (roundReg L i) (atEmit L i) false ++ (adds L (roundReg L i) ++ many L (i+1) n)
  col14 : c.drop (atEmit L 14) =
    emit L (roundReg L 14) (atEmit L 14) false ++ after14 L
  last : c.drop (lastPC L) = emit L (lastReg L) (lastPC L) true ++ afterCols L
  wipe : c.drop (wipePC L) = wipeTail L
  tower : c.drop (towerPC L) = towerTail L
  stores : c.drop (storesPC L) = stores L
  exit : c[exitPC L]? = some (none,.exit)


private theorem skip {c a b : Code} {pc target : Nat} (h : c.drop pc = a ++ b)
    (length : pc + a.length = target) : c.drop target = b := by
  rw [← length,← List.drop_drop,h,List.drop_left]

private theorem manyAt {L : Nat} {c : Code} (shape : L = 4 ∨ L = 7)
    (outerEq : c.drop (restart L) = outer L) (i n : Nat) (len : i+n = 14) :
    c.drop (atEmit L i-61) = many L i n := by
  induction i generalizing n with
  | zero =>
    rw [show n = 14 by omega]
    unfold outer at outerEq
    exact skip outerEq (by rcases shape with rfl|rfl <;> rfl)
  | succ i ih =>
    have eq := ih (n+1) (by omega)
    rw [many,unroll,List.append_assoc] at eq
    apply skip eq
    have size : (col L i).length = if L = 4 then 78 else 90 := by
      rcases shape with rfl|rfl <;> rfl
    rw [size]
    unfold atEmit; split <;> omega

private theorem splitAt {L i : Nat} {c tail : Code}
    (h : c.drop (atEmit L i-61) = startCol L i ++ tail) :
    c.drop (atEmit L i) = emit L (roundReg L i) (atEmit L i) false ++ tail := by
  unfold startCol at h
  rw [List.append_assoc] at h
  apply skip h
  have lt : 61 ≤ atEmit L i := by unfold atEmit; split <;> omega
  exact Nat.sub_add_cancel lt

end Helper
open Helper

theorem helper_targets {L : Nat} {c : Code} (shape : L = 4 ∨ L = 7)
    (suffix : c.drop (entry L) = mainBody L) : Targets L c := by
  have full : c.drop (entry L) = Helper.guard L ++ (Helper.init L ++ clearTail L) := by
    rw [suffix]
    simp only [mainBody,Helper.loop,columns,special,clearTail,outer,many,after13,after14,finalCol,
      afterCols,afterSave,wipeTail,towerTail,endLoop,List.append_assoc]
  have clear : c.drop (clearPC L) = clearTail L := by
    rw [← List.append_assoc] at full
    apply Helper.skip full
    rcases shape with rfl|rfl <;> rfl
  have outerEq : c.drop (restart L) = outer L := by
    rw [clearTail,← List.append_assoc] at clear
    apply Helper.skip clear
    rcases shape with rfl|rfl <;> rfl
  have col14 : c.drop (atEmit L 14) =
      Helper.emit L (roundReg L 14) (atEmit L 14) false ++ after14 L := by
    apply Helper.splitAt
    exact manyAt shape outerEq 14 0 rfl
  have last : c.drop (lastPC L) = Helper.emit L (lastReg L) (lastPC L) true ++ afterCols L := by
    rw [after14,finalCol,← List.append_assoc,← List.append_assoc,← List.append_assoc] at col14
    apply Helper.skip col14
    rcases shape with rfl|rfl <;> rfl
  have wipe : c.drop (wipePC L) = wipeTail L := by
    rw [afterCols,afterSave,← List.append_assoc,← List.append_assoc] at last
    apply Helper.skip last
    rcases shape with rfl|rfl <;> rfl
  have tower : c.drop (towerPC L) = towerTail L := by
    unfold wipeTail at wipe
    apply Helper.skip wipe
    rcases shape with rfl|rfl <;> rfl
  have stores : c.drop (storesPC L) = Helper.stores L := by
    rw [towerTail,endLoop,Helper.finish] at tower
    rw [← List.append_assoc,← List.append_assoc,← List.append_assoc] at tower
    apply Helper.skip tower
    simp only [Helper.tower,List.length_append,(mac_schedule shape).2.2]
    rcases shape with rfl|rfl <;> rfl
  refine ⟨full,clear,outerEq,?_,col14,last,wipe,tower,stores,?_⟩
  · intro i n eq
    apply Helper.splitAt
    have step := manyAt shape outerEq i (n+1) (by omega)
    rw [many,Switch.unroll,Helper.col,List.append_assoc,List.append_assoc] at step
    exact step
  · have lastTwo : c.drop (exitPC L) = [(none,.exit),(none,.exit)] := by
      unfold Helper.stores at stores
      apply Helper.skip stores
      rcases shape with rfl|rfl <;> rfl
    have h := congrArg (fun l : Code => l[0]?) lastTwo
    simpa using h

#print axioms helper_targets
end ExpLUT
