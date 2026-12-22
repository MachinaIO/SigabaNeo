import PE.ExpLUT.Practical.CircuitUniformPortableInstances

/-! A read-only prefix implemented in finite control. A simulated step
takes exactly two ticks, including a possible correction after a left
move from the first physical symbol. Empty suffixes are allowed. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Virtual
open Turing.MultiTapeTM
variable {S : Type} {k n d : ℕ}
variable (p : List Bool) {x : List Bool}

abbrev Pos (x : List Bool) := Fin (x.length+2)
def atHead (x : List Bool) (i : Pos x) : Option Bool :=
  if i.val = 0 then none else x[i.val-1]?

theorem read (c : Cfg k Bool S x) : c.inputSymbol = atHead x c.inputPos := by
  by_cases l : c.inputPos.val = 0
  · rw [inputSymbol_eq_none_of_boundary (.inl l),atHead,ite_eq_left l]
  by_cases r : c.inputPos.val = x.length+1
  · rw [inputSymbol_eq_none_of_boundary (.inr r),atHead,ite_eq_right l,List.getElem?_eq_none (by omega)]
  rw [atHead,ite_eq_right l,List.getElem?_eq_getElem (by have := c.inputPos.isLt; omega)]
  exact inputSymbolInner _ (by omega) _

def view (i : Pos (p++x)) : Pos p := ⟨min i.val (p.length+1),by omega⟩
def physical (i : Pos (p++x)) : Pos x :=
  ⟨max 1 (i.val-p.length),by have h := i.isLt; have : (p++x).length = p.length+x.length := (by simp); omega⟩

theorem view_val (i : Pos (p++x)) : (view p i).val = min i.val (p.length+1) := rfl
theorem physical_val (i : Pos (p++x)) : (physical p i).val = max 1 (i.val-p.length) := rfl

def peek (i : Pos p) (a : Option Bool) :=
  if i.val ≤ p.length then atHead p i else a

theorem peek_ok (i : Pos (p++x)) :
    peek p (view p i) (atHead x (physical p i)) = atHead (p++x) i := by
  let j := i.val
  change (if min j (p.length+1) ≤ p.length then
      (if min j (p.length+1) = 0 then none else p[min j (p.length+1)-1]?)
    else if max 1 (j-p.length) = 0 then none else x[max 1 (j-p.length)-1]?) =
    if j = 0 then none else (p++x)[j-1]?
  by_cases a : j ≤ p.length
  · rw [min_eq_left (by omega),ite_eq_left a]
    by_cases z : j = 0
    · simp [z]
    · rw [ite_eq_right z,ite_eq_right z,List.getElem?_append_left (by omega)]
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      List.getElem?_append_right (by omega),show max 1 (j-p.length)-1 = j-1-p.length by omega]

def first (i : Pos p) (a : SignType) : Pos p × SignType × Bool :=
  if i.val ≤ p.length then (moveInputPos i a,0,false) else (i,a,decide (a = .neg))

def second (j : Pos p) (test : Bool) (sym : Option Bool) : Pos p × SignType :=
  if test && sym.isNone then (⟨p.length,by omega⟩,1) else (j,0)

end Virtual
end ExpLUTSaved.Uniform
