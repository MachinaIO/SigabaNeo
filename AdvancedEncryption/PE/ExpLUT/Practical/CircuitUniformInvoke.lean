import PE.ExpLUT.Practical.CircuitUniformCompare
/-! One invocation of a fixed stage. The sticky validity bit makes a
failed call absorbing. Its data wires are then unconstrained. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

variable {k : Kernel} {l : List Ref}
def accept (z : ℕ) (x : Ref) : Bin :=
  ⟨z,x.addr,Recipe.table fun a b => a && x.lit.getD b,z⟩

def finish (z r : ℕ) (k : Kernel) :=
  accept z (k.flag.move r) :: copy (z+1) (k.out.map (Ref.move r))
def fetch (s : Mem) (z q : ℕ) := if s z then slice s (z+1) q else []
def invoke (z r : ℕ) (l : List Ref) (k : Kernel) :=
  copy r (l ++ [lit true]) ++ k.ops.map (Bin.move r) ++ finish z r k

theorem accept_run (s : Mem) (z : ℕ) (x : Ref) :
    Bin.run s (accept z x) = Function.update s z (s z && x.read s) := by
  simp [accept,Bin.run,Ref.read]

theorem finish_run (s : Mem) (h : z+1+k.out.length ≤ r) :
    fetch (exec (finish z r k) s) z k.out.length =
      if s z then
        (if k.flag.read (shift r s) then read (shift r s) k.out else [])
      else [] := by
  let y := Bin.run s (accept z (k.flag.move r))
  have a := copied_below (xs := k.out.map (Ref.move r)) (z+1) y (by
    intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    simp only [List.length_map,Ref.move]; omega)
  rw [List.length_map] at a
  have b : read y (k.out.map (Ref.move r)) = read (shift r s) k.out := by
    simp only [read,List.map_map]
    apply List.map_congr_left
    intro x hx
    change Ref.read y _ = _
    rw [read_move]
    have e : shift r y = shift r s := by
      funext i
      simp only [y,accept_run,shift,Function.update_of_ne (show r+i ≠ z by omega)]
    rw [e]
  rw [finish,exec_cons,fetch,copy_keep _ (Or.inl (Nat.lt_succ_self _)),a,b,
    accept_run,Function.update_self,read_move]
  cases s z <;> simp

theorem copy_init (s : Mem) (h : ∀ x ∈ l, x.addr < r) (hr : 0 < r) :
    Initial 0 l.length (read s l) [] (shift r (exec (copy r (l ++ [lit true])) s)) := by
  have a := copied_above (xs := l ++ [lit true]) r s (by
    intro x hx
    rcases List.mem_append.mp hx with e|e
    · exact h x e
    · rw [List.mem_singleton] at e; subst x; exact hr)
  have b : read s [lit true] = [true] := rfl
  rw [read_cat,b] at a
  have len : (read s l).length = l.length := List.length_map _
  refine ⟨fun i e => by omega,?_,?_⟩
  · intro i hi
    have u := congrArg (fun y => y[i]?) a
    simp [slice,List.getElem?_eq_getElem (show i < (List.range (l.length+1)).length by simp; omega),List.getElem?_append_left (show i < (read s l).length by omega)] at u
    simpa [shift,List.getElem?_eq_getElem (show i < (read s l).length by omega)] using u
  · have u := congrArg (fun y => y[l.length]?) a
    simp [slice,len] at u
    simpa [shift,len] using u

theorem invoke_keep (s : Mem) (h : z < r) (l : List Ref) (k : Kernel) (hi : i < z) :
    exec (invoke z r l k) s i = s i := by
  rw [invoke,exec_append,finish,exec_cons,copy_keep _ (Or.inl (by omega)),accept_run,
    Function.update_of_ne hi.ne,exec_append,exec_below (hi.trans h),copy_keep _ (Or.inl (by omega))]

variable {S : Stage}
theorem invoke_run (s : Mem) (h : z+1+k.out.length ≤ r) (e : ∀ x ∈ l, x.addr < r)
    (hk : Correct k S) (hm : S.coinCount = 0) (hn : S.inputBound = l.length) :
    fetch (exec (invoke z r l k) s) z k.out.length =
      if s z then S.eval (read s l) [] else [] := by
  rw [invoke,exec_append,finish_run _ h,exec_append,exec_below (show z < r by omega),
    copy_keep _ (Or.inl (by omega)),exec_move]
  have w := hk.run (read s l) [] _ hm.symm (by
    rw [hm,hn]
    exact copy_init s e (by omega))
  rw [←w]
  rfl

end ExpLUTSaved.Uniform.Depth
