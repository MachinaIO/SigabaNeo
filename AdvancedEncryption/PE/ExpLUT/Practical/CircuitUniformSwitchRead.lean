import PE.ExpLUT.Practical.CircuitUniformSwitchLeaf

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Switch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

open Turing.MultiTapeTM
open Wiring (Tick Script Field get getCode send right left mark mark_read)
variable {i j n r m t k u : ℕ} {x y z o : List Bool}

variable {p q : Code}

def fork (p q : Code) : Code := branch p.length :: (p ++ q)

theorem route (b : Bool) (v : Accepts (if b then q else p) x y) :
    Accepts (fork p q) (b :: x) y := by
  intro a i _ e l r n hn
  have hi : i < a.length := by
    have w := congrArg List.length e
    simp only [List.length_drop,List.length_cons] at w
    omega
  have h : a[i]? = some b := by simpa [List.head?_drop] using congrArg List.head? e
  have u : a.drop (i+1) = x := by rw [←List.drop_drop,e]; rfl
  simp only [fork,List.length_cons,List.length_append] at hn
  cases n with
  | zero => omega
  | succ n =>
    let z := branch p.length
    let s := l ++ z :: (p ++ (q ++ r))
    have w : (decode s l.length a[i]? z).apply (cfg s a l.length i []) =
        cfg s a (l.length+1+(if b then p.length else 0)) (i+1) [] := by
      rw [h]
      apply Cfg.ext
      · rfl
      · exact head_step hi
      · exact funext fun i => Fin.elim0 i
      · exact funext fun i => Fin.elim0 i
      · rfl
    dsimp only [fork]
    rw [List.cons_append,List.append_assoc p,runFrom,Function.iterate_succ_apply,
      fetch _ _ _ hi.le,w]
    cases b with
    | false =>
      have d := v a (i+1) hi u (l++[z]) (q++r) n (by simp; omega)
      dsimp only at d
      rw [List.append_assoc l,List.singleton_append,
        show (l++[z]).length = l.length+1 by simp] at d
      exact d
    | true =>
      have d := v a (i+1) hi u (l++(z::p)) r n (by simp; omega)
      dsimp only at d
      rw [List.append_assoc l,List.cons_append,
        show (l++(z::p)).length = l.length+1+p.length by simp; omega] at d
      exact d

def pairRead (F : Bool × Bool → Code) :=
  fork (fork (F (false,false)) (F (false,true))) (fork (F (true,false)) (F (true,true)))

theorem pair_ok {F : Bool × Bool → Code} (b : Bool × Bool) (v : Accepts (F b) x y) :
    Accepts (pairRead F) (b.1 :: b.2 :: x) y := by
  rcases b with ⟨_|_,_|_⟩ <;> apply route <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
    apply route <;> exact v

def choose (n : ℕ) (F : ℕ → Code) : Code :=
  (List.range (n+1)).flatMap (fun i => branch (F i).length :: F i) ++ [stop]

def counter (n : ℕ) (x : List Bool) := List.replicate n true ++ false :: x

theorem choose_ok {F : ℕ → Code} (h : i ≤ n) (v : Accepts (F i) x y) :
    Accepts (choose n F) (counter i x) y := by
  induction n generalizing F i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [show choose 0 F = fork (F 0) [stop] by
      simp [choose,fork,show List.range 1 = [0] by rfl]]
    exact route false v
  | succ n ih =>
    have w : choose (n+1) F = fork (F 0) (choose n (fun j => F (j+1))) := by
      unfold choose fork
      rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,List.cons_append,
        List.cons_append,List.append_assoc]
    rw [w]
    cases i with
    | zero => exact route false v
    | succ i =>
      rw [counter,List.replicate_succ,List.cons_append]
      exact route true (ih (F := fun j => F (j+1)) (i := i) (by omega) v)

end ExpLUTSaved.Uniform.Switch
