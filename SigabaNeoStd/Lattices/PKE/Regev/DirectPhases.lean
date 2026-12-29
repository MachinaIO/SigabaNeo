import SigabaNeoStd.Circuit.Direct.Frames
import SigabaNeoStd.Circuit.Direct.CoinStream
import SigabaNeoStd.Lattices.PKE.Regev.DirectProtocol

/-! Direct control circuits for the two randomized Regev programs. Each
driver takes a terminal circuit. The only remaining hypothesis concerns
the returned word after all replies have arrived. -/
namespace SigabaNeo.Lattices.PKE.Regev
open SigabaNeo.Circuit SigabaNeo.Circuit.Direct Circuit.Ops Direct.Block
open Regev.Math (dim width rows noise)
set_option autoImplicit false

def keyRequest (flip : Bool) (k : Nat) : Driver := request (0 : Fin 2) k (suffix flip k)

theorem keyRequest_emits (x : List Bool) (r : Replies) (k : Nat) (hr : r.length = k) :
    (keyRequest (coinValue 0) k).Emits ([x] ++ coinFrames r)
      (.inr (.inr (0,r.map coinValue)) : Event 2) :=
  request_emits _ _ _ _ _ (by simp [hr]) (fun i hi => suffix_bit [x] r k i hr hi)

def encPhases (k : Nat) (out : Driver) : Driver :=
  Driver.phases 2 (encRequest k) (Driver.phases (2+rows k) (draw 1) out)

theorem enc_phases_correct (k : Nat) (out : Driver)
    (finish : ∀ x y (rs : Replies), rs.length = rows k →
      out.Emits ([x,y] ++ coinFrames rs) (.inl (encOutput k x y (rs.map coinValue)) : Event 2)) :
    (encPhases k out).controller.Implements (prog k "Enc") := by
  apply enc_from_phases
  · intro x
    refine Eq.trans ?_ (encRequest_emits k x).read.symm
    apply Driver.Emits.read
    apply Driver.phases_emits
    exact encRequest_emits k x
  · intro x y rs hr
    apply Driver.phases_emits
    rw [ite_eq_right (by simp)]
    apply Driver.phases_emits
    rw [ite_eq_left (by simp [coinFrames];omega)]
    exact draw_emits _ _
  · intro x y rs hr
    apply Driver.phases_emits
    rw [ite_eq_right (by simp)]
    apply Driver.phases_emits
    rw [ite_eq_right (by simp [coinFrames];omega)]
    exact finish x y rs hr

def keyPhases (flip : Bool) (k : Nat) (out : Driver) : Driver :=
  Driver.phases (1+k) (draw 1) <|
  Driver.phases (2+k) (keyRequest flip k) <|
  Driver.phases (2+k+dim k*width k+rows k*(noise k+noise k)) (draw 1) out

theorem key_phases_correct (k : Nat) (out : Driver)
    (finish : ∀ x (r : Replies) y (s e : Replies), r.length = k → s.length = dim k * width k →
      e.length = rows k * (noise k + noise k) →
      out.Emits (((([x] ++ coinFrames r) ++ [y]) ++ coinFrames s) ++ coinFrames e)
        (.inl (keyOutput k (r.map coinValue) y (s.map coinValue) (e.map coinValue)) : Event 2)) :
    (keyPhases (coinValue 0) k out).controller.Implements (prog k "KeyGen") := by
  apply key_from_phases
  · intro x r hr
    apply Driver.phases_emits
    rw [ite_eq_left (by simp [coinFrames];omega)]
    exact draw_emits _ _
  · intro x r hr
    apply Driver.phases_emits
    rw [ite_eq_right (by simp [coinFrames];omega)]
    apply Driver.phases_emits
    rw [ite_eq_left (by simp [coinFrames];omega)]
    exact keyRequest_emits x r k hr
  · intro x r y hr s hs
    apply Driver.phases_emits
    rw [ite_eq_right (by simp [coinFrames,hr];omega)]
    apply Driver.phases_emits
    rw [ite_eq_right (by simp [coinFrames,hr];omega)]
    apply Driver.phases_emits
    rw [ite_eq_left (by simp [coinFrames,hr];omega)]
    exact draw_emits _ _
  · intro x r y s hr hs e he
    apply Driver.phases_emits
    rw [ite_eq_right (by simp [coinFrames,hr];omega)]
    apply Driver.phases_emits
    rw [ite_eq_right (by simp [coinFrames,hr];omega)]
    apply Driver.phases_emits
    rw [ite_eq_left (by simp [coinFrames,hr,hs];omega)]
    exact draw_emits _ _
  · intro x r y s e hr hs he
    apply Driver.phases_emits
    rw [ite_eq_right (by simp [coinFrames,hr];omega)]
    apply Driver.phases_emits
    rw [ite_eq_right (by simp [coinFrames,hr];omega)]
    apply Driver.phases_emits
    rw [ite_eq_right (by simp [coinFrames,hr,hs,he];omega)]
    exact finish x r y s e hr hs he

end SigabaNeo.Lattices.PKE.Regev
