import PE.ExpLUT.Practical.CircuitUniformDevicePrefix
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM
open Virtual (Rule)
variable {k n m r : ℕ} {S : Type}

namespace Device
open Virtual (Certified)
variable {A B : Type} {E : A ↪ List Bool} {F : B ↪ List Bool} {f : A × B → List Bool}
  {c e u v : ℕ}

theorem numbered {t : MultiTapeTM k Bool S} [Finite S] (i : S ≃ Fin n)
    (w : Certified t c e u v E F f) :
    Certified (pack i t.q₀ t.tr).model c e u v E F f := by
  constructor
  · intro a b j h
    have r := w.exact_run a b j h
    rw [Virtual.staged,Virtual.law] at r ⊢
    rw [←ofTM,pack_run,normalize]
    exact r
  · exact w.limit

theorem obtain_device (a : Pipeline (encPair E F) f) :
    ∃ (d : Device) (c e u v : ℕ), Certified d.model c e u v E F f := by
  obtain ⟨k,S,finite,t,c,e,u,v,w⟩ := Virtual.specialize a
  exact ⟨_,_,_,_,_,numbered (Finite.equivFin S) w⟩

theorem transfer {d : Device} {p x b : List Bool} {s : Stage}
    (w : Tables.Result (Virtual.staged d.model c e p) x b s) :
    Tables.Result (d.staged p c e) x b s :=
  ⟨fun _ => deterministic _ _,fun n h => (d.exact _ _ _ n _).trans (w.build n h),
   w.correct,w.replay⟩

end Device
end ExpLUTSaved.Uniform
