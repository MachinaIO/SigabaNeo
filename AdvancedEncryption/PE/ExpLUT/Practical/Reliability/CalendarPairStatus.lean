import PE.ExpLUT.Practical.Reliability.CalendarPayload
import PE.ExpLUT.Practical.Reliability.CalendarGadgetWord

/-! Realize the paired job status from native words. Show that every second draw uses the first accepted lift and status 3 is unreachable on a live path. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Bus
open IntegerTable
set_option maxRecDepth 2700

theorem first_hit {α : Type} {n : ℕ} (f : Fin n → Option α) (i : Fin n) {x : α}
    (h : f i = some x) (old : ∀ j : Fin n, j < i → f j = none) :
    Extension.first n f = some x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [Extension.first]
    cases i using Fin.cases with
    | zero => rw [h]
    | succ i =>
      rw [old 0 (Fin.succ_pos i)]
      exact ih _ i h (fun j hj => old j.succ (Fin.succ_lt_succ_iff.mpr hj))

namespace Gadget
open Twin
variable (l : List Packet) (v : Compact.R calendar) (j : ℕ) (i : Twin.Lane)

def lowParams := Job.parameters v (lo i) empty
def highParams (z : ℤ) := Job.parameters v (hi i) (GPV.write (lo i) empty z)

def sourceA (u : ℕ) := Lookup.probe (lowParams v i) l (Twin.base j i+3*u)
def sourceB (z : ℤ) (u : ℕ) := Lookup.probe (highParams v i z) l (Twin.base j i+384+3*u)

def Past (u : ℕ) := ∀ a : ℕ, a < u → sourceA l v j i a = some none

theorem begin : Past l v j i 0 := fun _ h => (Nat.not_lt_zero _ h).elim

theorem first_success {u : ℕ} (hu : u < 128) (hp : Past l v j i u) {t : ℤ}
    (he : sourceA l v j i u = some (some t)) :
    Lookup.read (lowParams v i) l (Twin.base j i) 128 = some t := by
  apply first_hit _ (⟨u,hu⟩ : Fin 128)
  · exact congrArg Option.join he
  · intro a ha
    exact congrArg Option.join (hp a ha)

/-- Status 1 and 2 identify the selected draw. The separate arithmetic
error corresponds to PairCoins.retry being left at its initializer 3. -/
inductive Response where
  | arithmetic
  | one
  | two
  | done (x y : ℤ)

def code : Response → ℕ
  | .arithmetic => 3
  | .one => 1
  | .two => 2
  | .done _ _ => 0

abbrev Result := Option (Option ℤ)

def interpret (a : Option Result) (b : ℤ → Option Result) :=
  match a with
  | some (some none) => Response.one
  | some (some (some t)) =>
    match b t with
    | some (some none) => Response.two
    | some (some (some y)) => Response.done t y
    | _ => Response.arithmetic
  | _ => Response.arithmetic

def kernel (v : Compact.R calendar) (i : Twin.Lane) (m : Heap) (lane : ℕ) :=
  interpret (readThree m (lane*6) (lowParams v i))
    (fun t => readThree m (lane*6+3) (highParams v i t))

def action (u w : ℕ) : Response → Batch.Action (ℕ × ℕ) Z
  | .arithmetic => .abort
  | .one => .again (u+1,w)
  | .two => .again (u,w+1)
  | .done t a => .done (t,a)

theorem low_past {u : ℕ} (hp : Past l v j i u)
    (he : sourceA l v j i u = some none) : Past l v j i (u+1) := by
  intro k hk
  by_cases h : k = u
  · rw [h];exact he
  · exact hp k (by omega)

theorem decide_status {u w : ℕ} (hu : u < 128) (hw : w < 128)
    (a : ℕ → Result) (b : ℤ → ℕ → Result)
    (x : Option Result) (y : ℤ → Option Result)
    (hx : x = some (a u)) (hy : ∀ t, y t = some (b t w))
    (ha : (a u).isSome) (hb : ∀ t, a u = some (some t) → (b t w).isSome) :
    code (interpret x y) ≤ 2 ∧
      action u w (interpret x y) =
        Batch.pair (fun k => (a k).join)
          (fun t k => (b t k).join.map (fun v => (t,v))) (u,w) ∧
      (interpret x y = .one → a u = some none) := by
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp ha
  have hs : ¬(u ≥ 128 ∨ w ≥ 128) := by omega
  simp only [hx,hz,Batch.pair,hs,ite_false,Option.join_some]
  cases z with
  | none => exact ⟨show 1 ≤ 2 by decide,rfl,fun _ => rfl⟩
  | some t =>
    obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp (hb t hz)
    simp only [interpret,hy,hq,Option.join_some]
    cases q <;> simp [code,action]

theorem response {u w lane : ℕ} (hl : j+calendar.n*calendar.tau*384 ≤ l.length)
    (hu : u < 128) (hw : w < 128) (hp : Past l v j i u) {m : Heap}
    (rep : (Region.pair j lanes).represents l m lane (rank i) (Region.pairTimes u w)) :
    let a := kernel v i m lane
    code a ≤ 2 ∧ action u w a = process l v j i (u,w) ∧
      (a = .one → Past l v j i (u+1)) := by
  have hg := valid_jobs l v j i hl
  have hs := Region.payload_pair i rep (lowParams v i) (highParams v i 0)
  have h := decide_status hu hw (sourceA l v j i) (sourceB l v j i)
    (readThree m (lane*6) (lowParams v i))
    (fun t => readThree m (lane*6+3) (highParams v i t)) hs.1
    (fun t => (Region.payload_pair i rep (lowParams v i) (highParams v i t)).2)
    (hg.1 ⟨u,hu⟩) (fun t ht => hg.2 t (first_success l v j i hu hp ht) ⟨w,hw⟩)
  exact ⟨h.1,h.2.1,fun h₁ => low_past l v j i hp (h.2.2 h₁)⟩

#print axioms first_success
#print axioms response
end Gadget
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
