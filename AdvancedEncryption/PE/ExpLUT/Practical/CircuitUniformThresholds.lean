import PE.ExpLUT.Practical.CircuitUniformEnvelope

/-! Build shared prefix sums and all cuts using saturated subtraction and
ordinary natural division, including division by zero. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Adjustable
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.KeyNet.Indexed (bin mag point load triple param mass_eq env_lt locate_le)
open Cslib.Probability
variable {S : Type} {G H : Ctx S} {k m n r u : ℕ} {p : Params}

variable {A : S → Spec k}

theorem prefix_lt (a : Extension.Profile) (j : ℕ) (h : j ≤ 48) :
    Extension.accum a.env j < 2^70 := by
  have e : Extension.accum a.env j ≤ j * 2^64 := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      rw [Extension.accum,Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (env_lt _ _).le
  omega

def Prefix (G : Ctx S) (A : S → Spec k) (j : ℕ) :=
  ∀ i : ℕ, i ≤ j → Word G (fun t => Extension.accum (A t).a.env i)

def prefixSums (v : ∀ i, Row G A i) (j : ℕ) (h : j ≤ 48) :
    Σ H, Plan G H (j*(70*5)) ×' Prefix H A j := by
  induction j with
  | zero =>
    refine ⟨_,Plan.nil.weaken (Nat.zero_le _),?_⟩
    intro i e
    obtain rfl := Nat.eq_zero_of_le_zero e
    exact wc 0
  | succ j ih =>
    obtain ⟨_,p,w⟩ := ih (by omega)
    have f : Net.Fits (fun t => Extension.accum (A t).a.env j + (A t).a.env j) 70 :=
      fun t => prefix_lt _ _ h
    obtain ⟨_,q,y⟩ := Net.add (w j le_rfl) ((v ⟨j,h⟩).env.up p) f
    refine ⟨_,(p.seq q).weaken (by rw [Nat.succ_mul j]),?_⟩
    intro i hi
    by_cases e : i ≤ j
    · exact (w i e).up q
    obtain rfl : i = j+1 := by omega
    exact y

theorem total_lt (a : Extension.Profile) : a.total < 2^70 := prefix_lt a _ le_rfl

theorem num_lt (a : Extension.Profile) (i : Fin 48) :
    Extension.accum a.env i * Extension.unit + (a.total-1) < 2^136 := by
  have := prefix_lt a i i.isLt.le
  have := total_lt a
  unfold Extension.unit
  omega

theorem cut_lt (a : Extension.Profile) (i : Fin 48) :
    a.cut i < 2^136 := (Nat.div_le_self _ _).trans_lt (num_lt _ i)

def cutFee := 70*((70+65)*8)+136*5+divN 136
def cuts (v : Prefix G A 48) :
    Σ H, Plan G H (subN 70+48*cutFee) ×'
      ∀ i : Fin 48, Word H (fun t => (A t).a.cut i) := by
  have l : Net.Fits (fun t => (A t).a.total) 70 := fun _ => total_lt _
  have one : Net.Fits (fun _ : S => 1) 70 := fun _ => by dsimp only; decide
  obtain ⟨D,p,w⟩ := minusNat (v 48 le_rfl) (wc _) l one
  let W (i : Fin 48) (D : Ctx S) := Word D (fun t => (A t).a.cut i)
  have step (i : Fin 48) (E : Ctx S) (e : D ≼ₛ E) :
      Σ H, Plan E H cutFee ×' W i H := by
    have f : Net.Fits (fun t => Extension.accum (A t).a.env i) 70 :=
      fun _ => prefix_lt _ _ i.isLt.le
    have g : Net.Fits (fun _ : S => Extension.unit) 65 :=
      fun _ => by dsimp only; unfold Extension.unit; decide
    have y : Net.Fits (fun t => Extension.accum (A t).a.env i * Extension.unit + ((A t).a.total-1))
        136 := fun _ => num_lt _ i
    obtain ⟨_,q,b⟩ := Net.mul (fun j => (v i i.isLt.le j).inc (p.sub.trans e)) (wc _) f g
    obtain ⟨_,r,u⟩ := Net.add b (fun j => (w j).inc (e.trans q.sub)) y
    obtain ⟨_,s,a⟩ := divNat u (fun j => (v 48 le_rfl j).inc
      ((p.sub.trans e).trans (q.seq r).sub)) y (l.pad (by decide))
    exact ⟨_,(q.seq r).seq s,a⟩
  obtain ⟨_,q,x⟩ := many W (fun _ _ _ e x i => (x i).inc e) step
  exact ⟨_,p.seq q,x⟩

structure Table (G : Ctx S) (A : S → Spec k) where
  input : Input G A
  inv : Word G (fun t => (A t).a.inv)
  row : ∀ i, Row G A i
  cut : ∀ i : Fin 48, Word G (fun t => (A t).a.cut i)

def Table.inc (w : Table G A) (e : G ≼ₛ H) : Table H A :=
  ⟨w.input.inc e,fun i => (w.inv i).inc e,fun i => (w.row i).inc e,fun i j => (w.cut i j).inc e⟩

def initFee (k : ℕ) := divN 130 + rowFee k + 48*(70*5) + (subN 70+48*cutFee)
def prepare (x : Input G A) : Σ H, Plan G H (initFee k) ×' Table H A := by
  obtain ⟨_,p,v⟩ := inverse x
  obtain ⟨_,q,r⟩ := rows (x.inc p.sub) v
  obtain ⟨_,s,y⟩ := prefixSums r 48 le_rfl
  obtain ⟨_,u,z⟩ := cuts y
  have l := ((p.seq q).seq s).seq u
  exact ⟨_,l,x.inc l.sub,v.up ((q.seq s).seq u),fun i => (r i).inc (s.seq u).sub,z⟩

end Adjustable
end ExpLUTSaved.Uniform
