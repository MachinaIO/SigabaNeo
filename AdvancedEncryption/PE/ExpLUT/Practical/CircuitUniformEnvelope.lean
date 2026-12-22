import PE.ExpLUT.Practical.CircuitUniformPipeline

/-! A selectable extension distribution. Only the three public integers are
input. The circuit generates the reciprocal, 48 starts, all envelope
weights, and all inverse-CDF thresholds. The step may be zero and the
reciprocal may underflow. -/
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

def len (k : ℕ) := 64+k
def wide (k : ℕ) := len k+7
structure Spec (k : ℕ) where
  a : Extension.Profile
  step : a.step < 2^len k
  limit : a.cutoff < 2^len k

def cap (a : Extension.Profile) := min a.raw (2^129)

theorem cap_lt (a : Extension.Profile) : cap a < 2^130 :=
  (min_le_right _ _).trans_lt (by decide : (2:ℕ)^129 < 2^130)

theorem div_cap (a : Extension.Profile) : Extension.unit^2 / cap a = a.inv := by
  unfold cap Extension.Profile.inv
  by_cases l : a.raw ≤ 2^129
  · rw [min_eq_left l]
  have e : Extension.unit^2 < 2^129 := by unfold Extension.unit; decide
  rw [min_eq_right (le_of_not_ge l),Nat.div_eq_of_lt e,Nat.div_eq_of_lt (e.trans (lt_of_not_ge l))]

theorem inv_lt (a : Extension.Profile) : a.inv < 2^129 :=
  (Nat.div_le_self _ _).trans_lt (by unfold Extension.unit; decide)

theorem start_lt (s : Spec k) (i : Fin 48) : s.a.start i < 2^wide k := by
  have h := Nat.mul_le_mul_right s.a.step (show i.val/2 ≤ 48 by omega)
  have l := s.step
  rw [wide,pow_add,Extension.Profile.start]
  omega

variable {A : S → Spec k}
structure Input (G : Ctx S) (A : S → Spec k) where
  raw : Word G (fun t => cap (A t).a)
  step : Word G (fun t => (A t).a.step)
  limit : Word G (fun t => (A t).a.cutoff)

def Input.inc (x : Input G A) (e : G ≼ₛ H) : Input H A :=
  ⟨fun i => (x.raw i).inc e,fun i => (x.step i).inc e,fun i => (x.limit i).inc e⟩

def inverse (x : Input G A) :
    Σ H, Plan G H (divN 130) ×' Word H (fun t => (A t).a.inv) := by
  have l : Net.Fits (fun _ : S => Extension.unit^2) 130 := fun _ => by dsimp only; unfold Extension.unit; decide
  obtain ⟨_,p,w⟩ := divNat (wc _) x.raw l (fun _ => cap_lt _)
  simp only [div_cap] at w
  exact ⟨_,p,w⟩

def startFee (k : ℕ) := 6*((6+len k)*8)+wide k*5
def start (x : Input G A) (i : Fin 48) :
    Σ H, Plan G H (startFee k) ×' Word H (fun t => (A t).a.start i) := by
  have h : Net.Fits (fun _ : S => i.val/2) 6 := fun _ => by dsimp only; omega
  have l : Net.Fits (fun t => (A t).a.step) (len k) := fun t => (A t).step
  obtain ⟨_,p,w⟩ := Net.mul (wc _) x.step h l
  have g : Net.Fits (fun t => i.val/2*(A t).a.step + i.val%2) (wide k) :=
    fun t => start_lt (A t) i
  obtain ⟨_,q,z⟩ := Net.add w (wc (i.val%2)) g
  exact ⟨_,p.seq q,z⟩

def envFee (k : ℕ) := wide k*((wide k+129)*8)+CDT.massCost (wide k+129)
def envelope (i : Fin 48) (w : Word G (fun t => (A t).a.start i))
    (v : Word G (fun t => (A t).a.inv)) :
    Σ H, Plan G H (envFee k) ×' Word H (fun t => (A t).a.env i) := by
  have f : Net.Fits (fun t => (A t).a.start i) (wide k) := fun t => start_lt (A t) i
  have g : Net.Fits (fun t => (A t).a.inv) 129 := fun _ => inv_lt _
  obtain ⟨_,p,q⟩ := Net.mul w v f g
  obtain ⟨_,r,s⟩ := Draw.mass_net param q (f.mul g) (by omega)
  simp only [Extension.Profile.env,mass_eq]
  exact ⟨_,p.seq r,s⟩

structure Row (G : Ctx S) (A : S → Spec k) (i : Fin 48) where
  offset : Word G (fun t => (A t).a.start i)
  env : Word G (fun t => (A t).a.env i)

def Row.inc {i : Fin 48} (x : Row G A i) (e : G ≼ₛ H) : Row H A i :=
  ⟨fun j => (x.offset j).inc e,fun j => (x.env j).inc e⟩

def rowFee (k : ℕ) := 48*(startFee k+envFee k)
def rows (x : Input G A) (v : Word G (fun t => (A t).a.inv)) :
    Σ H, Plan G H (rowFee k) ×' ∀ i, Row H A i := by
  apply many (fun i D => Row D A i) (fun _ _ _ e x => x.inc e)
  intro i D e
  obtain ⟨_,p,w⟩ := start (x.inc e) i
  obtain ⟨_,q,y⟩ := envelope (A := A) i w (fun j => (v j).inc (e.trans p.sub))
  exact ⟨_,p.seq q,w.up q,y⟩

end Adjustable
end ExpLUTSaved.Uniform
