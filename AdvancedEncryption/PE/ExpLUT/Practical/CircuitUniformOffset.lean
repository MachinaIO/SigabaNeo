import PE.ExpLUT.Practical.CircuitUniformThresholds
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
variable {A : S → Spec k} {x y w : S → Extension.Word}

def scanCost (r n : ℕ) := r*(136*4+n*3)

def pick (v : Table G A) (b : Word G (fun t => (x t).val))
    (payload : S → ℕ → ℕ)
    (source : ∀ i : Fin 48, Word G (fun t => payload t i))
    (l : ∀ t i, i < 48 → payload t i < 2^n) (r : ℕ) (hr : r < 48) :
    Σ H, Plan G H (scanCost r n) ×'
      Word H (fun t => payload t (Extension.locate (A t).a (x t) r)) := by
  induction r with
  | zero => exact ⟨_,Plan.nil.weaken (Nat.zero_le _),source 0⟩
  | succ r ih =>
    obtain ⟨_,e,z⟩ := ih (by omega)
    have xb : Net.Fits (fun t => (x t).val) 64 := fun t => (x t).isLt
    obtain ⟨_,s,y⟩ := less (b.up e) ((v.cut ⟨_,hr⟩).up e) (xb.pad (by decide : 64 ≤ 136))
      (fun t => cut_lt (A t).a ⟨_,hr⟩)
    have h : Net.Fits (fun t => payload t (Extension.locate (A t).a (x t) r)) n := fun t =>
      l _ _ ((locate_le _ _ _).trans_lt (by omega))
    obtain ⟨_,g,w⟩ := mux y (z.up s) ((source ⟨_,hr⟩).up (e.seq s)) h (fun t => l t _ hr)
    refine ⟨_,((e.seq s).seq g).weaken (by unfold scanCost; rw [Nat.succ_mul r]; omega),?_⟩
    convert w using 1
    funext t
    simp only [Extension.locate,apply_ite (payload t),decide_eq_true_eq]

def remFee (k : ℕ) := divN (len k)+64*((64+len k)*8)+subN (64+len k)
def offset (v : Table G A) (b : Word G (fun t => (x t).val)) :
    Σ H, Plan G H (remFee k) ×' Word H (fun t => (x t).val % (A t).a.step) := by
  have f : Net.Fits (fun t => (x t).val) 64 := fun t => (x t).isLt
  have g : Net.Fits (fun t => (A t).a.step) (len k) := fun t => (A t).step
  obtain ⟨_,p,d⟩ := divNat b v.input.step (f.pad (Nat.le_add_right _ _)) g
  have e : Net.Fits (fun t => (x t).val / (A t).a.step) 64 :=
    fun t => (Nat.div_le_self _ _).trans_lt (f t)
  obtain ⟨_,q,y⟩ := Net.mul d (v.input.step.up p) e g
  obtain ⟨_,s,w⟩ := minusNat (b.up (p.seq q)) y (f.pad (Nat.le_add_right _ _)) (e.mul g)
  simp only [Nat.mod_eq_sub_div_mul]
  exact ⟨_,(p.seq q).seq s,w⟩

def magFee (k : ℕ) := scanCost 47 (wide k)+remFee k+(wide k+1)*5
def signFee (k : ℕ) := scanCost 47 1+((wide k+1)*3+(wide k+1)*3)
def weightFee (k : ℕ) := Indexed.weightCost (wide k)
def acceptFee (k : ℕ) := weightFee k+scanCost 47 64+64*(128*8)+128*4
def tripleFee (k : ℕ) := magFee k+(signFee k+acceptFee k)

def magnitude (v : Table G A)
    (b : Word G (fun t => (x t).val)) (d : Word G (fun t => (y t).val)) :
    Σ H, Plan G H (magFee k) ×' Word H (fun t => mag (A t).a (x t) (y t)) ×'
      Net.Fits (fun t => mag (A t).a (x t) (y t)) (wide k+1) := by
  obtain ⟨_,p,r⟩ := pick v (x := x) b (fun t => (A t).a.start) (fun i => (v.row i).offset)
    (n := wide k) (fun t i hi => start_lt (A t) ⟨i,hi⟩) 47 (by decide)
  obtain ⟨_,s,w⟩ := offset (v.inc p.sub) (x := y) (d.up p)
  have l : Net.Fits (fun t => (A t).a.start (bin (A t).a (x t))) (wide k) :=
    fun t => start_lt (A t) ⟨_,(locate_le _ _ 47).trans_lt (by decide)⟩
  have e : Net.Fits (fun t => (y t).val%(A t).a.step) 64 :=
    fun t => (Nat.mod_le _ _).trans_lt (y t).isLt
  have m := l.add (e.pad (by unfold wide len; omega))
  obtain ⟨_,u,j⟩ := Net.add (r.up s) w m
  exact ⟨_,(p.seq s).seq u,j,m⟩

end Adjustable
end ExpLUTSaved.Uniform
