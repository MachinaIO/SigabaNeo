import PE.ExpLUT.Practical.CircuitUniformCandidate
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
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Moving ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.Uniform.SetupNet (small)
open FinitePE PreimageSampling SpectralSampler
open ExpLUTSaved.Uniform.KeyNet.Indexed (sliced inflate rejectCost)
open SigabaNeo.Lattices Compact
variable (h : FinitePE.Fits p) {c : S → List Bool}

def slotCost (p : Params) (k : ℕ) :=
  firstCost 128 (tripleFee k) ((wide k+1)*3+(wide k+1)*3) +
    (rejectCost (wide k+1)+(0+toMod (wide k+1) (small p)))+1
def slotFees (p : Params) (k r : ℕ) :=
  RingNet.rows (Extension.slots p) (firstCost (r+1) (slotCost p k) (choiceCost (small p)))

def acceptCut {b : S → ℕ} {z : S → ℤ} (d : I k G z) (w : Word G b) (l : Net.Fits b k) :
    Σ H, Plan G H (rejectCost k) ×' Known H (fun t => decide ((z t).natAbs ≤ b t)) := by
  obtain ⟨_,s,v⟩ := Net.add d.pos d.neg (d.p.add d.nbound)
  obtain ⟨_,r,w⟩ := less (w.up s) v (l.pad
    (Nat.le_succ _)) (d.p.add d.nbound)
  obtain ⟨_,u,y⟩ := gate w (kc false) (fun i _ => !i)
  refine ⟨_,(s.seq r).seq u,?_⟩
  convert y using 1
  funext t
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  omega

def rawSlot (v : Table G A) {b : S → BitString Extension.width}
    (d : Bits G Extension.width (fun t => List.ofFn (b t))) :
    Build G (firstCost 128 (tripleFee k) ((wide k+1)*3+(wide k+1)*3))
      (I (wide k+1)) (fun t => Extension.layer (Extension.one (A t).a) 128 (b t)) := by
  unfold Extension.layer
  apply firstNet sti (fun _ => ⟨_,iconst 0 (by simp)⟩)
    (fun {_ _ _ _} h u v => iMux h u v)
  intro i D e
  apply attempt (v.inc e)
  have p := blockBits (m := 128) (n := 192) (d.up e) i
  have eq (t : S) : BitString.ofList (128*192) (List.ofFn (b t)) = b t := by
    funext j
    simp [BitString.ofList,List.getD,show j.val < Extension.width from j.isLt]
    rfl
  simp only [eq] at p
  exact p

include h
def slot (v : Table G A) {b : S → BitString Extension.width}
    (d : Bits G Extension.width (fun t => List.ofFn (b t))) :
    Build G (slotCost p k) Z
      (fun t => Extension.readCandidate (A t).a (Extension.encode p) (b t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  simp only [Extension.readCandidate,Extension.applyCut,bind]
  apply Build.bind (rawSlot v d) sz
  intro D e y w
  have l : Net.Fits (fun t => (A t).a.cutoff) (len k) := fun t => (A t).limit
  obtain ⟨_,s,r⟩ := acceptCut w (v.inc e).input.limit (l.pad (by unfold wide; omega))
  obtain ⟨_,u,v⟩ := castI h.qBits (iv w) _ s.sub
  refine ⟨_,s.seq u,?_,_,v,?_⟩
  · convert r.up u using 1
    funext t
    dsimp only
    split
    · next e => exact (decide_eq_false (not_le.mpr e)).symm
    · next e => exact (decide_eq_true (le_of_not_gt e)).symm
  intro t
  dsimp only
  split <;> simp [Extension.encode]

def slots (v : Table G A) (g r : ℕ)
    (d : Bits G (Extension.tapeBits (Extension.slots p) g r) c) :
    Build G (slotFees p k r) (Vec (Extension.slots p) Z) (fun t =>
      (Extension.indexed (A t).a (Extension.encode p) (Extension.slots p) g r (c t)).1) := by
  simp only [Extension.indexed]
  apply collect sz
  intro i D e
  apply firstNet sz (fun _ => ⟨_,zc 0⟩) (coefficientSelect h)
  intro j E l
  apply slot h (v.inc (e.trans l))
  apply sliced (d.up (e.trans l))
  have b := Nat.mul_le_mul_right Extension.width i.isLt
  have q := Nat.mul_le_mul_right (Extension.slots p*Extension.width) j.isLt
  rw [Nat.succ_mul] at b q
  unfold Extension.offset Extension.tapeBits
  split <;> omega

def totalCost (p : Params) (k r u : ℕ) := slotFees p k r+(u+checkedCost p+1)+1
@[macro_inline] def readKey (v : Table G A) {g r : ℕ}
    {post : S → Key p → List Bool → Option (Fin p.W → Column p)}
    (d : Bits G (Extension.tapeBits (Extension.slots p) g r) c)
    (j : ∀ D, G ≼ₛ D → ∀ x, KeyW p D x → ∀ b, Bits D g b →
      Build D u (Vec p.W (Col p)) (fun t => post t (x t) (b t))) :
    Build G (totalCost p k r u) (KeyW p) (fun t =>
      Extension.readKey (A t).a (Extension.encode p) (Extension.slots p) g r
        (fun v b => (post t (Extension.inflate p v) b).bind (checkedKey (Extension.inflate p v))) (c t)) := by
  simp only [Extension.readKey]
  apply Build.bind (slots h v g r d) sKey
  intro D e v x
  have l : Extension.slots p * Extension.width + g ≤ Extension.tapeBits (Extension.slots p) g r := by
    unfold Extension.tapeBits
    rw [Nat.succ_mul r]
    omega
  have w := inflate x
  apply Build.bind (j D e _ w _ ((sliced d _ l).up e)) sKey
  intro E i y b
  exact checkedNet h (sKey i w) b

end Adjustable
end ExpLUTSaved.Uniform
