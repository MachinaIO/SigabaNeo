import PE.ExpLUT.Practical.CircuitUniformKeyCandidate

/-! Nested retry selection, including the post-triple signed cutoff.
The first extension candidates precede the anchor region. Every extra
candidate follows that region at its own fixed physical address. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FinitePE PreimageSampling SpectralSampler
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.EncNet (Frame)
variable {p : Params} {J : InputData p} {f : BlockSampler.Factors}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}
variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)
  (z : BlockSampler.Initialized J.profile f) {A : S → Input p}
open ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.Uniform.SetupNet (small large)
variable {K : S → PK p} {T : S → Trap p} {F : S → BP p} {X : S → Key p}
open CoinLoader.Gates Cslib.Probability
variable {a : Extension.Profile}
namespace Indexed
variable {x y w : S → Extension.Word}

def rejectCost (k : ℕ) := (k+1)*5+(k+1)*4+1
def slotCost (p : Params) (k : ℕ) :=
  firstCost 128 (tripleCost k) ((k+1)*3+(k+1)*3) +
    (rejectCost (k+1)+(0+toMod (k+1) (small p)))+1
def extCost (p : Params) (k r : ℕ) :=
  rows (Extension.slots p) (firstCost (r+1) (slotCost p k) (choiceCost (small p)))

def acceptCut {z : S → ℤ} (d : I k G z) (b : ℕ) (l : b < 2^k) :
    Σ H, Plan G H (rejectCost k) ×' Known H (fun t => decide ((z t).natAbs ≤ b)) := by
  obtain ⟨_,s,v⟩ := Net.add d.pos d.neg (d.p.add d.nbound)
  obtain ⟨_,r,w⟩ := less (wc b) v ((show Net.Fits (fun _ : S => b) k from fun _ => l).pad
    (Nat.le_succ _)) (d.p.add d.nbound)
  obtain ⟨_,u,y⟩ := gate w (kc false) (fun i _ => !i)
  refine ⟨_,(s.seq r).seq u,?_⟩
  convert y using 1
  funext t
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  omega

def sliced (d : Bits G m c) (i : ℕ) (s : i+n ≤ m) :
    Bits G n (fun t => List.ofFn (Extension.slice (c t) i n)) := by
  refine ⟨by simp,?_⟩
  intro j hj
  simp only [List.getElem?_ofFn,dite_eq_left hj,Option.getD_some,Extension.slice,
    List.getD_eq_getElem?_getD]
  exact d.2 _ (by omega)

def rawSlot (a : Extension.Profile) {b : S → BitString Extension.width}
    (d : Bits G Extension.width (fun t => List.ofFn (b t))) :
    Build G (firstCost 128 (tripleCost (span a)) ((span a+1)*3+(span a+1)*3))
      (I (span a+1)) (fun t => Extension.layer (Extension.one a) 128 (b t)) := by
  unfold Extension.layer
  apply firstNet sti (fun _ => ⟨_,iconst 0 (by simp)⟩)
    (fun {_ _ _ _} h u v => iMux h u v)
  intro i D e
  apply attempt
  have p := blockBits (m := 128) (n := 192) (d.up e) i
  have eq (t : S) : BitString.ofList (128*192) (List.ofFn (b t)) = b t := by
    funext j
    simp [BitString.ofList,List.getD,show j.val < Extension.width from j.isLt]
    rfl
  simp only [eq] at p
  exact p

include h
def slot (a : Extension.Profile) {b : S → BitString Extension.width}
    (d : Bits G Extension.width (fun t => List.ofFn (b t))) :
    Build G (slotCost p (span a)) Z
      (fun t => Extension.readCandidate a (Extension.encode p) (b t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  simp only [Extension.readCandidate,Extension.applyCut,bind]
  apply Build.bind (rawSlot a d) sz
  intro D _ y w
  have l : a.cutoff < 2^(span a+1) := Nat.size_le.mp (by unfold span; omega)
  obtain ⟨_,s,r⟩ := acceptCut w a.cutoff l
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

def slots (a : Extension.Profile) (g r : ℕ)
    (d : Bits G (Extension.tapeBits (Extension.slots p) g r) c) :
    Build G (extCost p (span a) r) (Vec (Extension.slots p) Z) (fun t =>
      (Extension.indexed a (Extension.encode p) (Extension.slots p) g r (c t)).1) := by
  simp only [Extension.indexed]
  apply collect sz
  intro i D e
  apply firstNet sz (fun _ => ⟨_,zc 0⟩) (coefficientSelect h)
  intro j E l
  apply slot h
  apply sliced (d.up (e.trans l))
  have b := Nat.mul_le_mul_right Extension.width i.isLt
  have q := Nat.mul_le_mul_right (Extension.slots p*Extension.width) j.isLt
  rw [Nat.succ_mul] at b q
  unfold Extension.offset Extension.tapeBits
  split <;> omega

omit h in
def inflate {v : S → Fin (Extension.slots p) → ZMod p.q}
    (w : Vec (Extension.slots p) Z G v) :
    KeyW p G (fun t => Extension.inflate p (v t)) := by
  intro j
  by_cases l : j.val < p.W*p.mB
  · simp only [Extension.inflate,dite_eq_left l]
    exact fun _ => zc 0
  simp only [Extension.inflate,dite_eq_right l]
  exact fun i => w (Extension.indexOf p j l i)

end Indexed
end
end ExpLUTSaved.Uniform.KeyNet
