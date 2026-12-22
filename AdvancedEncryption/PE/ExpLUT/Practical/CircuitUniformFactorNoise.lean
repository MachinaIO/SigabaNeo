import PE.ExpLUT.Practical.CircuitUniformFactorSample

/-! The zero-total branch must be generated as a gate decision because
the multiplier bank now varies with the public bit string. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Variable
open ExpLUTSaved.CDT
open ExpLUTSaved.Uniform.KeyNet ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
open ExpLUTSaved.Uniform.Moving
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m k r u v : ℕ} {x : S → ℤ} {i o : S → ℕ}
  {F : S → BlockSampler.Factors}

open BlockSampler
variable (B : Noise.Config) {D : Ctx S} {coin : S → List Bool}
def config (f : BlockSampler.Factors) : Noise.Config := {B with factors := f}

def fee :=
  let k := shift (Noise.params B)
  totalK k+72*4+batchK k 128+Noise.cutCost (Noise.size B)+Noise.size B*3

def codeNet (bank : Bank D F) (h : Bus D m coin) (i : ℕ)
    (hi : B.sigma ≠ 0 → i+db ≤ m) :
    Σ H, Plan D H (fee B) ×' Word H (fun t => Noise.code (config B (F t)) (coin t) i) := by
  by_cases hz : B.sigma = 0
  · have hz' (t : S) : (config B (F t)).sigma = 0 := hz
    refine ⟨_,Plan.nil.weaken (Nat.zero_le _),?_⟩
    convert wc (G := D) 2 using 1
    funext t
    rw [Noise.code,ite_eq_left (hz' t)]
  let A := Noise.params B
  let Y := fun t => Noise.params (config B (F t))
  have zero : Frac D (fun _ => 0) := by simp [Frac]; exact wc _
  obtain ⟨_,p,y⟩ := totalNet A bank (k := shift A) le_rfl zero (bins A) (Finset.Subset.refl _)
  have y' : Word _ (fun t => total (Y t)) := y
  have l : Fits (fun t => total (Y t)) 72 := fun t => total_lt _
  obtain ⟨_,r,d⟩ := less (wc 0) y' (fun _ => by decide) l
  let pr := p.seq r
  obtain ⟨_,u,x⟩ := batchNet A (bank.inc pr.sub) le_rfl (zero.up pr) (h.trans pr.sub) 128 i (hi hz)
  have x' : Word _ (fun t => batch (Y t) 128 i (coin t)) := x
  obtain ⟨_,v,t⟩ := Draw.cut_net B.limit x' (n := Noise.size B) (fun t => batch_lt _ _ _ _)
  have c : Fits (fun t => Noise.cut B.limit (batch (Y t) 128 i (coin t))) (Noise.size B) := by
    intro t
    have a : batch (Y t) 128 i (coin t) < 2^Noise.size B := batch_lt _ _ _ _
    cases B.limit with
    | none => exact a
    | some k => simp only [Noise.cut]; split <;> first | exact a | positivity
  obtain ⟨_,e,g⟩ := mux (d.up (u.seq v)) t (wc 0) c (fun _ => by positivity)
  refine ⟨_,((pr.seq u).seq v).seq e,?_⟩
  convert g using 1
  funext t
  simp only [Noise.code,Y,ite_eq_right (show (config B (F t)).sigma ≠ 0 from hz),decide_eq_true_eq]
  rfl

variable {q : ℕ} [NeZero q]
omit [NeZero q] in
private theorem cast_eq (z : ℕ) (h : z ≠ 1) :
    (CDT.decode (Noise.params B) z).map (Int.cast : ℤ → ZMod q) =
      if z = 0 then none else some (signed q z) := by
  by_cases e : z = 0
  · simp [CDT.decode,e]
  have h2 : 1 ≤ z/2 := by omega
  have a : CDT.base (Noise.params B) = 0 := by simp [CDT.base,Noise.params]
  simp only [CDT.decode,ite_eq_right e,Option.map_some,CDT.coord,a,signed,Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one z with b|b <;>
    simp [b,Nat.cast_sub h2, -Int.natCast_ediv]

private theorem code_ne (c : List Bool) (i : ℕ) : Noise.code B c i ≠ 1 := by
  have e := Noise.batch_ne (Noise.params B) 128 i c
  unfold Noise.code
  split
  · decide
  split
  · cases B.limit <;> simp only [Noise.cut]
    · exact e
    split <;> first | decide | exact e
  decide

def polyFee (k : ℕ) :=
  fee B + Noise.size B*4 + Noise.size B*modStep k + (mulCost k+addCost k) + k*3

def coeff (bank : Bank D F) (hq : q ≤ 2^k) (h : Bus D m coin) (i : ℕ)
    (hi : B.sigma ≠ 0 → i+CDT.db ≤ m) :
    Build D (polyFee B k) Z (fun t =>
      (Noise.value (config B (F t)) (coin t) i).map (Int.cast : ℤ → ZMod q)) := by
  let f (t : S) := Noise.code (config B (F t)) (coin t) i
  have hf : Fits f (Noise.size B) := fun t => Noise.code_lt _ _ _
  obtain ⟨_,p,w⟩ := codeNet B bank h i hi
  obtain ⟨_,r,b⟩ := less (wc 0) w (fun _ => by positivity) hf
  obtain ⟨_,s,x⟩ := cast hq ((w.shr 1).up r) (n := Noise.size B)
    (fun t => (Nat.div_le_self _ _).trans_lt (hf t))
  obtain ⟨_,u,y⟩ := minus hq (zc 1) x
  obtain ⟨_,v,z⟩ := mux ((w 0).up (r.seq (s.seq u))) (x.up u) y
    (zfit _ hq) (zfit _ hq)
  have e (t : S) : (Noise.value (config B (F t)) (coin t) i).map (Int.cast : ℤ → ZMod q) =
      if f t = 0 then none else some (signed q (f t)) := by
    rw [← Noise.code_eq (config B (F t)) _ _ (by rw [h.1 t]; exact hi)]
    exact cast_eq (config B (F t)) _ (code_ne _ _ _)
  refine ⟨_,(((p.seq r).seq s).seq u).seq v,?_,fun t => signed q (f t),?_,?_⟩
  · convert b.up (s.seq (u.seq v)) using 1
    funext t
    simp only [e]
    change _ = decide (0 < f t)
    split
    · next h => exact (decide_eq_false (by omega)).symm
    · next h => exact (decide_eq_true (by omega)).symm
  · unfold Z
    convert z using 1
    funext t
    simp only [signed,f,apply_ite ZMod.val,pow_one]
  · intro t
    simp only [e]
    split <;> simp

def noisePoly (bank : Bank D F) (hq : q ≤ 2^k) (h : Bus D m coin) (i : ℕ)
    (hi : B.sigma ≠ 0 → i+n*CDT.db ≤ m) :
    Build D (rows n (polyFee B k)) (Vec n Z)
      (fun t => FinitePE.noisePoly (F t) n q B.sigma B.limit (coin t) i) := by
  by_cases hz : B.sigma = 0
  · simp only [FinitePE.noisePoly,hz,ite_true]
    exact Build.ret (fun _ => zc 0)
  let a (t : S) (j : Fin n) :=
    (CDT.decode (Noise.params (config B (F t))) (Noise.code (config B (F t)) (coin t) (i+j.val*CDT.db))).map (Int.cast : ℤ → ZMod q)
  have e (t : S) : FinitePE.noisePoly (F t) n q B.sigma B.limit (coin t) i =
      gather (a t) := by
    rw [FinitePE.noisePoly,ite_eq_right hz]
    apply congrArg gather
    funext j
    have he : B.sigma ≠ 0 → i+j.val*CDT.db+CDT.db ≤ (coin t).length := by
      rw [h.1 t]
      intro hv
      have := hi hv
      unfold CDT.db at *
      omega
    simp only [a,Noise.code_eq (config B (F t)) _ _ he,Noise.value,ite_eq_right (show (config B (F t)).sigma ≠ 0 from hz)]
    rw [← CDT.gaussian_actual]
    change (FinitePE.gaussian (CDT.actual (Noise.params (config B (F t)))) (coin t) (i+j.val*CDT.db)).bind
      (fun z => if B.limit.any (fun l => decide (l < z.natAbs)) then none else
        some (z : ZMod q)) = _
    cases FinitePE.gaussian (CDT.actual (Noise.params (config B (F t)))) (coin t) (i+j.val*CDT.db) with
    | none => rfl
    | some z => simp only [Option.bind_some,Noise.filter,config]; split <;> rfl
  simp only [e]
  apply collect sz
  intro j H r
  have hb : B.sigma ≠ 0 → i+j.val*CDT.db+CDT.db ≤ m := by
    intro hn
    have := hi hn
    unfold CDT.db at *
    omega
  have hv (t : S) := Noise.code_eq (config B (F t)) (coin t) (i+j.val*CDT.db) (by rw [h.1 t]; exact hb)
  simp only [a,hv]
  exact coeff B (bank.inc r) hq (h.trans r) _ hb

end ExpLUTSaved.Uniform.Variable
