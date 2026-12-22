import PE.ExpLUT.Practical.CircuitUniformPartial

/-! Decode the signed, offset labels and compute all polynomial coefficients
in the coefficient ring. No arithmetic remains after gate evaluation. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.RingNet
open ExpLUTSaved.Uniform.Net Cslib BlockSampler
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
variable {S : Type} {G H : Ctx S} {q n m k u : ℕ}

variable [NeZero q] (B : Noise.Config) {D : Ctx S} {coin : S → List Bool}
def signed (q z : ℕ) : ZMod q :=
  if z.testBit 0 then ↑(z/2) else 1 - ↑(z/2)

omit [NeZero q] in
private theorem signed_eq (z : ℕ) (h : z ≠ 1) :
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

def coeffCost (k : ℕ) :=
  Noise.unitCost B + Noise.size B*4 + Noise.size B*modStep k +
    (mulCost k+addCost k) + k*3

def coeff (hq : q ≤ 2^k) (h : Bus D m coin) (i : ℕ)
    (hi : B.sigma ≠ 0 → i+CDT.db ≤ m) :
    Build D (coeffCost B k) Z (fun t =>
      (Noise.value B (coin t) i).map (Int.cast : ℤ → ZMod q)) := by
  let f (t : S) := Noise.code B (coin t) i
  have hf : Fits f (Noise.size B) := fun t => Noise.code_lt _ _ _
  obtain ⟨_,p,w⟩ := Draw.code_net B h i hi
  obtain ⟨_,r,b⟩ := less (wc 0) w (fun _ => by positivity) hf
  obtain ⟨_,s,x⟩ := cast hq ((w.shr 1).up r) (n := Noise.size B)
    (fun t => (Nat.div_le_self _ _).trans_lt (hf t))
  obtain ⟨_,u,y⟩ := minus hq (zc 1) x
  obtain ⟨_,v,z⟩ := mux ((w 0).up (r.seq (s.seq u))) (x.up u) y
    (zfit _ hq) (zfit _ hq)
  have e (t : S) : (Noise.value B (coin t) i).map (Int.cast : ℤ → ZMod q) =
      if f t = 0 then none else some (signed q (f t)) := by
    rw [← Noise.code_eq B _ _ (by rw [h.1 t]; exact hi)]
    exact signed_eq B _ (code_ne _ _ _)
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

def noisePoly (hq : q ≤ 2^k) (h : Bus D m coin) (i : ℕ)
    (hi : B.sigma ≠ 0 → i+n*CDT.db ≤ m) :
    Build D (rows n (coeffCost B k)) (Vec n Z)
      (fun t => FinitePE.noisePoly B.factors n q B.sigma B.limit (coin t) i) := by
  by_cases hz : B.sigma = 0
  · simp only [FinitePE.noisePoly,hz,ite_true]
    exact Build.ret (fun _ => zc 0)
  let a (t : S) (j : Fin n) :=
    (CDT.decode (Noise.params B) (Noise.code B (coin t) (i+j.val*CDT.db))).map (Int.cast : ℤ → ZMod q)
  have e (t : S) : FinitePE.noisePoly B.factors n q B.sigma B.limit (coin t) i =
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
    simp only [a,Noise.code_eq _ _ _ he,Noise.value,ite_eq_right hz]
    rw [← CDT.gaussian_actual]
    change (FinitePE.gaussian (CDT.actual (Noise.params B)) (coin t) (i+j.val*CDT.db)).bind
      (fun z => if B.limit.any (fun l => decide (l < z.natAbs)) then none else
        some (z : ZMod q)) = _
    cases FinitePE.gaussian (CDT.actual (Noise.params B)) (coin t) (i+j.val*CDT.db) with
    | none => rfl
    | some z => simp only [Option.bind_some,Noise.filter]; split <;> rfl
  simp only [e]
  apply collect sz
  intro j H r
  have hb : B.sigma ≠ 0 → i+j.val*CDT.db+CDT.db ≤ m := by
    intro hn
    have := hi hn
    unfold CDT.db at *
    omega
  have hv (t : S) := Noise.code_eq B (coin t) (i+j.val*CDT.db) (by rw [h.1 t]; exact hb)
  simp only [a,hv]
  exact coeff B hq (h.trans r) _ hb

end
end ExpLUTSaved.Uniform.RingNet
