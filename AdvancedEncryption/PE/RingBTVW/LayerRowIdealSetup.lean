import PE.RingBTVW.LayerRowComponents

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Lattices
open RingBTVW.Prog Family Fresh PE.BranchingProgram Cslib Cslib.Probability

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

/-- Every encoded field of the independent ciphertext is fair, at the submitted arity. -/
theorem uniform_ciphertext {N K k : ℕ} (hk : 2^K < 2^k) (c : Conf N K k) (n : ℕ) :
    (simulatorCiphertext hk c n).map (Encryption.ciphertextCodec hk c n).enc =
      BitString.uniformList (fixLen (Encryption.ciphertextCodec hk c n)) := by
  let a := FixedEnc.fun (α := Input n) (matEnc (N := N) (K := K) (Fin 2) (Fresh.Col k))
  let b := matEnc (N := N) (K := K) (Fin 1) (Fin c.d)
  let d := matEnc (N := N) (K := K) (Fin 1) (TrapCol k)
  let e := FixedEnc.fun (α := Input n × Fin 2 × Fresh.Col k × Fin k × Fin N)
    (matEnc (N := N) (K := K) (Fin 1) (Fresh.Col k))
  let r := ringEnc N K
  change _ = BitString.uniformList (fixLen a + (fixLen b + (fixLen d + (fixLen e + fixLen r))))
  rw [BitString.uniformList_add,BitString.uniformList_add (fixLen b),
    BitString.uniformList_add (fixLen d),BitString.uniformList_add (fixLen e)]
  dsimp only [fixLen]
  rw [←unif_ring N K,←unif_fun (α := Input n × Fin 2 × Fresh.Col k × Fin k × Fin N) _
    (unif_row (N := N) (K := K) (Fresh.Col k)),←unif_row (N := N) (K := K) (TrapCol k),
    ←unif_row (N := N) (K := K) (Fin c.d),
    ←unif_fun (α := Input n) _ (unif_fun (α := Fin 2) _ (unif_fun (α := Fresh.Col k) _ (unif_ring N K)))]
  unfold simulatorCiphertext ctU
  simp only [Cslib.Probability.PMF.monad_bind_eq_bind,Cslib.Probability.PMF.monad_pure_eq_pure,
    PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,bind_pure_eq_map]
  rfl

variable (S t : ℕ)
local notation "n" => (t+1)
local notation "m" => (parameterIndex S n)
local notation "cfg" => (config m (predicateBound S n))
private noncomputable abbrev cipher := Encryption.ciphertextCodec (digit_capacity m) cfg n

/-- Retain the public key and key witness and replace the old ciphertext suffix by fresh bits. -/
noncomputable def refreshCiphertext : XProg 634 :=
  (liftP (by decide : 1 ≤ 632) (.prog (readPublic (fixLen (selectedPrefix S t))))).seq
    (liftP (by decide : 5 ≤ 632) (coinsF (fixLen (cipher S t))))

theorem refresh_wf : (refreshCiphertext S t).WF :=
  ⟨wf_liftP _ (show (readPublic _).WF from ⟨Tape.Prog.wf_moveFront ..,trivial,trivial⟩),
    wf_liftP _ (wf_coinsF _)⟩

private theorem append_uniform (p : List Bool) (k : ℕ) :
    (coinsF k).law (io2 (R := 5) p [] []) =
      (BitString.uniformList k).map fun w => io2 (R := 5) (p++w) [] [] := by
  rw [law_coinsF k _ (show P3 (io2 (R := 5) p [] []) from ⟨rfl,rfl,rfl⟩)]
  congr 1
  funext w i
  by_cases h : i = 0
  · subst i; simp [io2]
  · have hv : i.val ≠ 0 := fun e => h (Fin.ext e)
    simp [Function.update_of_ne h,io2,hv]

theorem refresh_law (v) :
    (refreshCiphertext S t).law (io2 (R := 632) ((selectedCodec S t).enc v) [] []) =
      (simulatorCiphertext (digit_capacity m) cfg n).map fun ct =>
        io2 (R := 632) ((selectedCodec S t).enc ((v.1.1,ct),v.2)) [] [] := by
  let pre := (selectedPrefix S t).enc (v.1.1,v.2)
  let word := (cipher S t).enc v.1.2
  have cut := read_public_word pre word
  rw [(selectedPrefix S t).length] at cut
  let P := fixLen (selectedPrefix S t)
  have cut' : (liftP (by decide : 1 ≤ 632) (.prog (readPublic P))).law
      (io2 (R := 632) (pre++word) [] []) = PMF.pure (io2 (R := 632) pre [] []) :=
    law_liftP_pure (by decide : 1 ≤ 632) (p := .prog (readPublic P)) (a := pre++word)
      (b := []) (w := pre) cut
  rw [refreshCiphertext,XProg.law_seq]
  change ((liftP _ (.prog (readPublic P))).law (io2 (R := 632) (pre++word) [] [])).bind _ = _
  rw [cut',PMF.pure_bind]
  have draw := law_liftP_map (by decide : 5 ≤ 632) (p := coinsF (fixLen (cipher S t)))
    (f := fun w => pre++w) (a := pre) (b := []) (append_uniform pre _)
  refine draw.trans ?_
  let append := fun w : List Bool => io2 (R := 632) (pre++w) [] []
  exact (congrArg (PMF.map append) (uniform_ciphertext (digit_capacity m) cfg n).symm).trans
    (PMF.map_comp _ _ append)

attribute [local irreducible] PolyCost

/-- Clock of the independent ciphertext refresh on a selected state. The incoming
capacity may exceed its actual size, as it does in a composed handler certificate. -/
theorem refresh_clock (hS : 0 < S) {input : ℕ → ℕ} (hi : PolyCost input 23) :
    PolyCost (fun t => (refreshCiphertext S t).timeBoundT (io2 (R := 632) (input t) 0 0)) 46 := by
  let P t := fixLen (selectedPrefix S t)
  let K t := fixLen (cipher S t)
  have hp : PolyCost P 23 := selected_prefix_degree S hS
  have hk : PolyCost K 17 := (joint_width_degree S hS).succIndex.mono fun _ => Nat.le_add_left ..
  let count t := 3*P t+3
  have pc : PolyCost count 23 := ((PolyCost.const 3).mul hp).add (PolyCost.const 3)
  let project := pc.mul (((PolyCost.const 2).mul (hi.add pc)).add (PolyCost.const 5))
  let capacity t := max 1 (K t)
  have hs : PolyCost capacity 17 := (PolyCost.const 1).max hk
  have sampleTime : PolyCost (fun t => tCoins (K t) (P t) (capacity t)) 46 := by
    unfold tCoins XProg.countT tCoin
    simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero]
    apply PolyCost.weaken
    · with_reducible repeat' first | exact hk | exact hp | exact hs | exact PolyCost.const _
                                   | apply PolyCost.add | apply PolyCost.mul
    · decide
  apply (project.add sampleTime).mono
  intro t
  let projectP := (XProg.prog (readPublic (P t)) : XProg 3)
  have len := lenBoundT_liftP_le (by decide : 1 ≤ 632) projectP
    (show projectP.lenBoundT (io2 (R := 1) (input t) 0 0) ≤ io2 (P t) 0 0 from (read_public_bounds ..).1.le)
  rw [refreshCiphertext,XProg.timeBoundT_seq,timeBoundT_liftP]
  apply Nat.add_le_add (read_public_bounds ..).2
  refine (XProg.timeBoundT_mono _ len).trans ?_
  rw [timeBoundT_liftP]
  apply XProg.ATB.time (atb_coinsF _) le_rfl
  intro i
  by_cases h : i = 0
  · subst i; rfl
  · have hv : i.val ≠ 0 := fun e => h (Fin.ext e)
    simp [XProg.shp,io2,h,hv]

theorem projection_size {P : ℕ → ℕ} {d : ℕ} (hp : PolyCost P d) :
    PolyCost (fun t => (readPublic (P t)).size) d := by
  apply Tape.Prog.polySize_of_pcount (fun t => readPublic (P t))
    (fun _ => ⟨Tape.Prog.loopFree_moveFront ..,trivial,trivial⟩)
  simpa [readPublic,Tape.Prog.pcount,Nat.add_assoc] using ((PolyCost.const 3).mul hp).add (PolyCost.const 3)

private theorem fair_size {K : ℕ → ℕ} (hk : PolyCost K 17) :
    PolyCost (fun t => (coinsF (K t)).size) 1 := by
  let endSize := ((XProg.forN 4 3 (XProg.coinAp (0 : Fin 7) 2)).seq (.prog (.prim (.clear 3)))).size
  apply ((((PolyCost.const 195).mul hk.bitLength).add (PolyCost.const 36)).add (PolyCost.const endSize)).mono
  intro t
  exact Nat.add_le_add_right (XProg.size_natP_le (k := 7) 3 4 (K t) (K t).size (Nat.lt_size_self _)) endSize

/-- Description size before embedding in the oracle handlers. -/
theorem refresh_size (hS : 0 < S) : PolyCost (fun t => (refreshCiphertext S t).size) 23 := by
  have hk : PolyCost (fun t => fixLen (cipher S t)) 17 :=
    (joint_width_degree S hS).succIndex.mono fun _ => Nat.le_add_left ..
  exact (projection_size (selected_prefix_degree S hS)).add (fair_size hk)

/-- A sampler for the real third hybrid also supplies the ideal third hybrid
by replacing only its delivered ciphertext. -/
theorem selects_ideal_of_three {setup : XProg 634} (law : SelectsRows S t .realThree setup) :
    SelectsRows S t .idealThree (setup.seq (refreshCiphertext S t)) := by
  intro z x
  rw [XProg.law_seq,show rowWord S n .idealThree z = rowWord S n .realThree z from rfl,law z x,PMF.bind_map]
  have eq : selectRows S t .idealThree z x = (selectRows S t .realThree z x).bind
      (fun v => (simulatorCiphertext (digit_capacity m) cfg n).map fun ct => ((v.1.1,ct),v.2)) := rfl
  rw [eq]
  rw [PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext v
  rw [Function.comp_apply,refresh_law,PMF.map_comp]
  rfl

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
