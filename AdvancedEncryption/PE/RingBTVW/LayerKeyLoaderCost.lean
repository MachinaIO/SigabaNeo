import PE.RingBTVW.LayerKeyCost
import PE.RingBTVW.Prog.EncCostP
import PE.RingBTVW.Prog.KeyPTimeT

namespace AdvancedEncryption.RingBTVW.LayerProgram.KeyLoaderCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Encode Family
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Tape.ValVM
open RingBTVW.Prog

/-- Copy the public array from the master, advancing the two unary counters. -/
private theorem load_bound (M o c : ℕ) (ho : o ≤ M) (hc : c ≤ M) :
    UB (loadRows o c) M (200*(M+1)^2) (4*M) := by
  have drop : UB (XProg.dropP (2 : Fin 7) 4 3) M (forT (fun X => 2*(X+1)+3) 0 M) M := by
    unfold XProg.dropP
    simpa only [Nat.mul_zero,Nat.add_zero] using
      (ub_forN (c := (4 : Fin 7)) (t := 3) (g := 0) (fun X => ub_tailX 2 X) M)
  have move := ub_forN (c := (4 : Fin 7)) (t := 3) (ub_appStep 0 2) M
  have all := (ub_copyS (2 : Fin 7) 1 M).seq ((ub_natP (t := 3) (c := 4) (by decide) ho).seq
    (drop.seq ((ub_natP (t := 3) (c := 4) (by decide) hc).seq move)))
  apply all.mono
  · dsimp only [forT,loopT,stepT,Nat.mul_zero,Nat.add_zero]
    nlinarith [Nat.mul_le_mul_right (4*M+12) (Nat.mul_le_mul_left 2 ho),
      Nat.mul_le_mul_right (4*M+12) (Nat.mul_le_mul_left 2 hc)]
  · omega

private def padTime (M p w : ℕ) :=
  (2*p+1)*(4*M+12) + ((2*(M+1)+3 + loopT (putT w) (w+1) M p) +
    (2*(M+p*(w+1)+1)+3))

/-- The loop count is the number of padding slots, even when the master occupies a longer tape. -/
private theorem pad_bound (M p : ℕ) (w : List Bool) (hp : p ≤ M) :
    UB (repF p (putW 0 w)) M (padTime M p w.length) (M+p*(w.length+1)) := by
  intro l fit
  let counter := natP (5 : Fin 7) 6 p
  let copy := prog (.prim (.copy (6 : Fin 7) 5))
  let body := putW (0 : Fin 7) w
  let a := counter.lenBoundT l
  let b := copy.lenBoundT a
  have h := ub_natP (t := (5 : Fin 7)) (c := 6) (by decide) hp l fit
  have k := ub_copyS (6 : Fin 7) 5 M a h.2
  have count : b 6 ≤ p := by
    change (Prim.copy 6 5).lenT a 6 ≤ _
    rw [Prim.lenT,Function.update_self]
    exact ((natP_bounds (t := (5 : Fin 7)) (c := 6) (by decide) p l M fit hp).1 5).trans (by simp [natB])
  have loop := ub_loop (i := (6 : Fin 7)) (g := w.length+1) (T := putT w.length)
    (fun X => (ub_putW 0 w X).mono le_rfl (by omega)) b k.2 count
  have last := ub_clear (5 : Fin 7) _ _ loop.2
  exact ⟨Nat.add_le_add h.1 (Nat.add_le_add (Nat.add_le_add k.1 loop.1) last.1), last.2⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
attribute [local irreducible] PolyCost

private abbrev N (S n : ℕ) := degree (parameterIndex S n)
private abbrev K (S n : ℕ) := modulusBits (parameterIndex S n)
private abbrev digitsAt (S n : ℕ) := digits (parameterIndex S n)
private abbrev slots (S n : ℕ) := operandWidth S n - n*8
private noncomputable abbrev amount (S n : ℕ) := arrayBits (N := N S n) n (digit_capacity (parameterIndex S n))
private noncomputable abbrev offset (S n : ℕ) := arrayOffset (N S n) (K S n) (digitsAt S n) (columns (parameterIndex S n))
private noncomputable abbrev bundle (S n : ℕ) := constBundle (N S n) (K S n)

private theorem bundle_degree (S : ℕ) : PolyCost (fun n => (bundle S n).length) 16 := by
  have length (N K : ℕ) : (constBundle N K).length = bundleBits N K := by
    have one := length_gadW N K (K+1)
    have zero : (fV (publicRowBits N K) (nandPKW N K (K+1)) (gadW N K (K+1)) (gadW N K (K+1))).length =
        publicRowBits N K := by apply (publicGate_step N K (K+1)).len <;> simp
    exact length_bw (constRepVV_len _ _ one zero _)
  simp only [bundle,length,bundleBits_eq]
  exact (((PolyCost.const 8).mul ((digits_upper S).pow 3)).mul ((ring_upper S).pow 2)).mul (width_upper S)

private theorem offset_degree (S : ℕ) : PolyCost (offset S) 12 := by
  have eq (N K k d : ℕ) : arrayOffset N K k d = d*(N*K)+(1+(2*k+2*k))*(N*K) := by
    change (Enum.list (α := Fin 1)).length * ((Enum.list (α := Fin d)).length * _) +
      (Enum.list (α := Fin 1)).length * ((Enum.list (α := TrapCol k)).length * _) = _
    simp only [RingBTVW.Algo.len_fin,RingBTVW.Prog.len_trap,one_mul]
  have bits := (ring_upper S).mul (width_upper S)
  have two := (PolyCost.const 2).mul (digits_upper S)
  change PolyCost (fun n => offset S n) _
  simp only [offset,eq]
  exact ((columns_upper S).mul bits).add (((PolyCost.const 1).add (two.add two)).mul bits)

private theorem amount_degree (S : ℕ) : PolyCost (amount S) 17 := by
  have h := ((((PolyCost.const 64).mul PolyCost.index).mul ((digits_upper S).pow 3)).mul
    ((ring_upper S).pow 2)).mul (width_upper S)
  exact h.mono fun n => (public_array_length n _ _ _ _).le

private theorem slots_degree (S : ℕ) : PolyCost (slots S) 1 := by
  let idx : PolyCost (fun n : ℕ => n) 1 := PolyCost.index
  exact (((idx.mul (PolyCost.const 8)).add (PolyCost.const 1)).add
    ((PolyCost.const 3).add (idx.mul (PolyCost.const (S*1020))))).mono (fun n => Nat.sub_le ..)

noncomputable abbrev loader (S n : ℕ) := bundleLoader S n (N S n) (K S n)
  (digit_capacity (parameterIndex S n)) (columns (parameterIndex S n))

/-- The complete public-row loader used in KeyGen, with its incoming physical lengths. -/
theorem bounds (S : ℕ) (l : ℕ → Fin 7 → ℕ) (entry : PolyCost (fun n => supB (l n)) 17) :
    PolyCost (fun n => (loader S n).timeBoundT (l n)) 34 ∧
      PolyCost (fun n => supB ((loader S n).lenBoundT (l n))) 17 := by
  let M n := supB (l n) + offset S n + amount S n + slots S n
  let w n := (bundle S n).length
  let R n := M n + w n + 1
  let A n := 4*R n
  let Z n := A n + slots S n*(w n+1)
  have hm : PolyCost M 17 := ((entry.add (offset_degree S)).add (amount_degree S)).add (slots_degree S)
  have hw := bundle_degree S
  have hp := slots_degree S
  have hr : PolyCost R 17 := (hm.add hw).add (PolyCost.const 1)
  have ha : PolyCost A 17 := (PolyCost.const 4).mul hr
  have hz : PolyCost Z 17 := ha.add (hp.mul (hw.add (PolyCost.const 1)))
  let budget n := putT (w n) (M n) + (200*(R n+1)^2 + ((2*(A n+1)+3) + ((2*(A n+1)+3) +
    padTime (A n) (slots S n) (w n))))
  have tb : PolyCost budget 34 := by
    dsimp only [budget,padTime,loopT,putT]
    apply PolyCost.weaken
    · with_reducible repeat' first | exact hz | exact ha | exact hr | exact hw | exact hp
                                   | exact PolyCost.const _ | apply PolyCost.add | apply PolyCost.mul | apply PolyCost.pow
    · decide
  have h (n : ℕ) : UB (loader S n) (M n) (budget n) (Z n) := by
    have ho : offset S n ≤ R n := by dsimp [R,M]; omega
    have hc : amount S n ≤ R n := by dsimp [R,M]; omega
    have ps : slots S n ≤ A n := by dsimp [A,R,M]; omega
    exact (ub_putW 0 (bundle S n) (M n)).seq ((load_bound (R n) _ _ ho hc).seq
      ((ub_clear 2 (A n)).seq ((ub_clear 3 (A n)).seq (pad_bound (A n) _ _ ps))))
  have fit (n : ℕ) (j : Fin 7) : l n j ≤ M n :=
    (le_supB _ _).trans (by dsimp only [M]; omega)
  exact ⟨tb.mono (fun n => (h n _ (fit n)).1),
    hz.mono (fun n => Finset.sup_le fun i _ => (h n _ (fit n)).2 i)⟩

theorem loader_size (S : ℕ) : PolyCost (fun n => (loader S n).size) 17 := by
  have lit : PolyCost (fun n => (putW (0 : Fin 7) (bundle S n)).size) 16 :=
    ((PolyCost.const 60).mul ((bundle_degree S).add (PolyCost.const 1))).mono fun _ => size_putWX ..
  have num {k d} (i j : Fin k) (v : ℕ → ℕ) (h : PolyCost v d) :
      PolyCost (fun n => (natP i j (v n)).size) d := by
    simpa only [Nat.zero_add,Nat.max_zero] using
      (((PolyCost.const 195).mul h).add (PolyCost.const 36)).mono fun n => size_natP_le i j _ _ (Nat.lt_two_pow_self (n := v n))
  have off := num (3 : Fin 7) 4 _ (offset_degree S)
  change PolyCost (fun n => (natP (3 : Fin 7) 4 (arrayOffset (N S n) (K S n) (K S n+1) (columns (parameterIndex S n)))).size) 12 at off
  have amt := num (3 : Fin 7) 4 _ (amount_degree S)
  change PolyCost (fun n => (natP (3 : Fin 7) 4 (arrayBits (N := N S n) n (digit_capacity (parameterIndex S n)))).size) 17 at amt
  have pad := num (5 : Fin 7) 6 _ (slots_degree S)
  change PolyCost (fun n => (natP (5 : Fin 7) 6 (operandWidth S n - n*8)).size) 1 at pad
  change PolyCost (fun n => (bundleLoader S n _ _ _ _).size) _
  simp only [bundleLoader,loadRows,repF,withCount,forN,XProg.size_seq,XProg.size_loop]
  exact lit.add (((PolyCost.const _).add (off.add ((PolyCost.const _).add (amt.add (PolyCost.const _))))).add
    ((PolyCost.const _).add ((PolyCost.const _).add (pad.add
      (((PolyCost.const _).add (lit.add (PolyCost.const 39))).add (PolyCost.const _))))))

end AdvancedEncryption.RingBTVW.LayerProgram.KeyLoaderCost
