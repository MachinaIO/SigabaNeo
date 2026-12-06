import PE.Impl.RingBTVW.FamilyStreamDegree
import PE.Impl.RingBTVW.Prog.KeyTightBfX
namespace AdvancedEncryption.RingBTVW.Family.Register
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.ValVM SigabaNeo.Tape.XProg
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Prog.WB2
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000

theorem clear_shape {k} [NeZero k] : ∀ (q : List (Fin k)) (l : Fin k → ℕ),
    (clrsP q).lenBoundT l = fun t => if t ∈ q then 0 else l t
  | [], l => by
    funext t
    by_cases h : t = 0 <;> simp [clrsP, Prog.nop, Prog.lenBoundT, Prim.lenT, h]
  | j::js, l => by
    funext t
    change (clrsP js).lenBoundT (Function.update l j 0) t = _
    rw [clear_shape]
    simp only [List.mem_cons, Function.update_apply]
    split_ifs <;> simp_all

private abbrev cap (N K k d M : ℕ) :=
  let v := tmplB tX0 (keyT N K k d) (Prog.lenBoundT (clrsP WB2.keyClr) (fun _ => M))
  Function.update v (ms 87) (v (ms 87) + 1)

private theorem input (N K k d M : ℕ) :
    (fun j => cap N K k d M (oK2 j)) ≤
      ℓSK M N K d k (nPos N k) (VT N K k d) (lenA N K k 1)
        M M M 1 (VG N K k d) (lenA N K k 2) := by
  intro j
  unfold cap
  rw [clear_shape]
  have mem : ∀ i : Fin 256, i ∈ WB2.keyClr ↔ 3 ≤ i.val ∧ i.val < 95 := by decide
  simp only [mem]
  fin_cases j <;> exact le_rfl

private theorem sweeps : PolyCost (fun n =>
    simKeySweeps (degree n) (modulusBits n) (columns n) (digits n)
      (nPos (degree n) (digits n)) (VT (degree n) (modulusBits n) (digits n) (columns n))
      (lenA (degree n) (modulusBits n) (digits n) 1) 1
      (VG (degree n) (modulusBits n) (digits n) (columns n))
      (lenA (degree n) (modulusBits n) (digits n) 2)) 30 := by
  unfold simKeySweeps keySumSweeps nPos VT VG lenA
  have hN := ringUpper
  have hK := widthUpper
  have hk := digitsUpper
  have hd := columnsUpper
  apply PolyCost.weaken
  · repeat' first
      | with_reducible assumption
      | with_reducible exact PolyCost.const _
      | with_reducible apply PolyCost.add
      | with_reducible apply PolyCost.mul
      | with_reducible apply PolyCost.pow
  · decide


private theorem framed_tail {k j} (p : XProg k) (e : Fin j ↪ Fin k) (q : Prog j)
    (l : Fin k → ℕ) (a b M : ℕ)
    (hp : p.timeBoundT l ≤ a) (hs : ∀ i, p.lenBoundT l i ≤ M)
    (hq : q.timeBoundT (fun i => p.lenBoundT l (e i)) ≤ b)
    (hv : ∀ t, q.lenBoundT (fun i => p.lenBoundT l (e i)) t ≤ M) :
    (XProg.seq p (.frame e (.prog q))).timeBoundT l ≤ a + b ∧
      ∀ i, (XProg.seq p (.frame e (.prog q))).lenBoundT l i ≤ M := by
  constructor
  · exact Nat.add_le_add hp hq
  · intro i
    rcases embedF_cases e (p.lenBoundT l) (q.lenBoundT (fun i => p.lenBoundT l (e i))) i with
      ⟨_,he⟩ | ⟨j,_,he⟩
    · exact he.trans_le (hs i)
    · exact he.trans_le (hv j)

private abbrev keySum : XProg 256 := .frame (mkE oK2 oK2_inj) (.prog simKeyP)

attribute [local irreducible] PolyCost simKeyP keyPrep simKeySweeps in
/-- Including the instructions which clear the scratch and load the unary templates. -/
theorem keySum_degree : RunAt 22 52 (fun n => .seq
    (keyPrep (degree n) (modulusBits n) (digits n) (columns n)) keySum) := by
  intro m hm
  obtain ⟨tw,g,ht,hg,hp⟩ := keyPrep_degree m hm
  let sw n := simKeySweeps (degree n) (modulusBits n) (columns n) (digits n) (nPos (degree n) (digits n))
    (VT (degree n) (modulusBits n) (digits n) (columns n)) (lenA (degree n) (modulusBits n) (digits n) 1)
    1 (VG (degree n) (modulusBits n) (digits n) (columns n)) (lenA (degree n) (modulusBits n) (digits n) 2)
  let s n := max (g n) (m n)
  have hs : PolyCost s 22 := by
    simpa only [Nat.max_self, s] using (PolyCost.max (f := g) (g := m) hg hm)
  let cost n := tw n + (2*s n+3)*sw n
  have htail := PolyCost.mul (PolyCost.add (PolyCost.mul (PolyCost.const 2) hs) (PolyCost.const 3)) sweeps
  have hc : PolyCost cost 52 := PolyCost.add ht htail
  refine ⟨cost,s,hc,hs,fun n l hl => ?_⟩
  let N := degree n
  let K := modulusBits n
  let k := digits n
  let d := columns n
  let x := (keyPrep N K k d).lenBoundT l
  have stage := hp n l hl
  have init := (ph_keyPrep N K k d (fun _ => s n) l (fun i => (hl i).trans (le_max_right ..))).2
  have inside := input N K k d (s n)
  have step := boundsT_simKeyP (s n) N K d k (nPos N k) (VT N K k d) (lenA N K k 1)
    (s n) (s n) (s n) 1 (VG N K k d) (lenA N K k 2)
    (ℓ := fun j => x (oK2 j)) (fun j => (init _).trans (inside j))
    (fun j => (stage.2 _).trans (le_max_left ..))
  exact framed_tail (keyPrep N K k d) (mkE oK2 oK2_inj) simKeyP l (tw n)
    ((2*s n+3)*sw n) (s n) stage.1 (fun i => (stage.2 i).trans (le_max_left ..))
    step.2.2 step.2.1

/-- The final sum writes exactly one result layout to physical tape 255. Its size bound
does not depend on the sizes of the two preceding evaluator streams. -/
theorem keySum_output (N K k d : ℕ) (l : Fin 256 → ℕ) :
    let p := keyPrep N K k d
    (XProg.seq p (XProg.seq keySum (.prog (clrsP finClr)))).lenBoundT l 255 ≤
      d * (2*k) * (N*K) := by
  let x := (keyPrep N K k d).lenBoundT l
  let M := max (supB l) (supB x)
  have init := (ph_keyPrep N K k d (fun _ => M) l (fun i => (le_supB l i).trans (le_max_left ..))).2
  have inside := input N K k d M
  have step := boundsT_simKeyP M N K d k (nPos N k) (VT N K k d) (lenA N K k 1)
    M M M 1 (VG N K k d) (lenA N K k 2)
    (ℓ := fun j => x (oK2 j)) (fun j => (init _).trans (inside j))
    (fun j => (le_supB x _).trans (le_max_right ..))
  apply (lenBoundT_clrsP_le finClr (keySum.lenBoundT x) 255).trans
  change embedF (mkE oK2 oK2_inj) x _ ((mkE oK2 oK2_inj) 0) ≤ _
  rw [embedF_apply_self]
  exact step.1

theorem stream_output (n : ℕ) (l : Fin 256 → ℕ) :
    (stream n).lenBoundT l 2 ≤ columns n * (2*digits n) * (degree n*modulusBits n) := by
  let e := WB2.eW
  change embedF e l _ (e 255) ≤ _
  rw [embedF_apply_self]
  apply keySum_output


/-- The stream preserves only the seed and a result bounded by the packed matrix length. -/
theorem stream_layout (n : ℕ) (l : Fin 256 → ℕ) (D : ℕ)
    (hseed : (stream n).lenBoundT l 0 ≤ D) :
    ∀ i : Fin 256, (stream n).lenBoundT l i ≤
      if i.val = 0 then D else if i.val = 2 then columns n * (2*digits n) * (degree n*modulusBits n) else 0 := by
  intro i
  by_cases h0 : i.val = 0
  · obtain rfl : i = 0 := Fin.ext h0
    exact hseed
  by_cases h2 : i.val = 2
  · obtain rfl : i = 2 := Fin.ext h2
    exact stream_output n l
  rw [if_neg h0, if_neg h2, wfB2S_clear (digit_capacity n) (config n) (2^50) 512 l i h0 h2]

/-- Splitting the packed matrix into its first columns and its last row is exact. -/
theorem stream_width_split (n : ℕ) :
    columns n * (2*digits n) * (degree n*modulusBits n) =
      lenZ (config n) + (1*(2*digits n)*degree n)*modulusBits n := by
  have hpos : 0 < columns n := by unfold columns; positivity
  change _ = (columns n - 1) * (2 * digits n * (degree n * modulusBits n)) + _
  conv_lhs => rw [← Nat.sub_add_cancel hpos]
  ring

end AdvancedEncryption.RingBTVW.Family.Register
