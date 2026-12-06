import PE.Impl.ExpLUT.Asymptotic.RedMidWidths
import PE.Impl.ExpLUT.Asymptotic.RedLayout
import PE.Impl.ExpLUT.Prog.RedKeyC3MT

/-! Polynomial bounds for the literal register words in the packet builder. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.MidCost.Packet
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.RedKeyMid AdvancedEncryption.ExpLUT.Prog.RedKeyPkt

set_option maxRecDepth 16000
set_option maxHeartbeats 120000

private theorem pubOffsets (D : Dims) :
    pbOffHv D + pbOffav D + pbOffA0v D + pbOffAinv D + pbOffAav D ≤ 5*codecSize (mpkEnc D) := by
  have h := publicFieldLengths_sum D
  simp only [publicFieldLengths,List.sum_cons,List.sum_nil] at h
  simp only [pbOffHv,pbOffav,pbOffA0v,pbOffAinv,pbOffAav]
  omega

private theorem ctOffsets (D : Dims) :
    pbOffhv D + pbOffcbv D ≤ 2*(ctEnc D).len := by
  have e : pbOffcbv D ≤ (ctEnc D).len := by
    simp only [pbOffcbv,pbOffhv,ctEnc,FixedEnc.len,FixedEnc.prod,FixedEnc.comap,codecSize]; omega
  have e' : pbOffhv D ≤ pbOffcbv D := by unfold pbOffcbv; omega
  omega

private theorem rawOffset (D : Dims) : pbOffzr D ≤ (rawEnc D).len := by
  simp only [pbOffzr,rawEnc,FixedEnc.len,FixedEnc.prod,FixedEnc.comap,codecSize]; omega

def lengths (ops : List (Fin 64 × TemplateWord)) := (ops.map (fun op => op.2.value.length)).sum

theorem each {op : Fin 64 × TemplateWord} {ops} (h : op ∈ ops) : op.2.value.length ≤ lengths ops :=
  List.le_sum_of_mem (List.mem_map.mpr ⟨op,h,rfl⟩)

noncomputable def budget (D : Dims) := lengths (pkConstOps D) + lengths (pkSwOps D) +
  lengths (pkPbOps D) + lengths (pkLpOps D) + nSl D + D.mb + (cpLen - predLen) + D.K + D.N + 1

theorem bounds (D : Dims) : lengths (pkConstOps D) ≤ budget D ∧ lengths (pkSwOps D) ≤ budget D ∧
    lengths (pkPbOps D) ≤ budget D ∧ lengths (pkLpOps D) ≤ budget D ∧ nSl D ≤ budget D ∧
    D.mb ≤ budget D ∧ cpLen-predLen ≤ budget D ∧ D.K ≤ budget D ∧ D.N ≤ budget D ∧ 0 < budget D := by
  unfold budget; omega

private theorem fieldsConst (D : Dims) : lengths (pkConstOps D) =
    [gD D, 1, D.b, (32*D.K^3+12*D.K)*(D.N*D.K), D.K, D.K-1, D.N*D.K, 2*D.K, D.K*(D.N*D.K), 2*D.K*(D.N*D.K), 2*(2*D.K)*(D.N*D.K), D.N*D.K, D.N*D.K, 4*D.K, 2^D.b, tlK, D.N*D.K, 14].sum := by
  unfold lengths
  refine congrArg List.sum ?_
  simp only [pkConstOps,List.map_cons,List.map_nil,TemplateWord.value,List.length_replicate,List.length_cons,
    List.length_nil,Lattices.Algo.length_encRM]

private theorem fieldsSw (D : Dims) : lengths (pkSwOps D) =
    [8, 2^14, 2*D.N, 1, D.N*D.K-1, 14, tlK, 1, 16].sum := by
  unfold lengths
  refine congrArg List.sum ?_
  simp only [pkSwOps,List.map_cons,List.map_nil,TemplateWord.value,List.length_replicate,List.length_cons,
    List.length_nil,Lattices.Algo.length_encRM]

private theorem fieldsPb (D : Dims) : lengths (pkPbOps D) =
    [D.b, 16, 4*D.K*(D.N*D.K), 16*D.K^3*(D.N*D.K), D.N*D.K, 2*D.K*(D.N*D.K), 2*D.K, gD D, pbOffHv D, pbOffhv D, pbOffAav D, pbOffAinv D, pbOffav D, pbOffcbv D, pbOffA0v D].sum := by
  unfold lengths
  refine congrArg List.sum ?_
  simp only [pkPbOps,List.map_cons,List.map_nil,TemplateWord.value,List.length_replicate,List.length_cons,
    List.length_nil,Lattices.Algo.length_encRM]

private theorem fieldsLp (D : Dims) : lengths (pkLpOps D) =
    [(16*D.K^3+4*D.K+1)*(D.N*D.K), D.mb, 2*D.K, ptND D, 1, D.N*D.K-1, D.N*D.K, 2*D.K*(D.N*D.K), (2^D.b-1)*(2*D.K)*(D.N*D.K), pkNZ D*D.mb, pkNR0 D*D.mb, pkNRin D*D.mb, 1, pbOffzr D, 2*D.b, 1].sum := by
  unfold lengths
  refine congrArg List.sum ?_
  simp only [pkLpOps,List.map_cons,List.map_nil,TemplateWord.value,List.length_replicate,List.length_cons,
    List.length_nil,Lattices.Algo.length_encRM]

private theorem walkPoly (block tables : ℕ) {N K : ℕ → ℕ} (hn : PolynomiallyBounded N) (hk : PolynomiallyBounded K) :
    PolynomiallyBounded (fun n => [8, block, 2*N n, 1, N n*K n-1, 14, tables, 1, 16].sum) := by
  simp only [List.sum_cons,List.sum_nil]
  key_poly

section
variable (F : ℕ → Dims) (db : ∀ n, (F n).b = 22)
    (hn : PolynomiallyBounded (fun n => (F n).N)) (hk : PolynomiallyBounded (fun n => (F n).K))
    (hm : PolynomiallyBounded (fun n => (F n).mb))
    (hp : PolynomiallyBounded (fun n => codecSize (mpkEnc (F n))))
    (hc : PolynomiallyBounded (fun n => (ctEnc (F n)).len))
    (hr : PolynomiallyBounded (fun n => (rawEnc (F n)).len))


include F db hn hk in
private theorem polyConst : PolynomiallyBounded (fun n => lengths (pkConstOps (F n))) := by
  simp only [fieldsConst,List.sum_cons,List.sum_nil,gD,Lattices.gGen,db]
  key_poly

include F hn hk in
private theorem polySw : PolynomiallyBounded (fun n => lengths (pkSwOps (F n))) := by
  exact (walkPoly (2^14) tlK hn hk).mono_of_le (fun n => (fieldsSw (F n)).le)

include F db hn hk hp hc in
private theorem polyPb : PolynomiallyBounded (fun n => lengths (pkPbOps (F n))) := by
  have hpo := ((PolynomiallyBounded.const 5).mul hp).mono_of_le fun n => pubOffsets (F n)
  have hco := ((PolynomiallyBounded.const 2).mul hc).mono_of_le fun n => ctOffsets (F n)
  have ho (f : Dims → ℕ) (h : ∀ D, f D ≤ pbOffHv D + pbOffav D + pbOffA0v D + pbOffAinv D + pbOffAav D) :
      PolynomiallyBounded (fun n => f (F n)) := hpo.mono_of_le fun n => h _
  have h1 := ho pbOffHv (by intros; omega)
  have h2 := ho pbOffav (by intros; omega)
  have h3 := ho pbOffA0v (by intros; omega)
  have h4 := ho pbOffAinv (by intros; omega)
  have h5 := ho pbOffAav (by intros; omega)
  have h6 : PolynomiallyBounded (fun n => pbOffhv (F n)) := hco.mono_of_le fun n => Nat.le_add_right _ _
  have h7 : PolynomiallyBounded (fun n => pbOffcbv (F n)) := hco.mono_of_le fun n => Nat.le_add_left _ _
  simp only [fieldsPb,List.sum_cons,List.sum_nil,gD,Lattices.gGen,db]
  key_poly

include F db hn hk hm hr in
private theorem polyLp : PolynomiallyBounded (fun n => lengths (pkLpOps (F n))) := by
  have h8 := hr.mono_of_le fun n => rawOffset (F n)
  have N (D : Dims) : (setting D).τ = D.K := rfl
  simp only [fieldsLp,List.sum_cons,List.sum_nil,gD,Lattices.gGen,pkNZ,pkNR0,pkNRin,ptND,
    Pos,Dig,Col,Enum.length_prod,len_fin,show w8.len = 16 from by decide,N,db]
  key_poly

include F db hk hm in
private theorem polySl : PolynomiallyBounded (fun n => nSl (F n)) := by
  simp only [nSl,length_seRestL,db]; key_poly

include F db hn hk hm hp hc hr in
private theorem familyBudget : PolynomiallyBounded (fun n => budget (F n)) := by
  exact (((((((((polyConst F db hn hk).add (polySw F hn hk)).add (polyPb F db hn hk hp hc)).add
    (polyLp F db hn hk hm hr)).add (polySl F db hk hm)).add hm).add (.const (cpLen-predLen))).add hk).add hn).add (.const 1)
end

private theorem publicLen (D : Dims) : codecSize (mpkEnc D) = EncW.fixedSize (mpkEnc D) := rfl
private theorem cipherLen (D : Dims) : (ctEnc D).len = EncW.fixedSize (ctEnc D) := rfl
private theorem rawLen (D : Dims) : (rawEnc D).len = (w8Codes (rawEnc D)).nS := rfl

theorem polynomial_budget : PolynomiallyBounded (fun n => budget (dims n)) :=
  familyBudget dims (fun _ => rfl) polynomial_degree polynomial_modulusBits polynomial_columns
    (polynomial_enc_public.mono_of_le fun n => (publicLen (dims n)).le)
    (polynomial_ciphertext.mono_of_le fun n => (cipherLen (dims n)).le)
    (polynomial_raw.mono_of_le fun n => (rawLen (dims n)).le)

end AdvancedEncryption.ExpLUT.Asymptotic.MidCost.Packet
