import SigabaNeoStd.Lattices.GPU.Circuit.Draw
import SigabaNeoStd.Lattices.GPU.Circuit.Reply
import SigabaNeoStd.Lattices.GPU.Circuit.Trials
import SigabaNeoStd.Lattices.GPU.TapeWords
import SigabaNeoStd.Lattices.GPU.Run.Residue.Execution

/-! The two output limbs use one common draw. The circuit selects the first
accepted candidate before computing the two reductions. No independence
assumption about the limbs is needed for the joint distribution theorem. -/
namespace SigabaNeo.Lattices.GPU
open Fixed Hardware PtxSym
open Fixed.Unsigned (Word U64 Context Flag)

namespace Residue

variable {C : Context}

def limbNet (x : U64 C) (m q : UInt64) : U64 C :=
  x.sub ((shr (x.high (.lit m)) 16).mul (.lit q))

theorem limb_value (u : U64 C) (x : C.Input) (m q : UInt64) :
    (limbNet u m q).value x = limb (u.value x) m q := by
  simp only [limbNet, Word.value_sub, Word.value_mul, value_shr, value_hi, Word.value_lit, limb]

def packNet (a b : U64 C) : U64 C := (a.bitAnd (.lit 4294967295)).add (b.shiftLeft 32)

theorem pack_value (a b : U64 C) (x : C.Input) :
    (packNet a b).value x = pair (a.value x) (b.value x) := by
  apply UInt64.toNat_inj.mp
  rw [packNet, Word.value_add, Word.value_bitAnd, Word.value_lit, Word.value_shiftLeft,
    UInt64.toNat_add, UInt64.toNat_and, UInt64.toNat_ofNat', Nat.shiftLeft_eq, pair_nat,
    show (4294967295:UInt64).toNat = 2^32-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

def convert (u : U64 C) : U64 C :=
  u.share (.lit 0) fun v _ => packNet (limbNet v 18446462603027742721 65537)
    (limbNet v 15135600510994067767 79873)

theorem convert_value (u : U64 C) (x : C.Input) :
    (convert u).value x = pair (lower (u.value x)) (upper (u.value x)) := by
  rw [convert, Word.value_share, pack_value, limb_value, limb_value, Word.value_first]

def masked (v : Wires C) (i : ℕ) : U64 C := (v i).bitAnd (.lit 8589934591)

theorem masked_value (v : Wires C) (x : C.Input) (i : ℕ) :
    (masked v i).value x = UInt64.ofNat (((v i).value x).toNat % 2^33) := by
  rw [masked,Word.value_bitAnd,Word.value_lit]
  have he := and_low ((v i).value x).toNat (e := 33) (by decide)
  rw [UInt64.ofNat_toNat] at he
  exact he

def select (v : Wires C) (i t : ℕ) : Rns.Trial C :=
  Rns.firstBelow 5234636801 (masked v) id i t

private theorem valid (x : ℕ) (hx : x < 2^33) :
    (UInt64.ofNat x).toNat < (5234636801:UInt64).toNat ↔ x < modulus := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : x < 2^64)]
  rfl

theorem eval_select (v : Wires C) (x : C.Input) (b : ByteArray)
    (hv : ∀ i, (v i).value x = wordAt b i) (i t : ℕ) :
    ((select v i t).found.test x, (convert (select v i t).data).value x) = scan b i t := by
  unfold select
  induction t generalizing i with
  | zero =>
    simp only [Rns.firstBelow, convert_value, Flag.test_lit, Word.value_lit, scan]
    rfl
  | succ t ih =>
    rw [Rns.firstBelow,scan]
    simp only [convert_value] at ih
    simp only [convert_value, Flag.test_or, Word.value_choose, Word.value_lt, Word.value_lit, id,
      masked_value, hv, draw33, decide_eq_true_eq, valid _ (show (wordAt b i).toNat % 2^33 < 2^33 from
        Nat.mod_lt _ (by decide))]
    by_cases h : (wordAt b i).toNat % 2^33 < modulus
    · simp only [h, decide_true, Bool.true_or, ↓reduceIte]; rfl
    · simp only [h, decide_false, Bool.false_or, ↓reduceIte]
      exact ih (i+1)

def net (t : ℕ) (u : Word C (8*1024)) : Word C (1+64*1) :=
  let sel := select u.atWord 0 t
  let fail := Word.choose sel.found (.constant 1 0) (.constant 1 1)
  fail.cat (Word.collect (fun _ => convert sel.data) 1)

def value (r : Bool × UInt64) := sampleValue 1 (!r.1) (fun _ => r.2)

set_option exponentiation.threshold 8192 in
theorem net_eval (t : ℕ) (u : Word C (8*1024)) (x : C.Input) :
    value (scan (tapeBytes (u.bits x).toFin) 0 t) = .cons ⟨(net t u).bits x⟩ .nil := by
  let b := tapeBytes (n := 1024) (u.bits x).toFin
  have hv (i : ℕ) : (u.atWord i).value x = wordAt b i :=
    (Word.value_atWord u i x).trans (wordAt_tape (n := 128) (u.bits x) i).symm
  let sel := select u.atWord 0 t
  have h := eval_select u.atWord x b hv 0 t
  have hl : packWords 1 (fun _ => (scan b 0 t).2) =
      (Word.collect (fun _ => convert sel.data) 1).bits x :=
    packWords_eq_collect fun _ _ => congrArg Prod.snd h.symm
  have hh : BitVec.ofBool (!(scan b 0 t).1) =
      (Word.choose sel.found (.constant 1 0) (.constant 1 1)).bits x := by
    rw [Word.bits_choose, Word.bits_constant, Word.bits_constant,
      show (scan b 0 t).1 = sel.found.test x from congrArg Prod.fst h.symm]
    cases sel.found.test x <;> rfl
  have he : BitVec.ofBool (!(scan b 0 t).1) ++ packWords 1 (fun _ => (scan b 0 t).2) =
      (net t u).bits x := by
    rw [hh,hl,net,Word.bits_cat]
  exact congrArg (fun z => Bundle.cons (Val.mk (t := .uint (sampleWidth 1)) z) .nil) he

theorem encode_value (r : Bool × UInt64) :
    encodeSample 1 (value r) = ⟨status r.1, fun _ => ofWords 1 (fun _ => r.2)⟩ := by
  rw [value, encodeSample_value]
  cases r.1 <;> rfl

end Residue

namespace WordOps

def uniformResidueSample :=
  draw ⟨"UniformResidueSample", by decide⟩ (c := 1024) (by decide) (sampleWidth 1) (Residue.net 128)

def uniformResidueSampleGPU :=
  sampler (sampleWidth 1) uniformResidueArt [] 8 1024
    (fun b => Residue.value (Residue.scan b 0 128)) (encodeSample 1) (encodeSample_injective 1)

theorem uniformResidueSample_correct : uniformResidueSampleGPU.Correct uniformResidueSample := by
  unfold uniformResidueSampleGPU uniformResidueSample
  refine sampler_correct uniformResidue_ptx_decoded (by decide) ?_ (Residue.net_eval 128)
  intro b hb
  rw [Residue.encode_value]
  exact Residue.terminates b hb

theorem uniformResidueSample_distribution (x : Env []) :
    (uniformCoinBytes 1024).map (uniformResidueSampleGPU.run x) =
      uniformResidueSample.circuit.law x :=
  uniformResidueSample_correct.distribution x

theorem uniformResidueSample_readback (x : Env []) :
    (uniformCoinBytes 1024).map (fun b =>
      let r := Residue.scan b 0 128
      Reply.single (Residue.status r.1) (ofWords 1 (fun _ => r.2))) =
      (uniformResidueSample.circuit.law x).map (encodeSample 1) := by
  have h := uniformResidueSample_correct.readbackLaw x
  change (uniformCoinBytes 1024).map (fun b =>
      encodeSample 1 (Residue.value (Residue.scan b 0 128))) = _ at h
  simp only [Residue.encode_value] at h
  exact h

end WordOps
end SigabaNeo.Lattices.GPU
