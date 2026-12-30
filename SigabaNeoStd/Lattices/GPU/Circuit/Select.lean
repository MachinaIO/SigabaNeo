import SigabaNeoStd.Lattices.GPU.Circuit.Vector
import SigabaNeoStd.Lattices.GPU.Run.Bytes
import SigabaNeoStd.Lattices.GPU.Run.RnsSelectRun

/-! The selector port is a whole byte. Any nonzero value chooses the first vector. -/
namespace SigabaNeo.Lattices.GPU.Rns
open Fixed Hardware Hardware.PTX PtxSym
open Fixed.Unsigned (Word)

def select (p : RnsLimbParam) (h : rnsLimbFits p) :=
  let w := wordsWidth p.N h.1
  let f := Unsigned.first octet w w
  let u := Unsigned.second octet w w
  let v := Unsigned.third octet w w
  Unsigned.threeInputs ⟨"RnsSelect", by decide⟩ w
    (Word.choose (f.eq (.constant octet.n 0)) v u)

def selectGPU (p : RnsLimbParam) (h : rnsLimbFits p) :
    Kernel 3 [.uint octet, port p.N h.1, port p.N h.1] [port p.N h.1] where
  image := rnsSelectArt
  call x := ⟨singleThreadPtxConfig, [UInt64.ofNat p.N],
    ![oneByte ⟨(x.get .here).data⟩, buffer (n := p.N) (x.get (.prev .here)).data,
      buffer (n := p.N) (x.get (.prev (.prev .here))).data], fun _ => 8*p.N, 0⟩
  coinBytes := 0
  run x _ := .cons (if (x.get .here).data = 0 then x.get (.prev (.prev .here))
                     else x.get (.prev .here)) .nil
  encode := encodeOutput h.1
  faithful := encodeOutput_injective h.1

private theorem byte_zero (x : BitVec 8) : ((⟨x⟩ : UInt8) == 0) = true ↔ x = 0 := by
  rw [beq_iff_eq, ← UInt8.toBitVec_inj]
  rfl

theorem select_correct (p : RnsLimbParam) (h : rnsLimbFits p) :
    (selectGPU p h).Correct (select p h) := by
  refine ⟨⟨rnsSelect_prog, rnsSelect_ptx_decoded, ?_⟩, rfl, ?_⟩
  · intro x
    match x with
    | .cons ⟨f⟩ (.cons ⟨u⟩ (.cons ⟨v⟩ .nil)) =>
      let a := buffer (n := p.N) u
      let b := buffer (n := p.N) v
      have ha : a.size = 8*p.N := buffer_size _
      have hb : b.size = 8*p.N := buffer_size _
      refine ⟨?_, ?_⟩
      · have hn := h.2.1
        change Call.Fits (o := 1) ⟨singleThreadPtxConfig, [UInt64.ofNat p.N], ![oneByte ⟨f⟩, a, b], fun _ => 8*p.N, 0⟩ 0
        have hf : (oneByte ⟨f⟩).size = 1 := rfl
        simp only [Call.Fits, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
          Matrix.cons_val_zero, Matrix.cons_val_succ, hf, ha, hb, List.length_cons, List.length_nil]
        omega
      · intro r hr
        rw [empty_of_size hr]
        have he := rnsSelect_ptx_terminates p h ![oneByte ⟨f⟩, a, b] rfl ha hb
        change ptxSemantics.Terminates rnsSelect_prog (some singleThreadPtxConfig)
          [UInt64.ofNat p.N] 3 1 ![oneByte ⟨f⟩, a, b] (fun _ => 8) ByteArray.empty (fun _ => 8*p.N)
          (fun _ => 8) 0 [] 0 (fun _ => if (⟨f⟩ : UInt8) == 0 then b else a) at he
        change ptxSemantics.Terminates rnsSelect_prog (some singleThreadPtxConfig)
          [UInt64.ofNat p.N] 3 1 ![oneByte ⟨f⟩, a, b] (fun _ => 8) ByteArray.empty (fun _ => 8*p.N)
          (fun _ => 8) 0 [] 0 (fun _ => buffer (n := p.N)
            (if f = 0 then (⟨v⟩ : Val (port p.N h.1)) else ⟨u⟩).data)
        by_cases hf : f = 0
        · rw [ite_eq_left hf]
          simpa only [ite_eq_left ((byte_zero f).mpr hf)] using he
        · rw [ite_eq_right hf]
          simpa only [ite_eq_right (mt (byte_zero f).mp hf)] using he
  · intro x _
    match x with
    | .cons ⟨f⟩ (.cons ⟨u⟩ (.cons ⟨v⟩ .nil)) =>
      let w := wordsWidth p.N h.1
      let z := Word.choose ((Unsigned.first octet w w).eq (.constant octet.n 0))
        (Unsigned.third octet w w) (Unsigned.second octet w w)
      let env : (Unsigned.ternary octet w w).Input := (f, u, v)
      have he : z.bits env = if f = 0 then v else u := by
        unfold z
        rw [Word.bits_choose, Word.test_eq, Word.bits_constant]
        exact if_congr decide_eq_true_iff rfl rfl
      change Bundle.cons (if f = 0 then (⟨v⟩ : Val (port p.N h.1)) else ⟨u⟩) .nil =
        Bundle.cons ⟨z.bits env⟩ .nil
      rw [he]
      split <;> rfl

end SigabaNeo.Lattices.GPU.Rns
