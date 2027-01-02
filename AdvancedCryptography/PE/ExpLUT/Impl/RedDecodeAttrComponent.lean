import PE.ExpLUT.Impl.RedDecodeAttrRun
import SigabaNeoStd.Machines.ComponentMachine.Unary
import SigabaNeoStd.Machines.Prog.Macros

/-!
# `DecodeAttr` on column primitives

The machine of `DecodeAttr⟨k, L, W⟩` (`DecodeAttrTM.prog`, see `RedDecodeAttrProg`): `1^k` and
`1^(8k)` from the parameter `k` (`unaryB`), then `k` rounds of eight positions of the query word
and eight shifts of the byte into the output, then the verdict at position `8 k`. Every round
sweeps all words, among them `q` (`L` bits), `ql` (`W` bits) and `1^(8k)`, so the time is
`Θ((8 k + 1) (L + W + 8 k + 1))`.
-/

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Words SigabaNeo.ComponentMachines.Shift
open AdvancedCryptography.ExpLUT.Arch

namespace DecodeAttrTM

/-! ### Correctness -/

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : DecodeAttr.Admissible ps xs) :
    ∃ k L W q l, ps = [k, L, W] ∧ xs = [q, [l]] ∧ q.length = L ∧ (∀ y ∈ q, y < 2) ∧
      l < 2 ^ W := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [k, L, W], [q, l], _, _ =>
    simp [DecodeAttr, pt, Component.env, Size.eval, List.lookup] at hsh
    obtain ⟨⟨hq, hqb⟩, ⟨hl1, hlb⟩⟩ := hsh
    match l, hl1 with
    | [l], _ =>
      exact ⟨k, L, W, q, l, rfl, rfl, hq, fun y hy => Nat.lt_succ_of_le (hqb y hy),
        by simpa using hlb⟩

theorem inputStore_eq (k L W l : ℕ) (q : List ℕ) :
    DecodeAttr.inputStore 24 [k, L, W] [q, [l]] =
      ofList (l0 (Component.bitsBE (Nat.size k) k) (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W)
        (q.flatMap (Component.bitsBE 1)) (Component.bitsBE W l)) := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, DecodeAttr, pt, Component.env, Size.eval, List.lookup, l0]

theorem bitsVal_k8 (a0 : List Bool) : bitsVal (a0 ++ [false, false, false]) = 8 * bitsVal a0 := by
  have e : a0 ++ [false, false, false] = ((a0 ++ [false]) ++ [false]) ++ [false] := by simp
  rw [e, bitsVal_append_one, bitsVal_append_one, bitsVal_append_one]
  simp; ring

theorem csOk (a0 a1 a2 Q Lb : List Bool) {W : ℕ} (h : Lb.length = W) :
    CsOk (c0 a0 a1 a2 Q Lb) W := by subst h; exact ⟨rfl, rfl⟩

theorem binv0 (k W l : ℕ) (Q : List Bool) (hl : l < 2 ^ W) :
    BInv W l Q k 0 (m0 (Component.bitsBE (Nat.size k) k) Q (Component.bitsBE W l)) where
  p := ⟨rfl, Component.length_bitsBE _ _, by simp [m0, bitsVal_bitsBE, Nat.mod_eq_of_lt hl],
    by simp [m0], by simp [m0]⟩
  bt := rfl
  y := by simp [m0, bitsVal_k8, bitsVal_bitsBE_size, enc]

theorem ofList_outL (b : Bool) (y : List Bool) :
    (ofList (outL b y) : Tape.Store 24) = ofList [[b], y] := by
  funext i
  fin_cases i <;> rfl

/-- **Correctness**: the program writes the outputs of `DecodeAttr` on the first tapes. -/
theorem run_prog_eq {ps : List ℕ} {xs : List (List ℕ)} (hx : DecodeAttr.Admissible ps xs) :
    run prog (DecodeAttr.inputStore 24 ps xs) =
      DecodeAttr.outputStore0 24 ps (DecodeAttr.meaning ps xs []) := by
  obtain ⟨k, L, W, q, l, rfl, rfl, hql, hqb, hl⟩ := admissible hx
  rw [inputStore_eq, Ops.flatMap_bitsBE_one hqb]
  set a0 := Component.bitsBE (Nat.size k) k
  set Q := natsToBits q
  set Lb := Component.bitsBE W l
  have hk : bitsVal a0 = k := bitsVal_bitsBE_size k
  have hc := csOk a0 (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W) Q Lb
    (Component.length_bitsBE W l)
  obtain ⟨hmain, hinv⟩ := run_main hc hl (binv0 k W l Q hl) (List.replicate (bitsVal a0) true)
    (by simp [hk])
  simp only [prog, main, rest, seqs, run_seq]
  rw [run_pre, run_una1', run_una2', run_mid, hmain, ← run_seq, run_fin, okF_eq hc hl hinv,
    hinv.y, ofList_outL]
  show _ = ofList (DecodeAttr.words [k, L, W] DecodeAttr.outputs
    [[(decide ((queryWord L q l).length = 8 * k)).toNat], bytesOf k (queryWord L q l)])
  have hw : queryWord L q l = wd l Q := by simp [queryWord, wd, Q, Ops.fit_of_length hql]
  rw [hw]
  simp only [Component.words, DecodeAttr, pt, Size.eval, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.map_nil, Nat.sub_self, Nat.mul_zero,
    List.replicate_zero, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  congr 3
  · cases decide ((wd l Q).length = 8 * k) <;> rfl
  · simp [enc, bytesOf, List.flatMap_map]

/-! ### Time independent of the data -/

theorem obl_posStep : posStep.Obl := by unfold posStep; simp only [seqs]; oblTac
theorem obl_flushStep : flushStep.Obl := by unfold flushStep push sin; oblTac
theorem obl_body : body.Obl := .seq (obl_repS obl_posStep 7) (obl_repS obl_flushStep 7)
theorem obl_outP : outP.Obl := by unfold outP; simp only [seqs]; oblTac

/-- The public tapes: `k`, its copy followed by `000`, and the scratch of `unaryB`. -/
def PP : Finset (Fin 24) := {0, 19, 20}

theorem obp_main : ObP PP main := by
  unfold main rest pre mid fin
  simp only [seqs]
  refine .seq (by obp_tac) (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide)
    (by decide)) (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
    (.seq (by obp_tac) (.seq (.loop _ (ObP.of_obl obl_body rfl ?_)) (by obp_tac)))))
  intro t ht
  simp only [PP, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> exact preserves_of_preservesB rfl

theorem wf : prog.WF := wf_of_wfB rfl
theorem coinFree : prog.CoinFree := rfl
theorem charges : prog.charges = true := rfl

theorem implements :
    (toComponent (progM (relay DecodeAttr prog))).Implements DecodeAttr
      fun ps => exactTime (relay DecodeAttr prog) (canon DecodeAttr 24 ps) :=
  implements_progT DecodeAttr prog wf coinFree (fun _ => rfl) (by simp [DecodeAttr])
    (fun _ _ hx => obP_seq_obl obp_main obl_outP (agree_canon DecodeAttr (P := PP)
      (fun i hi => by
        simp only [PP, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> simp [ParamOrBlank, DecodeAttr]) hx))
    fun _ _ hx => run_prog_eq hx

end DecodeAttrTM

end AdvancedCryptography.ExpLUT.Red
