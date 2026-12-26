import SigabaNeoStd.Examples.Regev.ReductionOracleBase

/-!
# The replaced oracle nodes: writing the answer

`run_writeAnswer`: the node `Red.writeAnswer` writes the answer word held in an own buffer into the
adversary's output regions exactly as the adversary's oracle node writes `Program.wordIn` of the
answer (`WR`).
-/

set_option linter.unusedSimpArgs false
set_option linter.overlappingInstances false

namespace SigabaNeo.Examples.Regev.Red.OracleProof

open SigabaNeo.Graph

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)

/-- The shapes of the output regions of an oracle node. -/
def shOut (env : String → ℕ) (outs : List (Ref × Size)) : List (ℕ × ℕ) :=
  outs.map fun (r, c) => (c.eval kA env, widthAt A kA env r)

/-- The adversary's writes of the answer `ans` into its output regions. -/
noncomputable def WR (env : String → ℕ) (outs : List (Ref × Size)) (s : Store) (ans : List Bool) : NB Store :=
  (outs.zip (Program.wordIn (shOut A kA env outs) ans)).foldlM (fun s ((r, c), y) => do
    guardM (y.length = c.eval kA env)
    writeRef A kA s env r y) s

/-- The renamed output regions, with their widths. -/
def preOuts (outs : List (Ref × Size)) : List (Ref × Size × Size) :=
  outs.map fun (r, c) => (r.prefixed ap, c, wexp A r.buf)

/-- The length the answer writes into `r.l`. -/
def lUpd (env : String → ℕ) (F : String → List ℕ) (outs : List (Ref × Size)) (ans : List Bool) :
    String → List ℕ :=
  match outs with
  | [] => F
  | (r, c) :: _ =>
    Function.update F "r.l" [min ans.length (c.eval kA env * widthAt A kA env r) % 2 ^ C.W]

theorem run_lenRegion (F : String → List ℕ) (s : Store) (env : String → ℕ) (r : Ref) (c : Size)
    (lv : ℕ) (hl : F "r.l" = [lv]) (hlv : lv < 2 ^ C.W) :
    Node.run (rgraph C A kA a) kA HB
        (.call oLR [c, wexp A r.buf, cs C.W] [fr "r.l"] [r.prefixed ap]) env
        (Eg C F ++ s.prefixed ap) =
      writeRef A kA s env r ((List.range (c.eval kA env)).map fun i =>
        if i = 0 then lv % 2 ^ widthAt A kA env r else 0) >>= fun s' =>
        pure (Eg C F ++ s'.prefixed ap) := by
  simp [Node.run, oLR, LenRegion, pt, IR.env, IR.randAt, fr, guardM, Size.eval, cs, readRef_Eg,
    ownNames, ownBuffers, scratch, cbuf, Index.eval, elem, port, par, List.getD, HB_coins_zero,
    hl, hlv, writeRef_pre, eval_wexp, List.lookup]

theorem run_lenRegions (F : String → List ℕ) (env : String → ℕ) (lv : ℕ) (hl : F "r.l" = [lv])
    (hlv : lv < 2 ^ C.W) (n w : ℕ) (ans : List Bool) (hlv' : lv = min ans.length (n * w) % 2 ^ C.W)
    (hW : min ans.length (n * w) < 2 ^ C.W) :
    ∀ (rest : List (Ref × Size)) (s : Store),
      Node.runAll (rgraph C A kA a) kA HB
          ((preOuts A rest).map fun (r, c, w) => .call oLR [c, w, cs C.W] [fr "r.l"] [r]) env
          (Eg C F ++ s.prefixed ap) =
        (rest.zip ((shOut A kA env rest).map fun (m, w') => (List.range m).map fun k =>
            if k = 0 then min ans.length (n * w) % 2 ^ w' else 0)).foldlM
          (fun s ((r, c), y) => do
            guardM (y.length = c.eval kA env)
            writeRef A kA s env r y) s >>= fun s' => pure (Eg C F ++ s'.prefixed ap)
  | [], s => by simp [preOuts, shOut]
  | (r, c) :: rest, s => by
    simp only [preOuts, shOut, List.map_cons, Node.runAll_cons, List.zip_cons_cons,
      List.foldlM_cons, List.length_map, List.length_range, decide_true, guardM_true',
      LawfulFailure.pure_eq, pure_bind, bind_assoc]
    rw [run_lenRegion C A kA a F s env r c lv hl hlv, bind_assoc, hlv', Nat.mod_eq_of_lt hW]
    congr 1; funext s'
    rw [pure_bind]
    have := run_lenRegions F env lv hl hlv n w ans hlv' hW rest s'
    simp only [preOuts, shOut] at this
    rw [this]

theorem run_portWrite (F : String → List ℕ) (s : Store) (env : String → ℕ) (r : Ref) (c : Size)
    (y k : String) (len kv : ℕ) (ans : List Bool)
    (hyo : y ∈ ownNames C) (hko : k ∈ ownNames C)
    (hylen : len ≤ (F y).length) (hyb : ∀ x ∈ F y, x < 2) (hkv : F k = [kv]) (hkv2 : kv < 2 ^ C.W)
    (hans : (natsToBits (fit len ((F y).take len))).take kv = ans) (hl : (F "r.l").length = 1) :
    Node.run (rgraph C A kA a) kA HB
        (.call oPW [c, wexp A r.buf, cs len, cs C.W] [fr y, fr k] [r.prefixed ap, fr "r.l"]) env
        (Eg C F ++ s.prefixed ap) =
      writeRef A kA s env r (chunks (c.eval kA env) (widthAt A kA env r) ans) >>= fun s' =>
        pure (Eg C (Function.update F "r.l"
          [min ans.length (c.eval kA env * widthAt A kA env r) % 2 ^ C.W]) ++ s'.prefixed ap) := by
  have hyb' : ∀ x ∈ (F y).take len, x ≤ 1 := fun x hx => by
    have := hyb x (List.mem_of_mem_take hx); omega
  have hal : ans.length = min kv len := by rw [← hans]; simp
  have hlo : "r.l" ∈ ownNames C := by simp [ownNames, ownBuffers, scratch, cbuf]
  simp [hal, min_assoc, eq_true hyb', hlo, ownW, ownBuffers, scratch, cbuf, writeRef_rg, Function.update_apply, Node.run, oPW, PortWrite, pt, IR.env, IR.randAt, fr, guardM, Size.eval, cs, readRef_Eg,
    Index.eval, elem, port, par, List.getD, HB_coins_zero, List.lookup, hyo, hko, hylen, hkv,
    hkv2, hyb', writeRef_pre, eval_wexp, hans]
  congr 1; funext s'
  rw [writeRef_rg]
  all_goals simp [ownW, ownBuffers, scratch, cbuf, Index.eval, Size.eval, hl, hlo,
    tail_of_length_one hl]
  rfl

theorem run_writeAnswer (F : String → List ℕ) (s : Store) (env : String → ℕ)
    (outs : List (Ref × Size)) (y k : String) (len kv : ℕ) (ans : List Bool)
    (hyo : y ∈ ownNames C) (hko : k ∈ ownNames C)
    (hylen : len ≤ (F y).length) (hyb : ∀ x ∈ F y, x < 2) (hkv : F k = [kv]) (hkv2 : kv < 2 ^ C.W)
    (hans : (natsToBits (fit len ((F y).take len))).take kv = ans) (hlen : ans.length < 2 ^ C.W)
    (hl : (F "r.l").length = 1) :
    Node.run (rgraph C A kA a) kA HB (writeAnswer C (preOuts A outs) (fr y) len (fr k)) env
        (Eg C F ++ s.prefixed ap) =
      WR A kA env outs s ans >>= fun s' => pure (Eg C (lUpd C A kA env F outs ans) ++ s'.prefixed ap) := by
  cases outs with
  | nil => simp [writeAnswer, preOuts, WR, lUpd]
  | cons rc rest =>
    obtain ⟨r, c⟩ := rc
    have hal : ans.length ≤ len := by rw [← hans]; simp
    have hW : min ans.length (c.eval kA env * widthAt A kA env r) < 2 ^ C.W :=
      lt_of_le_of_lt (min_le_left _ _) hlen
    simp only [writeAnswer, preOuts, List.map_cons, Node.run_seq, Node.runAll_cons]
    rw [run_portWrite C A kA a F s env r c y k len kv ans hyo hko hylen hyb hkv hkv2 hans hl,
      bind_assoc]
    simp only [WR, shOut, List.map_cons, Program.wordIn, List.zip_cons_cons, List.foldlM_cons,
      List.length_map, List.length_range, decide_true, guardM_true', LawfulFailure.pure_eq,
      pure_bind, bind_assoc, lUpd]
    congr 1; funext s1
    have := run_lenRegions C A kA a
      (Function.update F "r.l" [min ans.length (c.eval kA env * widthAt A kA env r) % 2 ^ C.W])
      env _ (by simp) (Nat.mod_lt _ (by positivity)) (c.eval kA env) (widthAt A kA env r) ans rfl hW
      rest s1
    simp only [preOuts, shOut] at this
    rw [this]

end SigabaNeo.Examples.Regev.Red.OracleProof
