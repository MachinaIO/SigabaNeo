import PE.ExpLUT.ReductionOracleRead
import SigabaNeoStd.Examples.Regev.ReductionOracleWrite

/-!
# The replaced oracle nodes: writing the answer

`run_writeAnswer`: the node `Red.writeAnswer` writes the answer word held in `r.ans` (its bits) and
`r.al` (its length) into the adversary's output regions exactly as the adversary's oracle node
writes `Program.wordIn` of the answer (`WR`). As in the Regev reduction
(`SigabaNeoStd.Examples.Regev.ReductionOracleWrite`).
-/

set_option linter.unusedSimpArgs false
set_option linter.overlappingInstances false

noncomputable section

namespace AdvancedEncryption.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Graph SigabaNeo.Graph.OracleXf Cslib
open SigabaNeo.Examples.Regev (PortWrite LenRegion)
open SigabaNeo.Examples.Regev.Red.OracleProof (WR shOut tail_of_length_one guardM_true')

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)

/-! ### The adversary's regions -/

theorem hosts_rg : HostsBuffers (rgraph C A kA a) A ap := by
  intro b
  have h1 : (ownBuffers C).find? (fun x => x.name == ap ++ b) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simpa using (fresh_own C x hx).ne_append b
  have h2 : (A.buffers.map (Buffer.prefixed ap)).find? (fun x => x.name == ap ++ b) =
      (A.buffers.find? (fun x => x.name == b)).map (Buffer.prefixed ap) := by
    rw [List.find?_map]
    congr 1
    congr 1
    funext x
    simp [Buffer.prefixed, Function.comp, append_left_inj']
  simp only [Implementation.buffer?, rgraph, List.find?_append, h1, h2, Option.none_or]

private theorem put_fresh' {sW : Store} (hW : ∀ e ∈ sW, Fresh ap e.1) (b : String)
    (x : Array ℕ) : sW.put (ap ++ b) x = sW := by
  induction sW with
  | nil => rfl
  | cons e s ih =>
    have hx : ¬ e.1 = ap ++ b := (hW _ List.mem_cons_self).ne_append b
    simp only [Store.put, List.map_cons, hx, ite_false, List.cons.injEq] at ih ⊢
    exact ⟨trivial, ih fun e he => hW e (List.mem_cons_of_mem _ he)⟩

theorem put_Eg_prefixed (F : String → List ℕ) (s : Store) (b : String) (x : Array ℕ) :
    (Eg C F ++ s.prefixed ap).put (ap ++ b) x = Eg C F ++ (s.put b x).prefixed ap := by
  have : (Eg C F ++ s.prefixed ap).put (ap ++ b) x =
      (Eg C F).put (ap ++ b) x ++ (s.prefixed ap).put (ap ++ b) x := by
    simp [Store.put]
  rw [this, put_fresh' (fresh_Eg C F), Store.prefixed_put]

/-- Writing a region of the adversary. -/
theorem writeRef_pre {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
    (κ : ℕ) (F : String → List ℕ) (s : Store) (env : String → ℕ) (r : Ref) (ys : List ℕ) :
    (writeRef (rgraph C A kA a) κ (Eg C F ++ s.prefixed ap) env (r.prefixed ap) ys : m Store) =
      writeRef A κ s env r ys >>= fun s' => pure (Eg C F ++ s'.prefixed ap) := by
  simp only [writeRef, Ref.prefixed,
    SigabaNeo.Examples.Regev.Red.get_prefixed' (fresh_Eg C F), hosts_rg C A kA a r.buf,
    bind_assoc]
  congr 1; funext x
  cases A.buffer? r.buf with
  | none => simp [-bind_pure_comp]
  | some b =>
    simp only [Option.map_some, Buffer.prefixed, bind_assoc, LawfulFailure.pure_eq, pure_bind,
      put_Eg_prefixed]
    rfl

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
  have hlo := mem_l C
  simp [Node.run, oLR, LenRegion, Arch.pt, SigabaNeo.Examples.Regev.pt, IR.env, IR.randAt, fr,
    guardM, Size.eval, cs, readRef_Eg, Index.eval, SigabaNeo.Examples.Regev.elem,
    SigabaNeo.Examples.Regev.port, SigabaNeo.Examples.Regev.par, List.getD, HB_coins_zero,
    hl, hlv, hlo, writeRef_pre, eval_wexp, List.lookup, ownW_l]

theorem run_lenRegions (F : String → List ℕ) (env : String → ℕ) (lv : ℕ) (hl : F "r.l" = [lv])
    (hlv : lv < 2 ^ C.W) (n w : ℕ) (ans : List Bool) (hlv' : lv = min ans.length (n * w) % 2 ^ C.W)
    (hW : min ans.length (n * w) < 2 ^ C.W) :
    ∀ (rest : List (Ref × Size)) (s : Store),
      Node.runAll (rgraph C A kA a) kA HB
          ((pre A rest).map fun (r, c, w) => .call oLR [c, w, cs C.W] [fr "r.l"] [r]) env
          (Eg C F ++ s.prefixed ap) =
        (rest.zip ((shOut A kA env rest).map fun (m, w') => (List.range m).map fun k =>
            if k = 0 then min ans.length (n * w) % 2 ^ w' else 0)).foldlM
          (fun s ((r, c), y) => do
            guardM (y.length = c.eval kA env)
            writeRef A kA s env r y) s >>= fun s' => pure (Eg C F ++ s'.prefixed ap)
  | [], s => by simp [pre, shOut]
  | (r, c) :: rest, s => by
    simp only [pre, shOut, List.map_cons, Node.runAll_cons, List.zip_cons_cons,
      List.foldlM_cons, List.length_map, List.length_range, decide_true, guardM_true',
      LawfulFailure.pure_eq, pure_bind, bind_assoc]
    rw [run_lenRegion C A kA a F s env r c lv hl hlv, bind_assoc, hlv', Nat.mod_eq_of_lt hW]
    congr 1; funext s'
    rw [pure_bind]
    have := run_lenRegions F env lv hl hlv n w ans hlv' hW rest s'
    simp only [pre, shOut] at this
    rw [this]

section PW
variable (x y z w : ℕ)
theorem pw_params : PortWrite.params = ["c", "w", "L", "W"] := rfl
theorem pw_inputs : PortWrite.inputs = [Arch.pt "y" (.var "L") 1, Arch.pt "k" 1 (.var "W")] := rfl
theorem pw_outputs : PortWrite.outputs =
    [Arch.pt "x" (.var "c") (.var "w"), Arch.pt "l" 1 (.var "W")] := rfl
theorem pw_rand : PortWrite.rand = 0 := rfl
theorem pw_require : PortWrite.require = fun _ _ => true := rfl
theorem pw_c : PortWrite.env [x, y, z, w] "c" = x := by simp only [IR.env, pw_params]; rfl
theorem pw_w : PortWrite.env [x, y, z, w] "w" = y := by simp only [IR.env, pw_params]; rfl
theorem pw_L : PortWrite.env [x, y, z, w] "L" = z := by simp only [IR.env, pw_params]; rfl
theorem pw_W : PortWrite.env [x, y, z, w] "W" = w := by simp only [IR.env, pw_params]; rfl
theorem pw_meaning (ps : List ℕ) (xs : List (List ℕ)) (r : List Bool) :
    PortWrite.meaning ps xs r =
      [SigabaNeo.Examples.Regev.chunks (ps.getD 0 0) (ps.getD 1 0)
        ((SigabaNeo.Examples.Regev.natsToBits
          (SigabaNeo.Examples.Regev.fit (ps.getD 2 0) (xs.getD 0 []))).take ((xs.getD 1 []).headD 0)),
       [min ((SigabaNeo.Examples.Regev.natsToBits
          (SigabaNeo.Examples.Regev.fit (ps.getD 2 0) (xs.getD 0 []))).take
            ((xs.getD 1 []).headD 0)).length (ps.getD 0 0 * ps.getD 1 0) % 2 ^ ps.getD 3 0]] := rfl
end PW

theorem run_portWrite (F : String → List ℕ) (s : Store) (env : String → ℕ) (r : Ref) (c : Size)
    (kv : ℕ) (ans : List Bool)
    (hylen : (F "r.ans").length = C.Lans) (hyb : ∀ x ∈ F "r.ans", x < 2) (hkv : F "r.al" = [kv])
    (hkv2 : kv < 2 ^ C.W) (hans : (Arch.natsToBits (F "r.ans")).take kv = ans)
    (hl : (F "r.l").length = 1) :
    Node.run (rgraph C A kA a) kA HB
        (.call oPW [c, wexp A r.buf, cs C.Lans, cs C.W] [fr "r.ans", fr "r.al"]
          [r.prefixed ap, fr "r.l"]) env
        (Eg C F ++ s.prefixed ap) =
      writeRef A kA s env r (Arch.chunks (c.eval kA env) (widthAt A kA env r) ans) >>= fun s' =>
        pure (Eg C (Function.update F "r.l"
          [min ans.length (c.eval kA env * widthAt A kA env r) % 2 ^ C.W]) ++ s'.prefixed ap) := by
  have hyo := mem_ans C
  have hko := mem_al C
  have hlo := mem_l C
  simp only [Node.run, oPW, pw_inputs, pw_outputs, pw_rand, pw_meaning, Arch.pt, IR.randAt, fr,
    cs, HB_coins_zero, List.zipWith_cons_cons, List.zipWith_nil_right, List.mapM_cons, List.mapM_nil,
    List.length_cons, List.length_nil, and_self, decide_true, guardM_true', pure_bind, bind_assoc,
    LawfulFailure.pure_eq, Size.eval, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_left, List.zip_nil_right, List.all_cons, List.all_nil,
    List.getD_cons_zero, List.getD_cons_succ, List.foldlM_cons,
    List.foldlM_nil, pw_c, pw_w, pw_L, pw_W, pw_require]
  have hi0 : ∀ b : String, ({ buf := b } : Ref).idx.eval kA env = 0 := fun b => by
    simp [Index.eval]
  rw [readRef_Eg C kA F _ env _ _ hyo (by rw [hi0, hylen]; omega),
    readRef_Eg C kA F _ env _ _ hko (by rw [hi0, hkv]; simp)]
  simp only [hi0, List.drop_zero, hkv, List.take_succ_cons, List.take_zero, pure_bind,
    List.take_of_length_le (le_of_eq hylen), List.all_cons, List.all_nil, hkv2, decide_true,
    Bool.and_true, LawfulFailure.pure_eq]
  have hi1 : Index.eval kA env {} = 0 := by simp [Index.eval]
  have hall : ((F "r.ans").all fun x => decide (x < 2 ^ 1)) = true := by
    simpa using hyb
  simp only [hi1, List.drop_zero, List.take_of_length_le (le_of_eq hylen), List.take_succ_cons,
    List.take_zero, List.all_cons, List.all_nil, hkv2, decide_true, Bool.and_true, hall,
    guardM_true', pure_bind, List.headD_cons, eval_wexp, LawfulFailure.pure_eq,
    SigabaNeo.Examples.Regev.fit_of_length hylen, ← chunks_eq, ← natsToBits_eq, hans]
  rw [writeRef_pre, bind_assoc]
  rw [natsToBits_eq, hans]
  have gk : ∀ (q : Bool) (k : Unit → NB Store), q = true → (guardM q >>= k) = k () := by
    rintro q k rfl; simp [guardM]
  rw [gk _ _ (by simpa using hyb)]
  congr 1; funext s'
  rw [pure_bind, writeRef_rg C A kA a kA F s' env { buf := "r.l" } _ hlo
    (by rw [hi1, hl]; simp)
    (by
      rw [show ({ buf := "r.l" } : Ref).buf = "r.l" from rfl, ownW_l]
      intro y hy
      simp only [List.mem_singleton] at hy
      rw [hy]; exact Nat.mod_lt _ (Nat.two_pow_pos _))]
  rw [show ({ buf := "r.l" } : Ref) = fr "r.l" from rfl,
    updR_full kA env F "r.l" _ (by simp [hl])]
  exact pure_bind _ _

theorem run_writeAnswer (F : String → List ℕ) (s : Store) (env : String → ℕ)
    (outs : List (Ref × Size)) (kv : ℕ) (ans : List Bool)
    (hylen : (F "r.ans").length = C.Lans) (hyb : ∀ x ∈ F "r.ans", x < 2) (hkv : F "r.al" = [kv])
    (hkv2 : kv < 2 ^ C.W) (hans : (Arch.natsToBits (F "r.ans")).take kv = ans)
    (hlen : ans.length < 2 ^ C.W) (hl : (F "r.l").length = 1) :
    Node.run (rgraph C A kA a) kA HB (writeAnswer C (pre A outs) (fr "r.ans") C.Lans (fr "r.al"))
        env (Eg C F ++ s.prefixed ap) =
      WR A kA env outs s ans >>= fun s' => pure (Eg C (lUpd C A kA env F outs ans) ++ s'.prefixed ap) := by
  cases outs with
  | nil => simp [writeAnswer, pre, WR, lUpd]
  | cons rc rest =>
    obtain ⟨r, c⟩ := rc
    have hW : min ans.length (c.eval kA env * widthAt A kA env r) < 2 ^ C.W :=
      lt_of_le_of_lt (min_le_left _ _) hlen
    simp only [writeAnswer, pre, List.map_cons, Node.run_seq, Node.runAll_cons]
    rw [run_portWrite C A kA a F s env r c kv ans hylen hyb hkv hkv2 hans hl, bind_assoc]
    simp only [WR, shOut, List.map_cons, Program.wordIn, List.zip_cons_cons, List.foldlM_cons,
      List.length_map, List.length_range, decide_true, guardM_true', LawfulFailure.pure_eq,
      pure_bind, bind_assoc, lUpd, chunks_eq]
    congr 1; funext s1
    have := run_lenRegions C A kA a
      (Function.update F "r.l" [min ans.length (c.eval kA env * widthAt A kA env r) % 2 ^ C.W])
      env _ (by simp) (Nat.mod_lt _ (by positivity)) (c.eval kA env) (widthAt A kA env r) ans rfl hW
      rest s1
    simp only [pre, shOut] at this
    rw [this]

end AdvancedEncryption.ExpLUT.Red.Oracle

end
