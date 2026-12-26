import PE.ExpLUT.ReductionOracleLens
import SigabaNeoStd.Examples.Regev.ReductionOracleRead

/-!
# The replaced oracle nodes: reading the query

`run_readQuery`: the node `Red.readQuery` reads the adversary's input regions, with the checks of
the adversary's oracle node (`rdA`), and leaves the query word `Program.wordOf` of the regions in
`r.q` (its bits) and `r.ql` (its length) (`qk`). As in the Regev reduction
(`SigabaNeoStd.Examples.Regev.ReductionOracleRead`).
-/

set_option linter.unusedSimpArgs false
set_option linter.overlappingInstances false

noncomputable section

namespace AdvancedEncryption.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Graph SigabaNeo.Graph.OracleXf Cslib
open SigabaNeo.Examples.Regev (QueryRead portWord fit_of_length)
open SigabaNeo.Examples.Regev.Red.OracleProof (nb_bind_comm nb_guard_and readRef_bind_congr
  wordOf_cons_cons tail_of_length_one)

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)

theorem fit_eq : SigabaNeo.Examples.Regev.fit = Arch.fit := rfl
theorem bitsToNats_eq : SigabaNeo.Examples.Regev.bitsToNats = Arch.bitsToNats := rfl
theorem natsToBits_eq : SigabaNeo.Examples.Regev.natsToBits = Arch.natsToBits := rfl
theorem unchunk_eq : SigabaNeo.Examples.Regev.unchunk = Arch.unchunk := rfl
theorem chunks_eq : SigabaNeo.Examples.Regev.chunks = Arch.chunks := rfl

theorem HB_coins_zero : (HB.coins 0 : NB (List Bool)) = pure [] := by
  apply OptionT.ext
  simp [HB, SigabaNeo.Examples.Regev.coins_zero, ProbComp.eval_pure, OptionT.lift]

/-- Reading one input region of the adversary's oracle node, with its width check. -/
noncomputable def rdA (env : String → ℕ) (s : Store) (rc : Ref × Size) : NB (List ℕ × ℕ) := do
  let v ← readRef kA s env rc.1 (rc.2.eval kA env)
  guardM (v.all fun x => decide (x < 2 ^ widthAt A kA env rc.1))
  pure (v, widthAt A kA env rc.1)

theorem readRef_pre {m : Type → Type} [Monad m] [Alternative m] (κ : ℕ) (F : String → List ℕ)
    (s : Store) (env : String → ℕ) (r : Ref) (c : ℕ) :
    (readRef κ (Eg C F ++ s.prefixed ap) env (r.prefixed ap) c : m (List ℕ)) =
      readRef κ s env r c :=
  SigabaNeo.Examples.Regev.Red.readRef_prefixed' (fresh_Eg C F) κ s env r c

theorem eval_wexp (κ : ℕ) (env : String → ℕ) (r : Ref) :
    (wexp A r.buf).eval κ env = widthAt A κ env r := by
  simp only [wexp, widthAt]
  cases A.buffer? r.buf <;> rfl

theorem qk_qk (F : String → List ℕ) (b b' : List Bool) : qk C (qk C F b) b' = qk C F b' := by
  funext x
  simp only [qk, Function.update_apply]
  split_ifs <;> simp_all

theorem qk_foldl (F : String → List ℕ) (b : List Bool) (ps : List (List ℕ × ℕ)) :
    qk C (ps.foldl (fun G p => qk C G (Arch.unchunk p.2 p.1)) F) b = qk C F b := by
  induction ps generalizing F with
  | nil => rfl
  | cons p ps ih => simp only [List.foldl_cons, ih, qk_qk]

theorem qk_lengths (F : String → List ℕ) (b : List Bool) :
    (qk C F b "r.q").length = C.L ∧ (qk C F b "r.ql").length = 1 := by
  simp [qk, Function.update_apply, Arch.fit]

theorem foldl_qk_lengths (F : String → List ℕ) (hq : (F "r.q").length = C.L)
    (hk : (F "r.ql").length = 1) (ps : List (List ℕ × ℕ)) :
    ((ps.foldl (fun G p => qk C G (Arch.unchunk p.2 p.1)) F) "r.q").length = C.L ∧
      ((ps.foldl (fun G p => qk C G (Arch.unchunk p.2 p.1)) F) "r.ql").length = 1 := by
  induction ps generalizing F with
  | nil => exact ⟨hq, hk⟩
  | cons p ps ih =>
    simp only [List.foldl_cons]
    exact ih _ (qk_lengths C F _).1 (qk_lengths C F _).2

theorem updR_full (κ : ℕ) (env : String → ℕ) (F : String → List ℕ) (b : String) (ys : List ℕ)
    (h : (F b).length = ys.length) : updR κ env F (fr b) ys = Function.update F b ys := by
  simp only [updR, fr, Index.eval, sev0, List.map_nil, List.sum_nil, add_zero, List.take_zero,
    List.nil_append, zero_add]
  rw [List.drop_eq_nil_of_le (by omega), List.append_nil]

theorem run_qr1 (F : String → List ℕ) (s : Store) (env : String → ℕ) (r : Ref) (c : Size)
    (hq : (F "r.q").length = C.L) (hk : (F "r.ql").length = 1) :
    Node.run (rgraph C A kA a) kA HB
        (.call oQR [c, wexp A r.buf, cs 0, cs 0, cs C.L, cs C.W] [r.prefixed ap, fr "r.ql"]
          [fr "r.q", fr "r.ql"]) env (Eg C F ++ s.prefixed ap) =
      rdA A kA env s (r, c) >>= fun p =>
        pure (Eg C (qk C F (Arch.unchunk p.2 p.1)) ++ s.prefixed ap) := by
  have hko := mem_ql C
  have hqo := mem_q C
  simp [rdA, Node.run, oQR, QueryRead, Arch.pt, SigabaNeo.Examples.Regev.pt, IR.env, IR.randAt,
    fr, Size.eval, cs, readRef_Eg, Index.eval, SigabaNeo.Examples.Regev.elem,
    SigabaNeo.Examples.Regev.port, SigabaNeo.Examples.Regev.par, List.getD, HB_coins_zero,
    List.lookup, hko, hqo, hk, readRef_pre, eval_wexp]
  refine readRef_bind_congr _ _ _ _ _ fun v hv => ?_
  rw [fit_of_length hv]
  cases hg : (v.all fun x => decide (x < 2 ^ widthAt A kA env r))
  · simp [guardM]
  · simp only [guardM, if_true, LawfulFailure.pure_eq, pure_bind, portWord, if_pos rfl,
      fit_eq, bitsToNats_eq, unchunk_eq]
    rw [writeRef_rg C A kA a kA F s env { buf := "r.q" } _ hqo
      (by simp [Index.eval, hq, Arch.fit])
      (by
        rw [show ({ buf := "r.q" } : Ref).buf = "r.q" from rfl, ownW_q]
        intro y hy
        exact SigabaNeo.Examples.Regev.all_fit (by norm_num) (fun x hx => by
          simp only [Arch.bitsToNats, List.mem_map] at hx
          obtain ⟨b, -, rfl⟩ := hx; cases b <;> simp) y hy), pure_bind]
    rw [writeRef_rg C A kA a kA _ s env { buf := "r.ql" } _ hko
      (by simp [Index.eval, updR, Function.update_apply, hk])
      (by
        rw [show ({ buf := "r.ql" } : Ref).buf = "r.ql" from rfl, ownW_ql]
        intro y hy
        simp only [List.mem_singleton] at hy
        rw [hy]; exact Nat.mod_lt _ (Nat.two_pow_pos _))]
    simp only [map_pure]
    congr 2
    rw [show ({ buf := "r.q" } : Ref) = fr "r.q" from rfl, show ({ buf := "r.ql" } : Ref) = fr "r.ql" from rfl,
      updR_full kA env F "r.q" _ (by simp [hq, Arch.fit]),
      updR_full kA env _ "r.ql" _ (by simp [Function.update_apply, hk])]
    rfl

/-- The renamed regions of an oracle node, with their widths (the arguments of `handle`). -/
def pre (ins : List (Ref × Size)) : List (Ref × Size × Size) :=
  ins.map fun (r, c) => (r.prefixed ap, c, wexp A r.buf)

theorem run_qr2 (F : String → List ℕ) (s : Store) (env : String → ℕ) (r r' : Ref) (c c' : Size)
    (hq : (F "r.q").length = C.L) (hk : (F "r.ql").length = 1) :
    Node.run (rgraph C A kA a) kA HB
        (.call oQR [c, wexp A r.buf, c', wexp A r'.buf, cs C.L, cs C.W] [r.prefixed ap, r'.prefixed ap]
          [fr "r.q", fr "r.ql"]) env (Eg C F ++ s.prefixed ap) =
      rdA A kA env s (r, c) >>= fun p => rdA A kA env s (r', c') >>= fun p' =>
        pure (Eg C (qk C F (Program.wordOf [p, p'])) ++ s.prefixed ap) := by
  have hko := mem_ql C
  have hqo := mem_q C
  simp only [rdA, bind_assoc, LawfulFailure.pure_eq, pure_bind]
  simp [Node.run, oQR, QueryRead, Arch.pt, SigabaNeo.Examples.Regev.pt, IR.env, IR.randAt,
    fr, Size.eval, cs, Index.eval, SigabaNeo.Examples.Regev.elem,
    SigabaNeo.Examples.Regev.port, SigabaNeo.Examples.Regev.par, List.getD, HB_coins_zero,
    List.lookup, readRef_pre, eval_wexp]
  refine readRef_bind_congr _ _ _ _ _ fun v hv => ?_
  conv_rhs => rw [nb_bind_comm]
  refine readRef_bind_congr _ _ _ _ _ fun v' hv' => ?_
  rw [nb_guard_and, bind_assoc]
  congr 1; funext u
  have e : portWord (widthAt A kA env r) (Size.eval kA env c')
      (SigabaNeo.Examples.Regev.fit (Size.eval kA env c) v)
      (v'.head?.getD 0) = Program.wordOf [(v, widthAt A kA env r), (v', widthAt A kA env r')] := by
    rw [fit_of_length hv]
    cases v' with
    | nil => simp at hv'; simp [portWord, ← hv', Program.wordOf, SigabaNeo.Examples.Regev.unchunk]
    | cons x t =>
      have : Size.eval kA env c' ≠ 0 := by simp at hv'; omega
      simp [portWord, this, Program.wordOf, SigabaNeo.Examples.Regev.unchunk]
  rw [e]
  simp only [fit_eq, bitsToNats_eq]
  rw [writeRef_rg C A kA a kA F s env { buf := "r.q" } _ hqo
    (by simp [Index.eval, hq, Arch.fit])
    (by
      rw [show ({ buf := "r.q" } : Ref).buf = "r.q" from rfl, ownW_q]
      intro y hy
      exact SigabaNeo.Examples.Regev.all_fit (by norm_num) (fun x hx => by
        simp only [Arch.bitsToNats, List.mem_map] at hx
        obtain ⟨b, -, rfl⟩ := hx; cases b <;> simp) y hy), pure_bind]
  rw [writeRef_rg C A kA a kA _ s env { buf := "r.ql" } _ hko
    (by simp [Index.eval, updR, Function.update_apply, hk])
    (by
      rw [show ({ buf := "r.ql" } : Ref).buf = "r.ql" from rfl, ownW_ql]
      intro y hy
      simp only [List.mem_singleton] at hy
      rw [hy]; exact Nat.mod_lt _ (Nat.two_pow_pos _))]
  try simp only [map_pure, pure_bind]
  congr 2
  rw [show ({ buf := "r.q" } : Ref) = fr "r.q" from rfl,
    show ({ buf := "r.ql" } : Ref) = fr "r.ql" from rfl,
    updR_full kA env F "r.q" _ (by simp [hq, Arch.fit]),
    updR_full kA env _ "r.ql" _ (by simp [Function.update_apply, hk])]
  rfl

theorem run_extras (env : String → ℕ) (s : Store) :
    ∀ (rest : List (Ref × Size)) (F : String → List ℕ), (F "r.q").length = C.L →
      (F "r.ql").length = 1 →
      Node.runAll (rgraph C A kA a) kA HB ((pre A rest).map fun (r, c, w) =>
          .call oQR [c, w, cs 0, cs 0, cs C.L, cs C.W] [r, fr "r.ql"] [fr "r.q", fr "r.ql"]) env
          (Eg C F ++ s.prefixed ap) =
        rest.mapM (rdA A kA env s) >>= fun ps =>
          pure (Eg C (ps.foldl (fun G p => qk C G (Arch.unchunk p.2 p.1)) F) ++ s.prefixed ap)
  | [], F, _, _ => by simp [pre]
  | (r, c) :: rest, F, hq, hk => by
    simp only [pre, List.map_cons, Node.runAll_cons, List.mapM_cons, bind_assoc]
    rw [run_qr1 C A kA a F s env r c hq hk, bind_assoc]
    congr 1; funext p
    rw [LawfulFailure.pure_eq, pure_bind]
    have := run_extras env s rest (qk C F (Arch.unchunk p.2 p.1)) (qk_lengths C F _).1
      (qk_lengths C F _).2
    simp only [pre] at this
    rw [this]
    simp [bind_assoc]

/-- Reading the query. -/
theorem run_readQuery (F : String → List ℕ) (s : Store) (env : String → ℕ)
    (ins : List (Ref × Size)) (hq : F "r.q" = List.replicate C.L 0) (hk : F "r.ql" = [0]) :
    Node.run (rgraph C A kA a) kA HB (readQuery C (pre A ins)) env (Eg C F ++ s.prefixed ap) =
      ins.mapM (rdA A kA env s) >>= fun xs =>
        pure (Eg C (qk C F (Program.wordOf xs)) ++ s.prefixed ap) := by
  have hq' : (F "r.q").length = C.L := by simp [hq]
  have hk' : (F "r.ql").length = 1 := by simp [hk]
  match ins with
  | [] =>
    have : qk C F [] = F := by
      funext x
      simp only [qk, Function.update_apply]
      split_ifs with h1 h2
      · subst h1; simp [hk]
      · subst h2; simp [hq, Arch.fit, Arch.bitsToNats]
      · rfl
    simp [readQuery, pre, Program.wordOf, this]
  | [(r, c)] =>
    simp only [readQuery, pre, List.map_cons, List.map_nil, List.drop_succ_cons,
      List.drop_nil, List.nil_append, Node.run_seq, Node.runAll_cons, Node.runAll_nil,
      List.mapM_cons, List.mapM_nil, bind_assoc]
    rw [run_qr1 C A kA a F s env r c hq' hk']
    simp [Program.wordOf, Arch.unchunk, SigabaNeo.Examples.Regev.unchunk, bind_assoc]
  | (r, c) :: (r', c') :: rest =>
    simp only [readQuery, pre, List.map_cons, List.drop_succ_cons, List.drop_zero,
      Node.run_seq]
    rw [Node.runAll_append]
    have := run_extras C A kA a env s rest F hq' hk'
    simp only [pre] at this
    rw [this, bind_assoc]
    simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, pure_bind, bind_pure]
    have h2 : ∀ ps : List (List ℕ × ℕ), Node.run (rgraph C A kA a) kA HB
        (Node.call oQR [c, wexp A r.buf, c', wexp A r'.buf, cs C.L, cs C.W]
          [Ref.prefixed ap r, Ref.prefixed ap r'] [fr "r.q", fr "r.ql"]) env
        (Eg C (List.foldl (fun G p => qk C G (Arch.unchunk p.2 p.1)) F ps) ++ Store.prefixed ap s) =
        rdA A kA env s (r, c) >>= fun p => rdA A kA env s (r', c') >>= fun p' =>
          pure (Eg C (qk C F (Program.wordOf [p, p'])) ++ s.prefixed ap) := fun ps => by
      rw [run_qr2 C A kA a _ s env r r' c c' (foldl_qk_lengths C F hq' hk' ps).1
        (foldl_qk_lengths C F hq' hk' ps).2]
      simp only [qk_foldl]
    simp only [h2, List.mapM_cons, bind_assoc, LawfulFailure.pure_eq, pure_bind, wordOf_cons_cons]
    rw [nb_bind_comm]
    congr 1; funext p
    rw [nb_bind_comm]

end AdvancedEncryption.ExpLUT.Red.Oracle

end
