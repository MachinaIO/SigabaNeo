import SigabaNeoStd.Examples.Regev.ReductionOracleWrite

/-!
# The replaced oracle nodes: reading the query

`run_readQuery`: the node `Red.readQuery` reads the adversary's input regions, with the checks of
the adversary's oracle node (`rdA`), and leaves the query word `Program.wordOf` of the regions in
`r.q` (its bits) and `r.k` (its length) (`qk`).
-/

set_option linter.unusedSimpArgs false
set_option linter.overlappingInstances false

namespace SigabaNeo.Examples.Regev.Red.OracleProof

open SigabaNeo.Graph

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)

/-- Reading one input region of the adversary's oracle node, with its width check. -/
noncomputable def rdA (env : String → ℕ) (s : Store) (rc : Ref × Size) : NB (List ℕ × ℕ) := do
  let v ← readRef kA s env rc.1 (rc.2.eval kA env)
  guardM (v.all fun x => decide (x < 2 ^ widthAt A kA env rc.1))
  pure (v, widthAt A kA env rc.1)

/-- The query word in `r.q` and `r.k`. -/
def qk (F : String → List ℕ) (bs : List Bool) : String → List ℕ :=
  Function.update (Function.update F "r.q" (fit C.L (bitsToNats bs))) "r.k" [bs.length % 2 ^ C.W]

theorem qk_qk (F : String → List ℕ) (b b' : List Bool) : qk C (qk C F b) b' = qk C F b' := by
  funext x
  simp only [qk, Function.update_apply]
  split_ifs <;> simp_all

theorem qk_foldl (F : String → List ℕ) (b : List Bool) (ps : List (List ℕ × ℕ)) :
    qk C (ps.foldl (fun G p => qk C G (unchunk p.2 p.1)) F) b = qk C F b := by
  induction ps generalizing F with
  | nil => rfl
  | cons p ps ih => simp only [List.foldl_cons, ih, qk_qk]

theorem qk_lengths (F : String → List ℕ) (b : List Bool) :
    (qk C F b "r.q").length = C.L ∧ (qk C F b "r.k").length = 1 := by
  simp [qk, Function.update_apply]

theorem foldl_qk_lengths (F : String → List ℕ) (hq : (F "r.q").length = C.L)
    (hk : (F "r.k").length = 1) (ps : List (List ℕ × ℕ)) :
    ((ps.foldl (fun G p => qk C G (unchunk p.2 p.1)) F) "r.q").length = C.L ∧
      ((ps.foldl (fun G p => qk C G (unchunk p.2 p.1)) F) "r.k").length = 1 := by
  induction ps generalizing F with
  | nil => exact ⟨hq, hk⟩
  | cons p ps ih =>
    simp only [List.foldl_cons]
    exact ih _ (qk_lengths C F _).1 (qk_lengths C F _).2

theorem run_qr1 (F : String → List ℕ) (s : Store) (env : String → ℕ) (r : Ref) (c : Size)
    (hq : (F "r.q").length = C.L) (hk : (F "r.k").length = 1) :
    Node.run (rgraph C A kA a) kA HB
        (.call oQR [c, wexp A r.buf, cs 0, cs 0, cs C.L, cs C.W] [r.prefixed ap, fr "r.k"]
          [fr "r.q", fr "r.k"]) env (Eg C F ++ s.prefixed ap) =
      rdA A kA env s (r, c) >>= fun p => pure (Eg C (qk C F (unchunk p.2 p.1)) ++ s.prefixed ap) := by
  have hko : "r.k" ∈ ownNames C := by simp [ownNames, ownBuffers, scratch, cbuf]
  have hqo : "r.q" ∈ ownNames C := by simp [ownNames, ownBuffers, scratch, cbuf]
  simp [rdA, Node.run, oQR, QueryRead, pt, IR.env, IR.randAt, fr, Size.eval, cs, readRef_Eg,
    Index.eval, elem, port, par, List.getD, HB_coins_zero, List.lookup, hko, hqo, hk,
    readRef_pre, eval_wexp]
  refine readRef_bind_congr _ _ _ _ _ fun v hv => ?_
  simp [portWord, fit_of_length hv, writeRef_rg, hq, hk, qk, hqo, hko, ownW, ownBuffers, scratch,
    cbuf, Index.eval, Size.eval, Function.update_apply, tail_of_length_one hk, List.drop_eq_nil_of_le]
  done

theorem run_qr2 (F : String → List ℕ) (s : Store) (env : String → ℕ) (r r' : Ref) (c c' : Size)
    (hq : (F "r.q").length = C.L) (hk : (F "r.k").length = 1) :
    Node.run (rgraph C A kA a) kA HB
        (.call oQR [c, wexp A r.buf, c', wexp A r'.buf, cs C.L, cs C.W] [r.prefixed ap, r'.prefixed ap]
          [fr "r.q", fr "r.k"]) env (Eg C F ++ s.prefixed ap) =
      rdA A kA env s (r, c) >>= fun p => rdA A kA env s (r', c') >>= fun p' =>
        pure (Eg C (qk C F (Program.wordOf [p, p'])) ++ s.prefixed ap) := by
  have hko : "r.k" ∈ ownNames C := by simp [ownNames, ownBuffers, scratch, cbuf]
  have hqo : "r.q" ∈ ownNames C := by simp [ownNames, ownBuffers, scratch, cbuf]
  simp only [rdA, bind_assoc, LawfulFailure.pure_eq, pure_bind]
  simp [Node.run, oQR, QueryRead, pt, IR.env, IR.randAt, fr, Size.eval, cs,
    Index.eval, elem, port, par, List.getD, HB_coins_zero, List.lookup,
    readRef_pre, eval_wexp]
  refine readRef_bind_congr _ _ _ _ _ fun v hv => ?_
  conv_rhs => rw [nb_bind_comm]
  refine readRef_bind_congr _ _ _ _ _ fun v' hv' => ?_
  rw [nb_guard_and, bind_assoc]
  congr 1; funext u
  have e : portWord (widthAt A kA env r) (Size.eval kA env c') (fit (Size.eval kA env c) v)
      (v'.head?.getD 0) = Program.wordOf [(v, widthAt A kA env r), (v', widthAt A kA env r')] := by
    rw [fit_of_length hv]
    cases v' with
    | nil => simp at hv'; simp [portWord, ← hv', Program.wordOf, unchunk]
    | cons x t =>
      have : Size.eval kA env c' ≠ 0 := by simp at hv'; omega
      simp [portWord, this, Program.wordOf, unchunk]
  rw [e]
  have hlq : ∀ bs : List Bool, (fit C.L (bitsToNats bs)).length = C.L := fun bs => by simp
  simp [writeRef_rg, hq, hk, qk, hqo, hko, ownW, ownBuffers, scratch,
    cbuf, Index.eval, Size.eval, Function.update_apply, tail_of_length_one hk, List.drop_eq_nil_of_le]

theorem run_extras (env : String → ℕ) (s : Store) :
    ∀ (rest : List (Ref × Size)) (F : String → List ℕ), (F "r.q").length = C.L →
      (F "r.k").length = 1 →
      Node.runAll (rgraph C A kA a) kA HB ((preOuts A rest).map fun (r, c, w) =>
          .call oQR [c, w, cs 0, cs 0, cs C.L, cs C.W] [r, fr "r.k"] [fr "r.q", fr "r.k"]) env
          (Eg C F ++ s.prefixed ap) =
        rest.mapM (rdA A kA env s) >>= fun ps =>
          pure (Eg C (ps.foldl (fun G p => qk C G (unchunk p.2 p.1)) F) ++ s.prefixed ap)
  | [], F, _, _ => by simp [preOuts]
  | (r, c) :: rest, F, hq, hk => by
    simp only [preOuts, List.map_cons, Node.runAll_cons, List.mapM_cons, bind_assoc]
    rw [run_qr1 C A kA a F s env r c hq hk, bind_assoc]
    congr 1; funext p
    rw [LawfulFailure.pure_eq, pure_bind]
    have := run_extras env s rest (qk C F (unchunk p.2 p.1)) (qk_lengths C F _).1
      (qk_lengths C F _).2
    simp only [preOuts] at this
    rw [this]
    simp [bind_assoc]

theorem wordOf_cons_cons (p p' : List ℕ × ℕ) (rest : List (List ℕ × ℕ)) :
    Program.wordOf (p :: p' :: rest) = Program.wordOf [p, p'] := by
  obtain ⟨x, w⟩ := p
  obtain ⟨y, w'⟩ := p'
  cases y <;> rfl

/-- Reading the query. -/
theorem run_readQuery (F : String → List ℕ) (s : Store) (env : String → ℕ)
    (ins : List (Ref × Size)) (hq : F "r.q" = List.replicate C.L 0) (hk : F "r.k" = [0]) :
    Node.run (rgraph C A kA a) kA HB (readQuery C (preOuts A ins)) env (Eg C F ++ s.prefixed ap) =
      ins.mapM (rdA A kA env s) >>= fun xs =>
        pure (Eg C (qk C F (Program.wordOf xs)) ++ s.prefixed ap) := by
  have hq' : (F "r.q").length = C.L := by simp [hq]
  have hk' : (F "r.k").length = 1 := by simp [hk]
  match ins with
  | [] =>
    have : qk C F [] = F := by
      funext x
      simp only [qk, Function.update_apply]
      split_ifs with h1 h2
      · subst h1; simp [hk]
      · subst h2; simp [hq, fit, bitsToNats]
      · rfl
    simp [readQuery, preOuts, Program.wordOf, this]
  | [(r, c)] =>
    simp only [readQuery, preOuts, List.map_cons, List.map_nil, List.drop_succ_cons,
      List.drop_nil, List.nil_append, Node.run_seq, Node.runAll_cons, Node.runAll_nil,
      List.mapM_cons, List.mapM_nil, bind_assoc]
    rw [run_qr1 C A kA a F s env r c hq' hk']
    simp [Program.wordOf, unchunk, bind_assoc]
  | (r, c) :: (r', c') :: rest =>
    simp only [readQuery, preOuts, List.map_cons, List.drop_succ_cons, List.drop_zero,
      Node.run_seq]
    rw [Node.runAll_append]
    have := run_extras C A kA a env s rest F hq' hk'
    simp only [preOuts] at this
    rw [this, bind_assoc]
    simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, pure_bind, bind_pure]
    have h2 : ∀ ps : List (List ℕ × ℕ), Node.run (rgraph C A kA a) kA HB
        (Node.call oQR [c, wexp A r.buf, c', wexp A r'.buf, cs C.L, cs C.W]
          [Ref.prefixed ap r, Ref.prefixed ap r'] [fr "r.q", fr "r.k"]) env
        (Eg C (List.foldl (fun G p => qk C G (unchunk p.2 p.1)) F ps) ++ Store.prefixed ap s) =
        rdA A kA env s (r, c) >>= fun p => rdA A kA env s (r', c') >>= fun p' =>
          pure (Eg C (qk C F (Program.wordOf [p, p'])) ++ s.prefixed ap) := fun ps => by
      rw [run_qr2 C A kA a _ s env r r' c c' (foldl_qk_lengths C F hq' hk' ps).1
        (foldl_qk_lengths C F hq' hk' ps).2]
      simp only [qk_foldl]
    simp only [h2, List.mapM_cons, bind_assoc, LawfulFailure.pure_eq, pure_bind, wordOf_cons_cons]
    rw [nb_bind_comm]
    congr 1; funext p
    rw [nb_bind_comm]

end SigabaNeo.Examples.Regev.Red.OracleProof
