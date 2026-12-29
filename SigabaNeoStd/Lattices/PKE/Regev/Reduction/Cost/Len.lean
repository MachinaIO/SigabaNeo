import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Cost.Handle

/-!
# The cost of the reduction: description length of the handler

The description length of the handler `Red.handle` of an oracle node: a part bounded by the
constants of the reduction, plus a part linear in the descriptions of the regions
(`Red.len_handle`).
-/

set_option linter.unusedSimpArgs false

namespace SigabaNeo.Lattices.PKE.Regev.Red

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Ports SigabaNeo.Circuit.OracleXf SigabaNeo.Circuit.OracleXf.Cost

open SigabaNeo.Circuit SigabaNeo.Program

/-- The description bounds of the machines of the reduction's operations. -/
def Smax : ℕ :=
  oConst.impl.size + oLt.impl.size + oEqW.impl.size + oKeyEq.impl.size + oAnd.impl.size +
  oOr.impl.size + oAndNot.impl.size + oMux.impl.size + oInc.impl.size + oUnif.impl.size +
  oDec.impl.size + oTMV.impl.size + oMD.impl.size + oUnpack.impl.size + oParse.impl.size +
  oLR.impl.size + oQR.impl.size + oPW.impl.size

theorem size_le_self (n : ℕ) : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

/-- The description of a region of the handler. -/
def rl (t : Ref × Size × Size) : ℕ := sizeLen t.2.1 + sizeLen t.2.2 + refLen t.1

@[simp] theorem refLen_fr (b : String) : refLen (fr b) = 2 + b.length := by
  simp [refLen, fr, indexLen, sizeLen]; omega

theorem nodeLen_seq (ns : List Node) : nodeLen (.seq ns) = 1 + (ns.map nodeLen).sum := by
  simp [nodeLen, nodeLenAll_eq]

@[simp] theorem sizeLen_const (k : ℕ) : sizeLen (.const k) = 1 + Nat.size k := rfl

section Len

variable (C : Consts) (M : ℕ) (j : String)

/-- The constant part of the description of the handler. -/
def Kh : ℕ := 20 * Smax + 200 * (j.length + M + 10)

local macro "lenfin" : tactic => `(tactic| (
  have := size_le_self C.L; have := size_le_self C.W; have := size_le_self C.V
  have := size_le_self C.Q; have := size_le_self C.m; have := size_le_self C.n
  have := size_le_self C.K; have := size_le_self C.PK; have := size_le_self C.CT
  have := size_le_self (C.n * C.K)
  generalize C.V = cV at *; generalize C.m = cm at *; generalize C.n = cn at *
  generalize C.K = cK at *; generalize C.PK = cPK at *; generalize C.CT = cCT at *
  generalize C.Lans = cLans at *; generalize C.Nx = cNx at *; generalize C.Z = cZ at *
  simp only [Kh, Smax]; linarith))

theorem len_lookup (hM : Bnd C M) : nodeLen (lookup C j) ≤ Kh M j := by
  obtain ⟨hκ, hL, hQ, hW, hV, hm, hn, hK, hmn, hPK, hCT, hLans, hNx, hZ, h1⟩ := hM
  simp [lookup, nodeLen, nodeLenAll, sizeLen, refLen, indexLen, fr, frj, Size.vars]
  lenfin

theorem len_challenge (hM : Bnd C M) : nodeLen (challenge C) ≤ Kh M j := by
  obtain ⟨hκ, hL, hQ, hW, hV, hm, hn, hK, hmn, hPK, hCT, hLans, hNx, hZ, h1⟩ := hM
  have : C.n * C.K ≤ C.CT := Nat.le_add_right (C.n * C.K) C.K
  have := size_le_self (C.n * C.K)
  simp only [challenge, nodeLen, nodeLenAll, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.cons_append, List.nil_append, refLen_fr, sizeLen_const, s_r_q, s_r_k,
    s_r_used, s_r_bit, s_r_ok, s_r_mu, s_r_r, s_r_A, s_r_U, s_r_b, s_r_v, s_r_a, s_r_al,
    s_r_CTn, s_r_zero, Nat.size_one, Nat.size_zero]
  have : refLen (frc "r.a" (C.n * C.K)) = 5 + Nat.size (C.n * C.K) := by
    simp [refLen, frc, indexLen]; omega
  rw [this]
  lenfin

theorem len_clear (hM : Bnd C M) : nodeLen (clear C) ≤ Kh M j := by
  obtain ⟨hκ, hL, hQ, hW, hV, hm, hn, hK, hmn, hPK, hCT, hLans, hNx, hZ, h1⟩ := hM
  have := size_le_self C.Lans; have := size_le_self C.L; have := size_le_self C.V
  have := size_le_self C.m; have := size_le_self C.n
  simp only [clear, scratch, cbuf, List.map_cons, List.map_nil, nodeLen, nodeLenAll,
    refLen_fr, sizeLen_const, s_r_q, s_r_k, s_r_a, s_r_al, s_r_l, s_r_j, s_r_lt, s_r_eq, s_r_t,
    s_r_hit, s_r_fd, s_r_y, s_r_wr, s_r_ok, s_r_mu, s_r_r, s_r_U, s_r_v, s_r_Z, Nat.size_one]
  generalize C.V = cV at *; generalize C.m = cm at *; generalize C.n = cn at *
  generalize C.Lans = cLans at *
  simp only [Kh]; linarith

/-- The description of reading or writing one region, besides the region itself. -/
def Kq : ℕ := Smax + 20 * (M + 10)

theorem len_qr (c w h v : Size) (r r' : Ref) (L W : ℕ) (hL : L ≤ M) (hW : W ≤ M) :
    nodeLen (.call oQR [c, w, h, v, cs L, cs W] [r, r'] [fr "r.q", fr "r.k"]) ≤
      Smax + 20 * (M + 1) + (sizeLen c + sizeLen w + refLen r) + (sizeLen h + sizeLen v + refLen r') := by
  have := size_le_self L; have := size_le_self W
  simp only [nodeLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
    List.nil_append, refLen_fr, sizeLen_const, s_r_q, s_r_k, Smax]
  omega

theorem len_readQuery (hM : Bnd C M) (ins : List (Ref × Size × Size)) :
    nodeLen (readQuery C ins) ≤ 1 + (ins.map fun t => Kq M + rl t).sum := by
  have hL := hM.hL; have hW := hM.hW
  have hrest : ∀ rest : List (Ref × Size × Size),
      ((rest.map fun (t : Ref × Size × Size) => Node.call oQR [t.2.1, t.2.2, cs 0, cs 0, cs C.L,
        cs C.W] [t.1, fr "r.k"] [fr "r.q", fr "r.k"]).map nodeLen).sum ≤
        (rest.map fun t => Kq M + rl t).sum := by
    intro rest
    rw [List.map_map]
    refine sum_map_mono _ _ rest fun t _ => ?_
    obtain ⟨r, c, w⟩ := t
    have := len_qr M c w (cs 0) (cs 0) r (fr "r.k") C.L C.W hL hW
    simp only [Function.comp_apply, rl, refLen_fr, sizeLen_const, s_r_k, Nat.size_zero] at this ⊢
    simp only [Kq]
    omega
  match ins with
  | [] => simp [readQuery, nodeLen, nodeLenAll]
  | [t] =>
    obtain ⟨r, c, w⟩ := t
    have := len_qr M c w (cs 0) (cs 0) r (fr "r.k") C.L C.W hL hW
    simp only [readQuery, nodeLen_seq, List.drop, List.map_nil, List.nil_append,
      List.map_cons, List.sum_cons, List.sum_nil, rl, refLen_fr, sizeLen_const, s_r_k,
      Nat.size_zero] at this ⊢
    simp only [Kq]
    omega
  | t :: t' :: rest =>
    have h1 := hrest rest
    have h2 := len_qr M t.2.1 t.2.2 t'.2.1 t'.2.2 t.1 t'.1 C.L C.W hL hW
    have e : readQuery C (t :: t' :: rest) = .seq ((rest.map fun (t : Ref × Size × Size) =>
        Node.call oQR [t.2.1, t.2.2, cs 0, cs 0, cs C.L, cs C.W] [t.1, fr "r.k"]
          [fr "r.q", fr "r.k"]) ++
        [.call oQR [t.2.1, t.2.2, t'.2.1, t'.2.2, cs C.L, cs C.W] [t.1, t'.1]
          [fr "r.q", fr "r.k"]]) := rfl
    rw [e, nodeLen_seq, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    refine le_trans (Nat.add_le_add_left (Nat.add_le_add h1 h2) 1) ?_
    simp only [List.map_cons, List.sum_cons, rl, Kq]
    omega

theorem len_pw (c w : Size) (r y k : Ref) (len W : ℕ) (hlen : len ≤ M) (hW : W ≤ M)
    (hy : refLen y ≤ 10) (hk : refLen k ≤ 10) :
    nodeLen (.call oPW [c, w, cs len, cs W] [y, k] [r, fr "r.l"]) ≤
      Kq M + (sizeLen c + sizeLen w + refLen r) := by
  have := size_le_self len; have := size_le_self W
  simp only [nodeLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
    List.nil_append, refLen_fr, sizeLen_const, s_r_l, Kq, Smax]
  omega

theorem len_lr (c w : Size) (r : Ref) (W : ℕ) (hW : W ≤ M) :
    nodeLen (.call oLR [c, w, cs W] [fr "r.l"] [r]) ≤ Kq M + (sizeLen c + sizeLen w + refLen r) := by
  have := size_le_self W
  simp only [nodeLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
    List.nil_append, refLen_fr, sizeLen_const, s_r_l, Kq, Smax]
  omega

theorem len_writeAnswer (hM : Bnd C M) (outs : List (Ref × Size × Size)) (y : Ref) (len : ℕ)
    (k : Ref) (hlen : len ≤ M) (hy : refLen y ≤ 10) (hk : refLen k ≤ 10) :
    nodeLen (writeAnswer C outs y len k) ≤ 1 + (outs.map fun t => Kq M + rl t).sum := by
  have hW := hM.hW
  match outs with
  | [] => simp [writeAnswer, nodeLen, nodeLenAll]
  | t :: rest =>
    have hrest : ((rest.map fun (t : Ref × Size × Size) => Node.call oLR [t.2.1, t.2.2, cs C.W]
        [fr "r.l"] [t.1]).map nodeLen).sum ≤ (rest.map fun t => Kq M + rl t).sum := by
      rw [List.map_map]
      exact sum_map_mono _ _ rest fun t _ => len_lr M t.2.1 t.2.2 t.1 C.W hW
    have h2 := len_pw M t.2.1 t.2.2 t.1 y k len C.W hlen hW hy hk
    have e : writeAnswer C (t :: rest) y len k = .seq (.call oPW [t.2.1, t.2.2, cs len, cs C.W]
        [y, k] [t.1, fr "r.l"] :: rest.map fun (t : Ref × Size × Size) =>
          Node.call oLR [t.2.1, t.2.2, cs C.W] [fr "r.l"] [t.1]) := rfl
    rw [e, nodeLen_seq, List.map_cons, List.sum_cons]
    refine le_trans (Nat.add_le_add_left (Nat.add_le_add h2 hrest) 1) ?_
    simp only [List.map_cons, List.sum_cons, rl]
    omega

theorem len_answer (hM : Bnd C M) (i : ℕ) (outs : List (Ref × Size × Size)) :
    nodeLen (answer C j i outs) ≤ 3 * Kh M j + (outs.map fun t => Kq M + rl t).sum := by
  have h1 : 1 ≤ Kh M j := by simp only [Kh]; omega
  unfold answer
  split
  · have := len_lookup C M j hM
    have := len_writeAnswer C M hM outs (fr "r.a") C.V (fr "r.Vn") hM.hV (by simp [refLen,
      indexLen, fr, sizeLen]) (by simp [refLen, indexLen, fr, sizeLen])
    simp only [nodeLen, nodeLenAll]; omega
  · have := len_writeAnswer C M hM outs (fr "r.pk") C.PK (fr "r.PKn") hM.hPK (by simp [refLen,
      indexLen, fr, sizeLen]) (by simp [refLen, indexLen, fr, sizeLen])
    omega
  · have := len_challenge C M j hM
    have := len_writeAnswer C M hM outs (fr "r.a") C.CT (fr "r.al") hM.hCT (by simp [refLen,
      indexLen, fr, sizeLen]) (by simp [refLen, indexLen, fr, sizeLen])
    simp only [nodeLen, nodeLenAll]; omega
  · have := len_writeAnswer C M hM outs (fr "r.a") 0 (fr "r.zero") (Nat.zero_le _) (by simp
      [refLen, indexLen, fr, sizeLen]) (by simp [refLen, indexLen, fr, sizeLen])
    omega

/-- The description of the handler: at most `6 Kh` plus `Kq` and the description of each
region. -/
theorem len_handle (hM : Bnd C M) (o : String) (ins outs : List (Ref × Size × Size)) :
    nodeLen (handle C j o ins outs) ≤ 6 * Kh M j + o.length +
      ((ins ++ outs).map fun t => Kq M + rl t).sum := by
  have h1 : 1 ≤ Kh M j := by simp only [Kh]; omega
  unfold handle
  split
  · split
    · rename_i i _ _
      have := len_readQuery C M hM ins
      have := len_answer C M j hM i outs
      have := len_clear C M j hM
      simp only [nodeLen, nodeLenAll, List.map_append, List.sum_append]
      omega
    · simp [nodeLen]; omega
  · simp [nodeLen]; omega

end Len

end SigabaNeo.Lattices.PKE.Regev.Red
