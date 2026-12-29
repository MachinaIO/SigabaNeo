import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Cost.Len

/-!
# The cost of the reduction: description length of the transformed nodes

`Node.xf` grows the description of a node of the adversary by at most a factor
`Red.Fx M D H` (`Red.len_xf`), when every width it introduces has a description of at most `H`
and the adversary's subcircuits have at most `D` buffer names (`GN`) and buffer parameters: each
oracle node becomes a handler, each `invoke` gains the width arguments, and every buffer name
gains the prefix `ap`.
-/

set_option linter.unusedSimpArgs false

namespace SigabaNeo.Lattices.PKE.Regev.Red

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Ports SigabaNeo.Circuit.OracleXf SigabaNeo.Circuit.OracleXf.Cost

open SigabaNeo.Circuit SigabaNeo.Program

/-- The growth factor of the description under `Node.xf`. -/
def Fx (M : ℕ) (j : String) (D H : ℕ) : ℕ := 6 * Kh M j + Kq M + 2 * H + 2 * D * H + 4

section Desc

variable (C : Consts) (A : Implementation) (M D H : ℕ) (ctxL : String → Size)

theorem regs_len (ctx : String → Size) (l : List (Ref × Size))
    (h : ∀ rc ∈ l, sizeLen (ctx rc.1.buf) ≤ H) :
    ((l.map fun (r, c) => (r.prefixed ap, c, ctx r.buf)).map fun t => Kq M + rl t).sum ≤
      l.length * (Kq M + H + 1) + (l.map fun rc => refLen rc.1 + sizeLen rc.2).sum := by
  induction l with
  | nil => simp
  | cons rc l ih =>
    obtain ⟨r, c⟩ := rc
    have h1 := h (r, c) (by simp)
    have h2 := ih fun rc hrc => h rc (by simp [hrc])
    simp only [List.map_cons, List.sum_cons, List.length_cons, rl, refLen_prefixed, ap, s_a]
      at h1 h2 ⊢
    rw [Nat.add_mul, one_mul]
    omega

theorem two_le_Fx (j : String) : 2 ≤ Fx M j D H := by simp only [Fx, Kh]; omega

theorem len_prefixed (n : Node) : nodeLen (n.prefixed ap id) ≤ 2 * nodeLen n := by
  have := nodeLen_prefixed_le ap id 0 (fun o => by simp) n
  simpa [ap] using this

theorem wbArgs_len (ctx : String → Size) (s : String) (bufs : List String)
    (hc : ∀ b ∈ bufs, sizeLen (ctx b) ≤ H) (hL : ∀ x ∈ GN A, sizeLen (ctxL x) ≤ H) :
    ((wbArgs A ctx ctxL s bufs).map sizeLen).sum ≤ descLen A * H := by
  unfold wbArgs
  split
  · rename_i g hg
    have hgA := List.mem_of_find?_eq_some hg
    refine le_trans (sum_le_len_mul _ H _ fun e he => ?_) ?_
    · simp only [List.mem_map] at he
      obtain ⟨⟨x, i⟩, hxi, rfl⟩ := he
      cases hb : bufs[i]? with
      | some b => simpa [hb] using hc b (List.mem_of_getElem? hb)
      | none =>
        simp only [hb, Option.map_none, Option.getD_none]
        exact hL x (GN_of_param hgA (List.fst_mem_of_mem_zipIdx hxi))
    · simp only [List.length_map, List.length_zipIdx]
      exact Nat.mul_le_mul_right _ (bufParams_length A hgA)
  · simp

mutual
theorem len_xf (hM : Bnd C M) (hL : ∀ x ∈ GN A, sizeLen (ctxL x) ≤ H) (hD : descLen A ≤ D) :
    ∀ (ctx : String → Size) (n : Node), (∀ x ∈ Node.names n, sizeLen (ctx x) ≤ H) →
      nodeLen (Node.xf A (handle C (jv A)) ctx ctxL n) ≤ Fx M (jv A) D H * nodeLen n
  | ctx, .call op ps ins outs, _ => by
    have := len_prefixed (.call op ps ins outs)
    have h2 := two_le_Fx M D H (jv A)
    exact le_trans this (Nat.mul_le_mul_right _ h2)
  | ctx, .copy d s c, _ => by
    have := len_prefixed (.copy d s c)
    exact le_trans this (Nat.mul_le_mul_right _ (two_le_Fx M D H (jv A)))
  | ctx, .select d c x y, _ => by
    have := len_prefixed (.select d c x y)
    exact le_trans this (Nat.mul_le_mul_right _ (two_le_Fx M D H (jv A)))
  | ctx, .gather d buf x, _ => by
    have := len_prefixed (.gather d buf x)
    exact le_trans this (Nat.mul_le_mul_right _ (two_le_Fx M D H (jv A)))
  | ctx, .seq ns, h => by
    simp only [Node.names] at h
    simp only [Node.xf, nodeLen]
    exact add_le_mul_add (self_le_mul (by have := two_le_Fx M D H (jv A); omega))
      (lenAll_xf hM hL hD ctx ns h)
  | ctx, .parallel i n b, h => by
    have := len_xf hM hL hD ctx b (fun x hx => h x (by simp [Node.names, hx]))
    simp only [Node.xf, nodeLen]
    exact add_le_mul_add (self_le_mul (by have := two_le_Fx M D H (jv A); omega)) this
  | ctx, .loop i n b, h => by
    have := len_xf hM hL hD ctx b (fun x hx => h x (by simp [Node.names, hx]))
    simp only [Node.xf, nodeLen]
    exact add_le_mul_add (self_le_mul (by have := two_le_Fx M D H (jv A); omega)) this
  | ctx, .until i m s b, h => by
    have := len_xf hM hL hD ctx b (fun x hx => h x (by simp [Node.names, hx]))
    have hs := refLen_prefixed_le (p := ap) (K := Fx M (jv A) D H)
      (by have := two_le_Fx M D H (jv A); simp [ap]; omega) s
    simp only [Node.xf, nodeLen]
    exact add_le_mul_add (add_le_mul_add (self_le_mul (by have := two_le_Fx M D H (jv A); omega))
      hs) this
  | ctx, .oracle o ins outs, h => by
    have hr : ∀ rc ∈ ins ++ outs, sizeLen (ctx rc.1.buf) ≤ H := fun rc hrc =>
      h rc.1.buf (by
        simp only [Node.names, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨rc, hrc, by simp [refNames]⟩)
    have h1 := len_handle C M (jv A) hM o (ins.map fun (r, c) => (r.prefixed ap, c, ctx r.buf))
      (outs.map fun (r, c) => (r.prefixed ap, c, ctx r.buf))
    have h2 := regs_len M H ctx (ins ++ outs) hr
    have h3 := regions_le_sum (ins ++ outs)
    rw [← List.map_append] at h1
    simp only [Node.xf]
    simp only [nodeLen]
    generalize ((ins ++ outs).map fun rc => refLen rc.1 + sizeLen rc.2).sum = S at *
    generalize (ins ++ outs).length = R at *
    have e1 : (1 + o.length + S) * Fx M (jv A) D H =
        Fx M (jv A) D H + o.length * Fx M (jv A) D H + S * Fx M (jv A) D H := by ring
    have e2a : R * (Kq M + H + 1) ≤ S * (Kq M + H + 1) := Nat.mul_le_mul_right _ h3
    have e2b : S * (Kq M + H + 2) ≤ S * Fx M (jv A) D H :=
      Nat.mul_le_mul_left _ (by simp only [Fx]; omega)
    have e2c : S * (Kq M + H + 2) = S * (Kq M + H + 1) + S := by ring
    have e3 : o.length ≤ o.length * Fx M (jv A) D H :=
      Nat.le_mul_of_pos_right _ (by have := two_le_Fx M D H (jv A); omega)
    rw [Nat.mul_comm (Fx M (jv A) D H), e1]
    have : 6 * Kh M (jv A) ≤ Fx M (jv A) D H := by simp only [Fx]; omega
    refine le_trans h1 ?_
    omega
  | ctx, .invoke s sz bufs, h => by
    have hw := wbArgs_len A H ctxL ctx s bufs (fun b hb => h b (by simp [Node.names, hb])) hL
    have hg : (((GN A).map ctxL).map sizeLen).sum ≤ descLen A * H := by
      rw [List.map_map]
      refine le_trans (sum_le_len_mul _ H _ fun x hx => hL x hx) ?_
      exact Nat.mul_le_mul_right _ (GN_length A)
    have hb : ((bufs.map (ap ++ ·)).map (1 + ·.length)).sum ≤
        2 * (bufs.map (1 + ·.length)).sum := by
      rw [List.map_map]
      exact sum_map_le_mul 2 _ _ bufs fun b _ => by
        simp [ap, String.length_append]; omega
    simp only [Node.xf, nodeLen, List.map_append, List.sum_append]
    generalize (bufs.map (1 + ·.length)).sum = Bs at *
    generalize ((bufs.map (ap ++ ·)).map (1 + ·.length)).sum = Bs' at *
    generalize ((wbArgs A ctx ctxL s bufs).map sizeLen).sum = Ws at *
    generalize (((GN A).map ctxL).map sizeLen).sum = Gs at *
    generalize (sz.map sizeLen).sum = Ss at *
    have hF : 2 * D * H + 2 ≤ Fx M (jv A) D H := by simp only [Fx]; omega
    have k1 : (2 * D * H + 2) * (1 + s.length + Ss + Bs) ≤
        Fx M (jv A) D H * (1 + s.length + Ss + Bs) := Nat.mul_le_mul_right _ hF
    have k2 : 2 * D * H ≤ 2 * D * H * (1 + s.length + Ss + Bs) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have k3 : (2 * D * H + 2) * (1 + s.length + Ss + Bs) =
        2 * D * H * (1 + s.length + Ss + Bs) + 2 * (1 + s.length + Ss + Bs) := by ring
    have k4 : descLen A * H ≤ D * H := Nat.mul_le_mul_right _ hD
    have k5 : 2 * D * H = D * H + D * H := by ring
    omega
theorem lenAll_xf (hM : Bnd C M) (hL : ∀ x ∈ GN A, sizeLen (ctxL x) ≤ H) (hD : descLen A ≤ D) :
    ∀ (ctx : String → Size) (ns : List Node), (∀ x ∈ Node.namesAll ns, sizeLen (ctx x) ≤ H) →
      nodeLenAll (Node.xfAll A (handle C (jv A)) ctx ctxL ns) ≤ Fx M (jv A) D H * nodeLenAll ns
  | ctx, [], _ => by simp [Node.xfAll, nodeLenAll]
  | ctx, n :: ns, h => by
    simp only [Node.namesAll, List.mem_append] at h
    simp only [Node.xfAll, nodeLenAll]
    exact add_le_mul_add (len_xf hM hL hD ctx n fun x hx => h x (Or.inl hx))
      (lenAll_xf hM hL hD ctx ns fun x hx => h x (Or.inr hx))
end

end Desc

end SigabaNeo.Lattices.PKE.Regev.Red
