import PE.ExpLUT.RunEncScaleCache
import PE.ExpLUT.RunEncDoubles

/-!
# Gadget rows from one ordinary product

A two-entry seed `(x y, c)` is formed by one schoolbook product of a short ring `x` with `y`,
folded in place into `x1[0]`, and a copy of `c` into `x1[1]`. Repeated doubling then emits the
`2 K` gadget multiples of both seeds.

* With `x = s`, `y = r1`, `c = r1` this replaces `VecMat⟨1, 2⟩(r1, (s, 1))`.
* With `x = VA[j]`, `y = sw[0]` or `sv[0]`, `c = VA[j]` it gives row `j` of `ScaleG(VA, (y, 1))`
  directly, without a cached gadget row and with a single product per row.
-/

noncomputable section
set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.RowSeed

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

/-- Copy one ring into the second seed slot `x1[N]`. -/
def copyHigh (bc : RB) (ic : Index) : Node :=
  .copy ⟨"x1", ⟨"N", []⟩⟩ ⟨bc.name, ic⟩ "N"

/-- The seed slot `x1[r]`. -/
def seedIndex : Index := ⟨0, [("r", "N")]⟩

/-- Double the seed `x1[r]` by a single ring addition. -/
def dblRing : Node :=
  .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"]
    [⟨"x1", seedIndex⟩, ⟨"x1", seedIndex⟩] [⟨"x1", seedIndex⟩]

/-- Double the seed `x1[r]` one coefficient at a time. -/
def dblWords : Node := Schoolbook.CoeffZip.ringNode false .x1 .x1 .x1 seedIndex seedIndex seedIndex

/-- Emit the current seed `x1[r]` to `bo` at `d`, then double it with `dbl`. -/
def emitTo (bo : RB) (d : Index) (dbl : Node) : Node := .seq [
  .copy ⟨bo.name, d⟩ ⟨"x1", seedIndex⟩ "N", dbl]

def expandTo (bo : RB) (d : Index) (dbl : Node) : Node :=
  .loop "r" 2 (.loop "i" "K" (emitTo bo d dbl))

/-- The gadget cache index, so that `Doubling.expand` is an instance. -/
def cacheIndex : Index := ⟨0, [("r", .mul "K" "N"), ("i", "N")]⟩

theorem expand_eq : Doubling.expand = expandTo .g2 cacheIndex dblRing := rfl

/-- The row index `j C2 + r K + i` of the digit tensor product. -/
def rowIndex : Index := ⟨0, [("j", .mul "C2" "N"), ("r", .mul "K" "N"), ("i", "N")]⟩

/-- Seed row `j` with `VA[j] * src[0]` and `VA[j]`, then emit all doublings. -/
def rowFrom (src : RB) : Node := .seq [
  Schoolbook.clear,
  Schoolbook.grid .VA src ⟨0, [("j", "N")]⟩ ⟨0, []⟩,
  Schoolbook.foldAt .x1 ⟨0, []⟩,
  copyHigh .VA ⟨0, [("j", "N")]⟩,
  expandTo .big2 rowIndex dblWords]

def rowsFrom (src : RB) : Node := .loop "j" "G4" (rowFrom src)

/-- The third loop uses the untransformed secret. -/
def row : Node := rowFrom .sv

def rows : Node := rowsFrom .sv

variable {D : Dims}

/-- `x1` holds `w`, and the prefix of length `n` of `bo` holds `f`. -/
def stateAt (σ : RB → ℕ → Rg D) (bo : RB) (f : ℕ → Rg D) (n : ℕ) (w : ℕ → Rg D) :=
  Function.update (Function.update σ .x1 w) bo (upd (σ bo) 0 n f)

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable {κ S : ℕ} {H : Handler m} {env : String → ℕ} {s : Store} {σ : RB → ℕ → Rg D}
variable (hH0 : H.coins 0 = pure [])

set_option maxHeartbeats 1000000 in
include hH0 in
/-- **A schoolbook seed.** `x1[0] = x y` and `x1[1] = c`. Only `x1` changes. -/
theorem ex_conv {bx byy bc : RB} {ix iy ic : Index} {p o q : ℕ} {x y c : Rg D}
    {ns : List Node} {Q : Store → Prop} (hr : Rep D κ s σ)
    (hk : env "K" = D.K) (hn : env "N" = D.N)
    (hix : ∀ i j, ix.eval κ (Schoolbook.ijEnv env i j) = p * D.N)
    (hiy : ∀ i j, iy.eval κ (Schoolbook.ijEnv env i j) = o * D.N)
    (hic : ic.eval κ env = q * D.N)
    (hl : p + 1 ≤ bx.len D κ) (hb : o + 1 ≤ byy.len D κ) (hq : q + 1 ≤ bc.len D κ)
    (hx : bx ≠ .x1) (hy : byy ≠ .x1) (hc : bc ≠ .x1)
    (hxx : σ bx p = x) (hyy : σ byy o = y) (hcc : σ bc q = c) (hshort : cnorm x ≤ 16)
    (k : ∀ w s', Rep D κ s' (Function.update σ .x1 w) → w 0 = x * y → w 1 = c →
      (∀ a, (∀ b : RB, b.name ≠ a) → s'.lookup a = s.lookup a) →
      ∃ s'', (Node.runAll (explutCircuit S) κ H ns env s' : m Store) = pure s'' ∧ Q s'') :
    ∃ s'', (Node.runAll (explutCircuit S) κ H (Schoolbook.clear :: Schoolbook.grid bx byy ix iy ::
      Schoolbook.foldAt .x1 ⟨0, []⟩ :: copyHigh bc ic :: ns) env s : m Store) = pure s'' ∧
        Q s'' := by
  obtain ⟨a, ha, hia⟩ := Schoolbook.run_clear (S := S) hH0 hr hk hn
  obtain ⟨b, he, hf, hrb, hs, hlb⟩ := Schoolbook.run_grid (S := S) (p := p) (o := o) (x := x)
    (y := y) hH0 hia hk hn hix hiy hb hl hx hy hxx hyy hshort
  have hp := Schoolbook.fold_eq hs
  have h2 := Schoolbook.two_le D κ
  rw [Node.runAll_cons, ha, LawfulFailure.pure_eq, pure_bind, Node.runAll_cons, he,
    LawfulFailure.pure_eq, pure_bind]
  refine ex_out (Schoolbook.out_fold (bo := .x1) (o := 0) hH0 (Schoolbook.pack D hf 0)
    (Schoolbook.pack D hf 1) hrb hn hk (by intro u; simp [Index.eval, Size.eval]) (by omega)
    (by simp) (by simp)) fun t1 hr1 hl1 => ?_
  refine ex_out (out_copy (c := "N") (n := 1) (b0 := bc) (bo := .x1) (o0 := q) (oo := 1)
    (fun _ => c) hr1 (by simp [Size.eval, hn]) hk hic hq
    (by simp [Index.eval, Size.eval, hn]) h2
    (fun r hr => by
      rw [show r = 0 by omega, Function.update_of_ne hc, Function.update_of_ne hc, Nat.add_zero,
        hcc])) fun t2 hr2 hl2 => ?_
  simp only [Function.update_self, Function.update_idem] at hr2
  refine k _ t2 hr2 ?_ ?_ (fun a h => (hl2 a h).trans ((hl1 a h).trans (hlb a h)))
  · simp [upd, hp]
  · simp [upd]

include hH0 in
theorem out_dblRing {r : ℕ} {a : Rg D} (hr : Rep D κ s σ) (hn : env "N" = D.N)
    (hk : env "K" = D.K) (her : env "r" = r) (hr2 : r < 2) (ha : σ .x1 r = a) :
    Out D κ S H dblRing env s (Function.update σ .x1 (upd (σ .x1) r 1 fun _ => a + a)) := by
  have hs := Doubling.space D κ
  have hidx : seedIndex.eval κ env = r * D.N := by
    simp [seedIndex, Index.eval, Size.eval, hn, her, Nat.mul_comm]
  exact out_RAdd (n := 1) (b0 := .x1) (b1 := .x1) (bo := .x1) (o0 := r) (o1 := r) (oo := r) hH0
    (fun _ => a) (fun _ => a) hr (by simp [pvOf, Size.eval, hn, hk]) hk hidx (by omega)
    hidx (by omega) hidx (by omega)
    (fun z hz => by rw [show z = 0 by omega, Nat.add_zero, ha])
    (fun z hz => by rw [show z = 0 by omega, Nat.add_zero, ha])

include hH0 in
theorem out_dblWords {r : ℕ} {a : Rg D} (hr : Rep D κ s σ) (hn : env "N" = D.N)
    (hk : env "K" = D.K) (her : env "r" = r) (hr2 : r < 2) (ha : σ .x1 r = a) :
    Out D κ S H dblWords env s (Function.update σ .x1 (upd (σ .x1) r 1 fun _ => a + a)) := by
  have hs := Doubling.space D κ
  have hidx : ∀ u, seedIndex.eval κ (bindVar env "zi" u) = r * D.N := by
    intro u; simp [seedIndex, Index.eval, Size.eval, bindVar, hn, her, Nat.mul_comm]
  exact Schoolbook.CoeffZip.out_ring false (a := .x1) (b := .x1) (dst := .x1) (p := r) (q := r) (r := r)
    hH0 a a hr hn hk hidx (by omega) hidx (by omega) hidx (by omega) ha ha

set_option maxHeartbeats 1000000 in
/-- Emit one gadget multiple to `bo` and double the seed. -/
theorem stepTo {bo : RB} {d : Index} {dbl : Node} (u x f : ℕ → Rg D) (p r i : ℕ) (hr : r < 2)
    (hi : i < D.K) (hbo : bo ≠ .x1) (hlen : p + 2 * D.K ≤ bo.len D κ)
    (hf : f (p + r * D.K + i) = Doubling.value u x r i)
    {t : Store} {w : ℕ → Rg D}
    (ht : Rep D κ t (stateAt σ bo f (p + r * D.K + i) w))
    (hw : w r = Doubling.value u x r i)
    (hn : env "N" = D.N) (hk : env "K" = D.K)
    (her : env "r" = r) (hd : d.eval κ env = (p + r * D.K + i) * D.N)
    (hdbl : ∀ t (τ : RB → ℕ → Rg D) a, Rep D κ t τ → τ .x1 r = a →
      Out D κ S H dbl env t (Function.update τ .x1 (upd (τ .x1) r 1 fun _ => a + a))) :
    ∃ t', Node.run (explutCircuit S) κ H (emitTo bo d dbl) env t = pure t' ∧
      Rep D κ t' (stateAt σ bo f (p + r * D.K + i + 1)
        (upd w r 1 fun _ => Doubling.value u x r (i + 1))) ∧ Doubling.Keep t t' := by
  have hs := Doubling.space D κ
  have hrK : r * D.K ≤ 1 * D.K := Nat.mul_le_mul_right D.K (by omega)
  have hidx : seedIndex.eval κ env = r * D.N := by
    simp [seedIndex, Index.eval, Size.eval, hn, her, Nat.mul_comm]
  unfold emitTo
  refine ex_seq (ex_out (out_copy (n := 1) (b0 := .x1) (bo := bo)
    (o0 := r) (oo := p + r * D.K + i) (fun _ => Doubling.value u x r i) ht
    (by simp [Size.eval, hn]) hk hidx (by omega) hd (by omega)
    (fun a ha => by
      rw [show a = 0 by omega, stateAt, Function.update_of_ne hbo.symm, Function.update_self,
        Nat.add_zero, hw])) fun t1 hr1 hl1 => ?_)
  refine ex_out (hdbl t1 _ _ hr1 (by
      rw [Function.update_of_ne hbo.symm, stateAt, Function.update_of_ne hbo.symm,
        Function.update_self, hw])) fun t2 hr2 hl2 => ?_
  refine ex_nil ⟨?_, fun a ha => (hl2 a ha).trans (hl1 a ha)⟩
  simp only [stateAt, Function.update_self, Function.update_idem,
    Function.update_of_ne hbo.symm, Doubling.succ] at hr2
  rw [Function.update_comm hbo, Function.update_idem,
    ScaleRows.append_write _ _ _ _ _ (fun a ha => by
      rw [show a = 0 by omega, Nat.add_zero, hf])] at hr2
  exact hr2

set_option maxHeartbeats 1250000 in
/-- Expand both seeds in `x1` into `2 K` consecutive rings of `bo` starting at `p`. -/
theorem run_expandTo {bo : RB} {d : Index} {dbl : Node} (u x f : ℕ → Rg D) (p : ℕ)
    (hbo : bo ≠ .x1) (hlen : p + 2 * D.K ≤ bo.len D κ)
    (hf : ∀ r < 2, ∀ i < D.K, f (p + r * D.K + i) = Doubling.value u x r i)
    (hn : env "N" = D.N) (hk : env "K" = D.K)
    (hd : ∀ r i, d.eval κ (bindVar (bindVar env "r" r) "i" i) = (p + r * D.K + i) * D.N)
    (hdbl : ∀ r < 2, ∀ i t (τ : RB → ℕ → Rg D) a, Rep D κ t τ → τ .x1 r = a →
      Out D κ S H dbl (bindVar (bindVar env "r" r) "i" i) t
        (Function.update τ .x1 (upd (τ .x1) r 1 fun _ => a + a)))
    {t : Store} {w : ℕ → Rg D} (ht : Rep D κ t (stateAt σ bo f p w))
    (hw : ∀ r < 2, w r = Doubling.value u x r 0) :
    ∃ t', Node.run (explutCircuit S) κ H (expandTo bo d dbl) env t = pure t' ∧
      ∃ w', Rep D κ t' (stateAt σ bo f (p + 2 * D.K) w') ∧ Doubling.Keep t t' := by
  let I := fun r i t' => ∃ w, Rep D κ t' (stateAt σ bo f (p + r * D.K + i) w) ∧
    Doubling.Keep t t' ∧
    (r < 2 → w r = Doubling.value u x r i) ∧ (∀ l < 2, r < l → w l = Doubling.value u x l 0)
  have hi : I 0 0 t := by
    refine ⟨w, by simp only [Nat.zero_mul, Nat.add_zero]; exact ht, fun _ _ => rfl,
      hw 0, fun l h _ => hw l h⟩
  suffices row : ∀ r < (2 : Size).eval κ env, ∀ a, I r 0 a →
      ∃ b, Node.run (explutCircuit S) κ H (.loop "i" "K" (emitTo bo d dbl)) (bindVar env "r" r) a =
        pure b ∧ I (r + 1) 0 b by
    obtain ⟨z, hz, w', hzr, hzl, _⟩ := ex_loop (I := fun r => I r 0) hi row
    refine ⟨z, hz, w', ?_, hzl⟩
    change Rep D κ z (stateAt σ bo f (p + 2 * D.K + 0) w') at hzr
    rwa [Nat.add_zero] at hzr
  intro r hr' t0 ht'
  change r < 2 at hr'
  have hsize : ("K" : Size).eval κ (bindVar env "r" r) = D.K := by simp [Size.eval, bindVar, hk]
  suffices column : ∀ i < ("K" : Size).eval κ (bindVar env "r" r), ∀ a, I r i a →
      ∃ b, Node.run (explutCircuit S) κ H (emitTo bo d dbl) (bindVar (bindVar env "r" r) "i" i) a =
        pure b ∧ I r (i + 1) b by
    obtain ⟨b, hb, hs⟩ := ex_loop (I := I r) ht' column
    rw [hsize] at hs
    obtain ⟨w, hw, hl, _, hnx⟩ := hs
    refine ⟨b, hb, w, ?_, hl, fun hr => hnx _ hr (by omega), fun l hl h => hnx l hl (by omega)⟩
    rw [show p + (r + 1) * D.K + 0 = p + r * D.K + D.K by ring]
    exact hw
  intro i hi a ha
  rw [hsize] at hi
  obtain ⟨w, hw, hl, hcur, hnx⟩ := ha
  obtain ⟨b, hb, hs, hl'⟩ := stepTo (S := S) (env := bindVar (bindVar env "r" r) "i" i)
    u x f p r i hr' hi hbo hlen (hf r hr' i hi) hw (hcur hr') (by simp [bindVar, hn])
    (by simp [bindVar, hk]) (by simp [bindVar]) (hd r i) (hdbl r hr' i)
  refine ⟨b, hb, _, hs, fun y hy => (hl' y hy).trans (hl y hy), ?_, ?_⟩
  · intro _
    simp [upd]
  · intro l h hrl
    rw [upd_ge hrl]
    exact hnx _ h hrl

set_option maxHeartbeats 1000000 in
include hH0 in
/-- **The seed of the third loop.** One schoolbook product and a copy, then the doublings. -/
theorem ex_seed {bx byy bc : RB} {ix iy ic : Index} {p o q : ℕ} {x y c : Rg D}
    {ns : List Node} {Q : Store → Prop} (u v : ℕ → Rg D) (hr : Rep D κ s σ)
    (hk : env "K" = D.K) (hn : env "N" = D.N)
    (hix : ∀ i j, ix.eval κ (Schoolbook.ijEnv env i j) = p * D.N)
    (hiy : ∀ i j, iy.eval κ (Schoolbook.ijEnv env i j) = o * D.N)
    (hic : ic.eval κ env = q * D.N)
    (hl : p + 1 ≤ bx.len D κ) (hb : o + 1 ≤ byy.len D κ) (hq : q + 1 ≤ bc.len D κ)
    (hx : bx ≠ .x1) (hy : byy ≠ .x1) (hc : bc ≠ .x1)
    (hxx : σ bx p = x) (hyy : σ byy o = y) (hcc : σ bc q = c) (hshort : cnorm x ≤ 16)
    (h0 : x * y = Doubling.value u v 0 0) (h1 : c = Doubling.value u v 1 0)
    (k : ∀ s' (τ : RB → ℕ → Rg D), Rep D κ s' τ → τ .g2 = scaleGF D u v →
      (∀ b, b ≠ .g2 → b ≠ .x1 → τ b = σ b) →
      (∀ a, (∀ b : RB, b.name ≠ a) → s'.lookup a = s.lookup a) →
      ∃ s'', (Node.runAll (explutCircuit S) κ H ns env s' : m Store) = pure s'' ∧ Q s'') :
    ∃ s'', (Node.runAll (explutCircuit S) κ H (Schoolbook.clear :: Schoolbook.grid bx byy ix iy ::
      Schoolbook.foldAt .x1 ⟨0, []⟩ :: copyHigh bc ic :: Doubling.expand :: ns) env s : m Store) =
        pure s'' ∧ Q s'' := by
  refine ex_conv hH0 hr hk hn hix hiy hic hl hb hq hx hy hc hxx hyy hcc hshort ?_
  intro w t1 hr1 hw0 hw1 hl1
  have he : upd (σ .g2) 0 0 (scaleGF D u v) = σ .g2 := by funext r; simp [upd]
  have hr1' : Rep D κ t1 (stateAt σ .g2 (scaleGF D u v) 0 w) := by
    unfold stateAt
    rw [he, show σ .g2 = (Function.update σ .x1 w) .g2 by simp, Function.update_eq_self]
    exact hr1
  obtain ⟨t2, h2, w2, hr2, hl2⟩ := run_expandTo (S := S) (d := cacheIndex) u v
    (scaleGF D u v) 0 (by decide) (by simp only [RB.len, C2]; omega)
    (fun r hr i hi => by rw [Nat.zero_add, Doubling.entry u v r i hr hi]) hn hk
    (fun r i => by simp [cacheIndex, Index.eval, Size.eval, bindVar, hn, hk]; ring)
    (fun r hr i t τ a h ha => out_dblRing hH0 h (by simp [bindVar, hn]) (by simp [bindVar, hk])
      (by simp [bindVar]) hr ha) hr1'
    (fun r hr => by
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · rw [hw0, h0]
      · rw [hw1, h1])
  rw [Node.runAll_cons, expand_eq, h2, LawfulFailure.pure_eq, pure_bind]
  have hrep : Rep D κ t2 (Function.update (Function.update σ .x1 w2) .g2 (scaleGF D u v)) := by
    have hh : (Function.update σ .x1 w2) RB.g2 = σ .g2 := by simp
    simp only [stateAt, Nat.zero_add, ← hh] at hr2
    exact rep_full (b := .g2) hr2
  exact k t2 _ hrep (Function.update_self ..)
    (fun _ hb hx => by rw [Function.update_of_ne hb, Function.update_of_ne hx])
    (fun a h => (hl2 a h).trans (hl1 a h))

set_option maxHeartbeats 1600000 in
include hH0 in
/-- **The digit tensor product with one ordinary product per row.** The row `j` of
`ScaleG(u, v)` is the gadget expansion of `(u_j v_0, u_j)` when `v_1 = 1`. -/
theorem out_rowsFrom (src : RB) (u v : ℕ → Rg D)
    (hlen : 1 ≤ src.len D κ) (hx : src ≠ .x1) (hb : src ≠ .big2)
    (hu16 : ∀ j, cnorm (u j) ≤ 16) (hr : Rep D κ s σ)
    (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hc : env "C2" = C2 D) (hg : env "G4" = G4 D)
    (hu : ∀ j < G4 D, σ .VA (0 + j) = u j) (hv0 : σ src 0 = v 0) (hv1 : v 1 = 1) :
    ∃ w, Out D κ S H (rowsFrom src) env s
      (Function.update (Function.update σ .x1 w) .big2 (scaleGF D u v)) := by
  let f := scaleGF D u v
  let I := fun n t => ∃ w, Rep D κ t (stateAt σ .big2 f n w) ∧
    ∀ a, (∀ b : RB, b.name ≠ a) → t.lookup a = s.lookup a
  have hi : I (0 * C2 D) s := by
    have he : upd (σ .big2) 0 (0 * C2 D) f = σ .big2 := by funext r; simp [upd]
    exact ⟨σ .x1, by simpa only [stateAt, he, Function.update_eq_self] using hr, fun _ _ => rfl⟩
  have hG : ("G4" : Size).eval κ env = G4 D := hg
  suffices hrow : ∀ j < ("G4" : Size).eval κ env, ∀ t, I (j * C2 D) t →
      ∃ t', Node.run (explutCircuit S) κ H (rowFrom src) (bindVar env "j" j) t = pure t' ∧
        I ((j + 1) * C2 D) t' by
    obtain ⟨t, ht, w, hrep, hl⟩ := ex_loop (I := fun j => I (j * C2 D)) hi hrow
    rw [hG, ScaleRows.volume] at hrep
    have he : (Function.update σ .x1 w) RB.big2 = σ .big2 := by simp
    simp only [stateAt, ← he] at hrep
    exact ⟨w, t, ht, rep_full (b := .big2) hrep, hl⟩
  intro j hj t ht
  rw [hG] at hj
  obtain ⟨w, ht, hlk⟩ := ht
  have hbound : j * C2 D + C2 D ≤ CD D := by
    rw [← Nat.succ_mul, ← ScaleRows.volume]
    exact Nat.mul_le_mul_right _ hj
  have hC2 : C2 D = 2 * D.K := rfl
  let e := bindVar env "j" j
  have hk : e "K" = D.K := by simp [e, bindVar, hK]
  have hn : e "N" = D.N := by simp [e, bindVar, hN]
  have hVA : stateAt σ .big2 f (j * C2 D) w .VA j = u j := by
    simpa [stateAt] using hu j hj
  unfold rowFrom
  apply ex_seq
  refine ex_conv (p := j) (o := 0) (q := j) (x := u j) (y := v 0) (c := u j) hH0 ht hk hn
    (by intros; simp [Index.eval, Size.eval, Schoolbook.ijEnv, bindVar, hN, Nat.mul_comm])
    (by intros; simp [Index.eval, Size.eval])
    (by simp [Index.eval, Size.eval, bindVar, hN, Nat.mul_comm])
    hj hlen hj (by decide) hx (by decide)
    hVA (by rw [stateAt, Function.update_of_ne hb, Function.update_of_ne hx, hv0]) hVA (hu16 j) ?_
  intro w1 t1 hr1 hw0 hw1 hl1
  have hr1' : Rep D κ t1 (stateAt σ .big2 f (j * C2 D) w1) := by
    unfold stateAt at hr1 ⊢
    rw [Function.update_comm (show RB.big2 ≠ RB.x1 by decide), Function.update_idem] at hr1
    exact hr1
  obtain ⟨t2, h2, w2, hr2, hl2⟩ := run_expandTo (S := S) (env := e) (d := rowIndex)
    (fun _ => u j) v f (j * C2 D) (by decide) (by simp only [RB.len]; omega)
    (fun r hr i hi => by
      have hlt : r * D.K + i < C2 D := by
        have := Nat.mul_le_mul_right D.K (show r ≤ 1 by omega)
        omega
      show scaleGF D u v _ = _
      rw [Doubling.entry _ v r i hr hi, ScaleRows.row_eq u v j _ hlt, Nat.add_assoc])
    hn hk
    (fun r i => by simp [rowIndex, Index.eval, Size.eval, e, bindVar, hN, hK, hc]; ring)
    (fun r hr i t τ a h ha => out_dblWords hH0 h (by simp [e, bindVar, hN]) (by simp [e, bindVar, hK])
      (by simp [bindVar]) hr ha) hr1'
    (fun r hr => by
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · rw [hw0]; simp [Doubling.value, gad]
      · rw [hw1]; simp [Doubling.value, gad, hv1])
  refine ⟨t2, by rw [Node.runAll_cons, h2, LawfulFailure.pure_eq, pure_bind, Node.runAll_nil,
    LawfulFailure.pure_eq], w2, ?_, fun a ha => (hl2 a ha).trans ((hl1 a ha).trans (hlk a ha))⟩
  rw [Nat.succ_mul, hC2]
  rw [hC2] at hr2
  exact hr2

include hH0 in
/-- The original third-loop specialization. -/
theorem out_rows (u v : ℕ → Rg D) (hu16 : ∀ j, cnorm (u j) ≤ 16) (hr : Rep D κ s σ)
    (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hc : env "C2" = C2 D) (hg : env "G4" = G4 D)
    (hu : ∀ j < G4 D, σ .VA (0 + j) = u j) (hv0 : σ .sv 0 = v 0) (hv1 : v 1 = 1) :
    ∃ w, Out D κ S H rows env s
      (Function.update (Function.update σ .x1 w) .big2 (scaleGF D u v)) :=
  out_rowsFrom hH0 .sv u v (by simp [RB.len]) (by decide) (by decide) hu16 hr hN hK hc hg hu hv0 hv1

end AdvancedCryptography.ExpLUT.Arch.EncRun.RowSeed
