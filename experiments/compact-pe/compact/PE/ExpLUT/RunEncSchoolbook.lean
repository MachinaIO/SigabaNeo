import SigabaNeoStd.Lattices.Automorphism.Norm
import SigabaNeoStd.Lattices.Homomorphic.NoiseBound
import PE.ExpLUT.RunEncSteps
import PE.ExpLUT.Impl.LutMath
import PE.ExpLUT.Impl.ArithVecMat

/-!
# Negacyclic multiplication in the encryption circuit

The first two rings of x1 hold the ordinary convolution. Its next coefficient
holds a product. After the two coefficient loops, subtract the high half from
the low half to reduce modulo X^N + 1. The proof tracks every write including
the scratch area, and works for arbitrary input buffers and ring offsets.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Schoolbook
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Finset

variable {D : Dims}

def coeff (x : Rg D) (i : ℕ) : ZMod D.q :=
  if h : i < D.N then x.coeffs ⟨i,h⟩ else 0

theorem expand (x : Rg D) :
    x = ∑ i ∈ range D.N, coeff x i • (monoX D.N : Rg D) ^ i := by
  apply Negacyclic.ext
  funext k
  rw [Negacyclic.coeffs_sum, Finset.sum_apply]
  symm
  rw [sum_eq_single_of_mem k.val (mem_range.mpr k.isLt)]
  · rw [LutMath.coeffs_smul_monoX_pow]
    simp [coeff, k.isLt, LutMath.ind, Nat.mod_eq_of_lt (show k.val < 2 * D.N by omega)]
  · intro i hi hn
    have := mem_range.mp hi
    rw [LutMath.coeffs_smul_monoX_pow]
    simp [LutMath.ind, Nat.mod_eq_of_lt (show i < 2 * D.N by omega), hn,
      show i ≠ k.val + D.N by omega]

def row (x y : Rg D) (i j k : ℕ) : ZMod D.q :=
  ∑ r ∈ range j, if i + r = k then coeff x i * coeff y r else 0

def rows (x y : Rg D) (i k : ℕ) : ZMod D.q :=
  ∑ r ∈ range i, row x y r D.N k

theorem product (x y : Rg D) (k : Fin D.N) :
    (x * y).coeffs k = rows x y D.N k - rows x y D.N (k.val + D.N) := by
  conv_lhs => rw [expand x, expand y]
  rw [Finset.sum_mul, Negacyclic.coeffs_sum, Finset.sum_apply, rows, rows, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Negacyclic.coeffs_sum, Finset.sum_apply, row, row, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have h : i + j < 2 * D.N := by
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, LutMath.coeffs_smul_monoX_pow,
    LutMath.ind, Nat.mod_eq_of_lt h, mul_sub]
  simp [mul_ite]

def pack (D : Dims) (f : ℕ → ZMod D.q) (r : ℕ) : Rg D :=
  Negacyclic.ofCoeffs fun i => f (r * D.N + i.val)

def flat (D : Dims) (f : ℕ → Rg D) (p : ℕ) : ZMod D.q :=
  coeff (f (p / D.N)) (p % D.N)

theorem flat_at (f : ℕ → Rg D) (r : ℕ) {i : ℕ} (hi : i < D.N) :
    flat D f (r * D.N + i) = coeff (f r) i := by
  rw [flat, Nat.add_comm, Nat.add_mul_div_right _ _ D.N_pos, Nat.div_eq_of_lt hi,
    zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

@[simp] theorem pack_flat (f : ℕ → Rg D) : pack D (flat D f) = f := by
  funext r
  apply Negacyclic.ext
  funext i
  rw [pack, Negacyclic.coeffs_ofCoeffs, flat_at f r i.isLt]
  simp [coeff]

@[simp] theorem flat_pack (f : ℕ → ZMod D.q) : flat D (pack D f) = f := by
  funext p
  simp [flat, coeff, Nat.mod_lt _ D.N_pos, pack, Nat.div_add_mod']

def scalar (D : Dims) (a : ZMod D.q) : RR 1 D.K := algebraMap (ZMod D.q) (RR 1 D.K) a

theorem scalar_list (f : ℕ → ZMod D.q) (L : ℕ) :
    rlist 1 D.K L (fun i => scalar D (f i)) =
      (List.range L).map (fun i => (f i).val % 2 ^ D.K) := by
  have h := ArithVecMatTM.rlist_eq' 1 D.K L (fun i => scalar D (f i))
    (fun i => (f i).val % 2 ^ D.K) (by
      intro r _ i hi
      have : i = 0 := by omega
      simp [scalar, Negacyclic.coeffs_algebraMap, this])
  simpa using h

theorem flatten (f : ℕ → Rg D) (L : ℕ) :
    rlist D.N D.K L f = rlist 1 D.K (L * D.N) (fun p => scalar D (flat D f p)) := by
  rw [scalar_list]
  refine ArithVecMatTM.rlist_eq' _ _ _ _ _ fun r _ i hi => ?_
  rw [flat_at f r hi, coeff, dite_eq_left hi]

@[simp] theorem read_scalar (x : ZMod D.q) :
    relems 1 D.K (rlist 1 D.K 1 (fun _ => scalar D x)) 0 = scalar D x := by
  have h := scalar_list (D := D) (fun _ => x) 1
  rw [h]
  apply Negacyclic.ext
  funext i
  have hx : x.val < 2 ^ D.K := (ZMod.val_lt _).trans_le D.q_le
  simp [scalar, Negacyclic.coeffs_algebraMap, relems, relem,
    Nat.mod_eq_of_lt hx]

def word (D : Dims) (x : ZMod D.q) : List ℕ := rlist 1 D.K 1 (fun _ => scalar D x)

theorem word_eq (x : ZMod D.q) : word D x = [x.val] := by
  have hx : x.val < 2 ^ D.K := (ZMod.val_lt _).trans_le D.q_le
  rw [word, scalar_list (D := D) (fun _ => x), Nat.mod_eq_of_lt hx]
  rfl

theorem scalar_add (x y : ZMod D.q) (cs : List Bool) :
    WordAdd.meaning [D.K] [word D x, word D y] cs = [word D (x + y)] := by
  rw [word_eq, word_eq, word_eq]
  change [[Short.value .plus D.K x.val y.val]] = _
  rw [Short.plus_eq D.K_pos x y]

theorem scalar_sub (x y : ZMod D.q) (cs : List Bool) :
    WordSub.meaning [D.K] [word D x, word D y] cs = [word D (x - y)] := by
  rw [word_eq, word_eq, word_eq]
  change [[Short.value .minus D.K x.val y.val]] = _
  rw [Short.minus_eq D.K_pos x y]

theorem scalar_mul (x y : ZMod D.q) (hx : zabs x ≤ 16) (cs : List Bool) :
    ShortMul.meaning [D.K] [word D x, word D y] cs = [word D (x * y)] := by
  rw [word_eq, word_eq, word_eq]
  change [[Short.value .times D.K x.val y.val]] = _
  rw [Short.times_eq D.K_pos x y hx]

/-- This bound holds for every input bit string, including strings of the wrong length. -/
theorem secret_short (D : Dims) (l : List Bool) : cnorm (Samplers.cbdRing D 16 l) ≤ 16 := by
  rw [cnorm_le_iff]
  intro i
  rw [Samplers.cbdRing, Samplers.ringOf, Negacyclic.coeffs_ofCoeffs]
  unfold Samplers.cbdCoef
  rw [← Int.cast_sub]
  refine (zabs_intCast_le (q := D.q) _).trans ?_
  have h : ∀ a b : Finset (Fin 16), ((a.card : ℤ) - (b.card : ℤ)).natAbs ≤ 16 := by
    intro a b
    have ha : a.card ≤ 16 := by simpa using Finset.card_le_univ a
    have hb : b.card ≤ 16 := by simpa using Finset.card_le_univ b
    omega
  exact h _ _

theorem automorphism_short {s : Rg D} (hs : cnorm s ≤ 16) (j : ℕ) :
    cnorm (swF D s j 0) ≤ 16 := by
  change cnorm (aut D.N (gGen D.N (2 ^ D.b) ^ j) s) ≤ 16
  rw [cnorm_aut (coprime_pow_two (odd_gGen_pow D.W_dvd j) D.e)]
  exact hs

theorem digits_short (u : ℕ → Rg D) (j : ℕ) : cnorm (ginvF D u j) ≤ 16 :=
  (cnorm_binaryDigit_le _ _).trans (by decide)


theorem read_word (f : ℕ → Rg D) {p L : ℕ} (hp : p < L * D.N) :
    ((rlist D.N D.K L f).drop p).take 1 = word D (flat D f p) := by
  rw [flatten]
  have ht := take_drop_rlist (N := 1) (o := p) (c := 1) (L := L * D.N)
    (fun r => scalar D (flat D f r)) hp
  simp only [Nat.mul_one] at ht
  rw [ht]
  exact rlist_congr fun r hr => by rw [show r = 0 by omega, Nat.add_zero]

theorem write_word (f : ℕ → Rg D) {p L : ℕ} (hp : p < L * D.N) (x : ZMod D.q) :
    wr (rlist D.N D.K L f).toArray p (word D x) =
      (rlist D.N D.K L (pack D (Function.update (flat D f) p x))).toArray := by
  rw [flatten, flatten, flat_pack]
  have ht := wr_rlist (N := 1) (o := p) (n := 1) (L := L * D.N)
    (fun r => scalar D (flat D f r)) (fun _ => scalar D x) hp
  rw [Nat.mul_one] at ht
  rw [word, ht]
  congr 1
  refine rlist_congr fun r _ => ?_
  rcases lt_trichotomy r p with h|h|h
  · rw [upd_lt h, Function.update_of_ne h.ne]
  · subst r; simp [upd]
  · rw [upd_ge h, Function.update_of_ne h.ne']

theorem word_lt (x : ZMod D.q) : ∀ v ∈ word D x, v < 2 ^ D.K := rlist_lt_sf _ _ _ _

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable {κ S : ℕ} {H : Handler m} {env : String → ℕ} {s : Store} {σ : RB → ℕ → Rg D}

theorem out_scalar {op : Op} {ps : List Size} {a b dst : RB} {i j k : Index}
    {p q r : ℕ} {p0 p1 : Port} {z : ZMod D.q}
    (hH0 : H.coins 0 = pure []) (hr : Rep D κ s σ) (hk : env "K" = D.K)
    (hi : i.eval κ env = p) (hp : p < a.len D κ * D.N)
    (hj : j.eval κ env = q) (hq : q < b.len D κ * D.N)
    (ho : k.eval κ env = r) (hb : r < dst.len D κ * D.N)
    (hin : op.component.inputs = [p0,p1]) (hout : op.component.outputs.length = 1)
    (hc0 : p0.count.eval 0 (op.component.env (pvOf κ env ps)) = 1)
    (hw0 : p0.width.eval 0 (op.component.env (pvOf κ env ps)) = D.K)
    (hc1 : p1.count.eval 0 (op.component.env (pvOf κ env ps)) = 1)
    (hw1 : p1.width.eval 0 (op.component.env (pvOf κ env ps)) = D.K)
    (hreq : ∀ xs, op.component.require (pvOf κ env ps) xs = true)
    (hrand : op.component.randAt (pvOf κ env ps) = 0)
    (hmean : ∀ cs, op.component.meaning (pvOf κ env ps)
      [word D (flat D (σ a) p), word D (flat D (σ b) q)] cs = [word D z]) :
    Out D κ S H (.call op ps [⟨a.name,i⟩,⟨b.name,j⟩] [⟨dst.name,k⟩]) env s
      (Function.update σ dst (pack D (Function.update (flat D (σ dst)) r z))) := by
  apply out_of_put hr
  have h := run_call_2_1 (explutCircuit S) κ H (op := op) (ps := ps) (s := s) (env := env)
    (r0 := ⟨a.name,i⟩) (r1 := ⟨b.name,j⟩) (r := ⟨dst.name,k⟩) (Y := fun _ => word D z)
    hin hout (hr a) (by simp only [hi, hc0, size_rb]; exact hp)
    (by simp only [hi, hc0, hw0, read_word _ hp]; exact word_lt _)
    (hr b) (by simp only [hj, hc1, size_rb]; exact hq)
    (by simp only [hj, hc1, hw1, read_word _ hq]; exact word_lt _)
    (hreq _) (by simp only [hi,hj,hc0,hc1,read_word _ hp,read_word _ hq]; exact hmean)
    (hr dst) (RB.buffer S dst) (by intro cs; simp only [ho,word,length_rlistE,size_rb]; exact hb)
    (by intro cs; simpa [Size.eval,hk] using word_lt z)
  rw [h, hrand, hH0]
  simp only [LawfulFailure.pure_eq, pure_bind, ho, write_word _ hb]

/-- Two rings of ordinary convolution buckets followed by one product slot. -/
def cell (bx byy : RB) (ix iy : Index) : Node := .seq [
  .call ⟨ShortMul, ShortMul.tm⟩ ["K"]
    [⟨bx.name, ⟨ix.base,ix.terms ++ [("ci",1)]⟩⟩, ⟨byy.name, ⟨iy.base,iy.terms ++ [("cj",1)]⟩⟩]
    [⟨"x1", ⟨.mul 2 "N",[]⟩⟩],
  .call ⟨WordAdd, WordAdd.tm⟩ ["K"]
    [⟨"x1", ⟨0,[("ci",1),("cj",1)]⟩⟩, ⟨"x1", ⟨.mul 2 "N",[]⟩⟩]
    [⟨"x1", ⟨0,[("ci",1),("cj",1)]⟩⟩]]

def grid (bx byy : RB) (ix iy : Index) : Node :=
  .loop "ci" "N" (.loop "cj" "N" (cell bx byy ix iy))

def ijEnv (e : String → ℕ) (i j : ℕ) := bindVar (bindVar e "ci" i) "cj" j

def Inv (D : Dims) (κ : ℕ) (s : Store) (σ : RB → ℕ → Rg D) (u : ℕ → ZMod D.q)
    (t : Store) : Prop :=
  ∃ f : ℕ → ZMod D.q, Rep D κ t (Function.update σ .x1 (pack D f)) ∧
    (∀ k < 2 * D.N, f k = u k) ∧ ∀ a, (∀ b : RB, b.name ≠ a) → t.lookup a = s.lookup a

theorem slots (D : Dims) (κ : ℕ) : 2 * D.N < RB.x1.len D κ * D.N := by
  apply Nat.mul_lt_mul_of_pos_right _ D.N_pos
  simp only [RB.len, C2]
  have := D.hK
  omega

set_option maxHeartbeats 1000000 in
theorem run_cell {bx byy : RB} {ix iy : Index} {p o i j : ℕ} {x y : Rg D} {u : ℕ → ZMod D.q}
    {t : Store} (hH0 : H.coins 0 = pure []) (ht : Inv D κ s σ u t)
    (hk : env "K" = D.K) (hn : env "N" = D.N)
    (hi : i < D.N) (hj : j < D.N)
    (hix : ix.eval κ (ijEnv env i j) = p * D.N)
    (hy : iy.eval κ (ijEnv env i j) = o * D.N)
    (hb : o + 1 ≤ byy.len D κ) (hl : p + 1 ≤ bx.len D κ)
    (hx : bx ≠ .x1) (hsy : byy ≠ .x1)
    (hxx : σ bx p = x) (hyy : σ byy o = y) (hshort : cnorm x ≤ 16) :
    ∃ t', (Node.run (explutCircuit S) κ H (cell bx byy ix iy) (ijEnv env i j) t : m Store) = pure t' ∧
      Inv D κ s σ (fun k => u k + if i + j = k then coeff x i * coeff y j else 0) t' := by
  obtain ⟨f, hr, hf, hlk⟩ := ht
  let e := ijEnv env i j
  have hk' : e "K" = D.K := by simp [e, ijEnv, bindVar, hk]
  have hs := slots D κ
  have ha : p * D.N + i < bx.len D κ * D.N := by
    have := Nat.mul_le_mul_right D.N hl
    rw [Nat.succ_mul] at this
    omega
  have hb' : o * D.N + j < byy.len D κ * D.N := by
    have := Nat.mul_le_mul_right D.N hb
    rw [Nat.succ_mul] at this
    omega
  have ht : (⟨.mul 2 "N",[]⟩ : Index).eval κ e = 2 * D.N := by
    simp [Index.eval, Size.eval, e, ijEnv, bindVar, hn]
  have hc : (⟨0,[("ci",1),("cj",1)]⟩ : Index).eval κ e = i + j := by
    simp [Index.eval, Size.eval, e, ijEnv, bindVar]
  have hix' : (⟨ix.base,ix.terms ++ [("ci",1)]⟩ : Index).eval κ e = p * D.N + i := by
    rw [← hix]
    simp [Index.eval, Size.eval, e, ijEnv, bindVar, Nat.add_assoc]
  have hiy : (⟨iy.base,iy.terms ++ [("cj",1)]⟩ : Index).eval κ e = o * D.N + j := by
    rw [← hy]
    simp [Index.eval, Size.eval, e, ijEnv, bindVar, Nat.add_assoc]
  have hp : pvOf κ e ["K"] = [D.K] := by simp [pvOf, Size.eval, hk']
  have hsx : zabs (coeff x i) ≤ 16 := by
    rw [coeff, dite_eq_left hi]
    exact (zabs_coeffs_le_cnorm _ _).trans hshort
  let z := coeff x i * coeff y j
  unfold cell
  refine ex_seq (ex_out (out_scalar (dst := .x1) (a := bx) (b := byy) (z := z)
    hH0 hr hk' hix' ha hiy hb' ht hs
    rfl rfl (by rw [hp]; rfl) (by rw [hp]; rfl) (by rw [hp]; rfl) (by rw [hp]; rfl)
    (fun _ => rfl) (by rw [hp]; rfl) ?_) fun t1 hr1 hl1 => ?_)
  · intro cs
    rw [hp, Function.update_of_ne hx, Function.update_of_ne hsy,
      flat_at _ _ hi, flat_at _ _ hj, hxx, hyy]
    exact scalar_mul (D := D) _ _ hsx cs
  simp only [Function.update_self, flat_pack, Function.update_idem] at hr1
  refine ex_out (out_scalar (dst := .x1) (a := .x1) (b := .x1) (z := u (i+j) + z)
    hH0 hr1 hk' hc (by omega) ht hs hc (by omega)
    rfl rfl (by rw [hp]; rfl) (by rw [hp]; rfl) (by rw [hp]; rfl) (by rw [hp]; rfl)
    (fun _ => rfl) (by rw [hp]; rfl) ?_) fun t2 hr2 hl2 => ?_
  · intro cs
    rw [hp, Function.update_self, flat_pack, Function.update_self,
      Function.update_of_ne (show i + j ≠ 2 * D.N by omega), hf _ (by omega)]
    exact scalar_add (D := D) _ _ cs
  simp only [Function.update_self, flat_pack, Function.update_idem] at hr2
  refine ex_nil ⟨_, hr2, ?_, fun a h => (hl2 a h).trans ((hl1 a h).trans (hlk a h))⟩
  intro k h
  by_cases he : i + j = k
  · subst k; simp [z]
  · rw [Function.update_of_ne (Ne.symm he), Function.update_of_ne h.ne, hf k h]
    simp [he]

theorem run_grid {bx byy : RB} {ix iy : Index} {p o : ℕ} {x y : Rg D}
    {t : Store} (hH0 : H.coins 0 = pure []) (ht : Inv D κ s σ (fun _ => 0) t)
    (hk : env "K" = D.K) (hn : env "N" = D.N)
    (hix : ∀ i j, ix.eval κ (ijEnv env i j) = p * D.N)
    (hy : ∀ i j, iy.eval κ (ijEnv env i j) = o * D.N)
    (hb : o + 1 ≤ byy.len D κ) (hl : p + 1 ≤ bx.len D κ)
    (hx : bx ≠ .x1) (hsy : byy ≠ .x1)
    (hxx : σ bx p = x) (hyy : σ byy o = y) (hshort : cnorm x ≤ 16) :
    ∃ t', (Node.run (explutCircuit S) κ H (grid bx byy ix iy) env t : m Store) = pure t' ∧
      Inv D κ s σ (rows x y D.N) t' := by
  have h0 : rows x y 0 = fun _ => 0 := by funext k; simp [rows]
  have hz : ("N" : Size).eval κ env = D.N := hn
  unfold grid
  suffices step : ∀ i < ("N" : Size).eval κ env, ∀ a, Inv D κ s σ (rows x y i) a →
      ∃ b, (Node.run (explutCircuit S) κ H (.loop "cj" "N" (cell bx byy ix iy))
        (bindVar env "ci" i) a : m Store) = pure b ∧ Inv D κ s σ (rows x y (i+1)) b by
    have h := ex_loop (I := fun i => Inv D κ s σ (rows x y i)) (s := t) (by rw [h0]; exact ht) step
    rw [hz] at h
    exact h
  intro i hi a ha
  rw [hz] at hi
  let u := fun j k => rows x y i k + row x y i j k
  have hzi : ("N" : Size).eval κ (bindVar env "ci" i) = D.N := by simp [Size.eval,bindVar,hn]
  have hu : u 0 = rows x y i := by funext k; simp [u,row]
  have hu' : u (("N" : Size).eval κ (bindVar env "ci" i)) = rows x y (i+1) := by
    funext k; simp [u,rows,sum_range_succ,hzi]
  rw [← hu']
  refine ex_loop (I := fun j => Inv D κ s σ (u j)) (by rw [hu]; exact ha) ?_
  intro j hj b hb'
  rw [hzi] at hj
  have hstep : u (j+1) = fun k => u j k + if i+j=k then coeff x i * coeff y j else 0 := by
    funext k; simp [u,row,sum_range_succ,add_assoc]
  rw [hstep]
  exact run_cell hH0 hb' hk hn hi hj (hix i j) (hy i j) hb hl hx hsy hxx hyy hshort

namespace CoeffZip

/-- Add an inner loop counter to a ring-aligned index. -/
def atWord (i : Index) : Index := ⟨i.base, i.terms ++ [("zi", 1)]⟩

def op : Bool → Op
  | false => ⟨WordAdd, WordAdd.tm⟩
  | true => ⟨WordSub, WordSub.tm⟩

def combine (subtract : Bool) (x y : Rg D) : Rg D :=
  if subtract then x - y else x + y

def ringNode (subtract : Bool) (a b dst : RB) (i j k : Index) : Node :=
  .loop "zi" "N" (.call (op subtract) ["K"]
    [⟨a.name, atWord i⟩, ⟨b.name, atWord j⟩] [⟨dst.name, atWord k⟩])

private theorem meaning (subtract : Bool) (x y : Rg D) {u : ℕ} (hu : u < D.N)
    (cs : List Bool) :
    (op subtract).component.meaning [D.K] [word D (coeff x u), word D (coeff y u)] cs =
      [word D (coeff (combine subtract x y) u)] := by
  cases subtract
  · simp only [combine, Bool.false_eq_true, ite_false, coeff, dite_eq_left hu,
      Negacyclic.coeffs_add, Pi.add_apply]
    exact scalar_add (D := D) _ _ cs
  · simp only [combine, ite_true, coeff, dite_eq_left hu, Negacyclic.coeffs_sub, Pi.sub_apply]
    exact scalar_sub (D := D) _ _ cs

private def partialRing (f : ℕ → Rg D) (r : ℕ) (z : Rg D) (u : ℕ) :=
  pack D (upd (flat D f) (r * D.N) u (coeff z))

/-- The current coefficient is still readable in every ring, including the destination. -/
private theorem unread (a dst : RB) (p r : ℕ) (z : Rg D) {u : ℕ} (hu : u < D.N) :
    flat D ((Function.update σ dst (partialRing (σ dst) r z u)) a) (p * D.N + u) =
      coeff (σ a p) u := by
  by_cases h : a = dst
  · subst a
    rw [Function.update_self, partialRing, flat_pack]
    rcases lt_or_ge p r with hp | hp
    · have h := Nat.mul_le_mul_right D.N hp
      rw [Nat.succ_mul] at h
      rw [upd_lt (by omega), flat_at _ _ hu]
    · have := Nat.mul_le_mul_right D.N hp
      rw [upd_ge (by omega), flat_at _ _ hu]
  · rw [Function.update_of_ne h, flat_at _ _ hu]

private theorem finish (f : ℕ → Rg D) (r : ℕ) (z : Rg D) :
    partialRing f r z D.N = upd f r 1 (fun _ => z) := by
  funext p
  apply Negacyclic.ext
  funext i
  rw [partialRing, pack, Negacyclic.coeffs_ofCoeffs]
  rcases lt_trichotomy p r with h|h|h
  · have h' := Nat.mul_le_mul_right D.N h
    rw [Nat.succ_mul] at h'
    rw [upd_lt (by omega), upd_lt h, flat_at _ _ i.isLt]
    simp [coeff]
  · subst p
    rw [upd_mid i.isLt]
    simp [coeff, upd]
  · have h' := Nat.mul_le_mul_right D.N h
    rw [Nat.succ_mul] at h'
    rw [upd_ge (by omega), upd_ge h, flat_at _ _ i.isLt]
    simp [coeff]

private theorem advance (f : ℕ → Rg D) (r : ℕ) (z : Rg D) (u : ℕ) :
    pack D (Function.update (flat D (partialRing f r z u)) (r * D.N + u) (coeff z u)) =
      partialRing f r z (u + 1) := by
  unfold partialRing
  rw [flat_pack]
  congr 1
  funext p
  rcases lt_trichotomy p (r * D.N + u) with h|h|h
  · rw [Function.update_of_ne h.ne]
    simp [upd, h, show p < r * D.N + (u + 1) by omega]
  · subst p
    rw [Function.update_self, upd_mid (Nat.lt_succ_self u)]
  · rw [Function.update_of_ne h.ne', upd_ge (by omega), upd_ge (by omega)]

private theorem bound {p L u : ℕ} (hp : p < L) (hu : u < D.N) :
    p * D.N + u < L * D.N := by
  have h := Nat.mul_le_mul_right D.N hp
  rw [Nat.succ_mul] at h
  omega

private theorem atWord_eval {i : Index} {p u : ℕ}
    (hi : i.eval κ (bindVar env "zi" u) = p) :
    (atWord i).eval κ (bindVar env "zi" u) = p + u := by
  rw [← hi]
  simp [atWord, Index.eval, Size.eval, bindVar, Nat.add_assoc]

set_option maxHeartbeats 900000 in
/-- Scalar addition or subtraction at arbitrary ring offsets. All three buffers
may alias. Only the destination ring changes, and no scratch space is needed. -/
theorem out_ring (subtract : Bool) {a b dst : RB} {i j k : Index} {p q r : ℕ}
    (hH0 : H.coins 0 = pure []) (x y : Rg D) (hr : Rep D κ s σ)
    (hn : env "N" = D.N) (hk : env "K" = D.K)
    (hi : ∀ u, i.eval κ (bindVar env "zi" u) = p * D.N) (hp : p < a.len D κ)
    (hj : ∀ u, j.eval κ (bindVar env "zi" u) = q * D.N) (hq : q < b.len D κ)
    (ho : ∀ u, k.eval κ (bindVar env "zi" u) = r * D.N) (hb : r < dst.len D κ)
    (hx : σ a p = x) (hy : σ b q = y) :
    Out D κ S H (ringNode subtract a b dst i j k) env s
      (Function.update σ dst (upd (σ dst) r 1 (fun _ => combine subtract x y))) := by
  let z := combine subtract x y
  let I := fun u t => Rep D κ t (Function.update σ dst (partialRing (σ dst) r z u)) ∧
    ∀ w, (∀ d : RB, d.name ≠ w) → t.lookup w = s.lookup w
  have init : I 0 s := by
    have hz : upd (flat D (σ dst)) (r * D.N) 0 (coeff z) = flat D (σ dst) := by
      funext l; simp [upd]
    exact ⟨by simpa only [partialRing, hz, pack_flat, Function.update_eq_self] using hr,
      fun _ _ => rfl⟩
  have hn' : ("N" : Size).eval κ env = D.N := hn
  unfold ringNode
  generalize he : Node.call _ _ _ _ = body
  suffices step : ∀ u < ("N" : Size).eval κ env, ∀ t, I u t →
      ∃ t', Node.run (explutCircuit S) κ H body (bindVar env "zi" u) t = pure t' ∧ I (u+1) t' by
    obtain ⟨t, ht, hrep, hl⟩ := ex_loop init step
    rw [hn', finish] at hrep
    exact ⟨t, ht, hrep, hl⟩
  subst body
  intro u hu t ht
  rw [hn'] at hu
  have hk' : bindVar env "zi" u "K" = D.K := by simp [bindVar, hk]
  have hps : pvOf κ (bindVar env "zi" u) ["K"] = [D.K] := by simp [pvOf, Size.eval, hk']
  have h := out_scalar (S := S) (a := a) (b := b) (dst := dst) (z := coeff z u)
    (op := op subtract) (ps := ["K"])
    (p0 := pt "x" 1 "K") (p1 := pt "y" 1 "K")
    hH0 ht.1 hk' (atWord_eval (hi u)) (bound hp hu) (atWord_eval (hj u)) (bound hq hu)
    (atWord_eval (ho u)) (bound hb hu)
    (by cases subtract <;> rfl) (by cases subtract <;> rfl)
    (by rw [hps]; cases subtract <;> rfl) (by rw [hps]; cases subtract <;> rfl)
    (by rw [hps]; cases subtract <;> rfl) (by rw [hps]; cases subtract <;> rfl)
    (by cases subtract <;> intro <;> rfl) (by rw [hps]; cases subtract <;> rfl)
    (by intro cs
        rw [hps, unread a dst p r z hu, unread b dst q r z hu, hx, hy]
        exact meaning subtract x y hu cs)
  obtain ⟨t', ht', hrep, hl⟩ := h
  rw [Function.update_self, advance, Function.update_idem] at hrep
  exact ⟨t', ht', hrep, fun w hw => (hl w hw).trans (ht.2 w hw)⟩

end CoeffZip

def clearIndex : Index := ⟨0,[("half", "N")]⟩

def clear : Node := .loop "half" 2
  (CoeffZip.ringNode true .x1 .x1 .x1 clearIndex clearIndex clearIndex)

def foldAt (bo : RB) (d : Index) : Node :=
  CoeffZip.ringNode true .x1 .x1 bo ⟨0,[]⟩ ⟨"N",[]⟩ d

def foldHigh (bo : RB) : Node := foldAt bo ⟨0,[("col","N")]⟩


def columns (pair : Bool) (sz : Size) (bx bo : RB) (i j : Index) : Node :=
  .loop "col" sz (.seq ([clear, grid bx .mpk ⟨0,[]⟩ i, foldHigh bo] ++
    (if pair then [CoeffZip.ringNode false bo .mpk bo ⟨0, [("col", "N")]⟩ j ⟨0, [("col", "N")]⟩] else [])))

theorem two_le (D : Dims) (κ : ℕ) : 2 ≤ RB.x1.len D κ := by
  simp only [RB.len, C2]
  have := D.hK
  omega

theorem run_clear (hH0 : H.coins 0 = pure []) (hr : Rep D κ s σ)
    (hk : env "K" = D.K) (hn : env "N" = D.N) :
    ∃ t, (Node.run (explutCircuit S) κ H clear env s : m Store) = pure t ∧
      Inv D κ s σ (fun _ => 0) t := by
  let I := fun k t => ∃ w, Rep D κ t (Function.update σ .x1 w) ∧
    (∀ r < k, w r = 0) ∧ ∀ a, (∀ b : RB, b.name ≠ a) → t.lookup a = s.lookup a
  have h0 : I 0 s := ⟨σ .x1, by simpa using hr, by simp, fun _ _ => rfl⟩
  unfold clear
  suffices step : ∀ k < (2 : Size).eval κ env, ∀ t, I k t →
      ∃ t', (Node.run (explutCircuit S) κ H
        (CoeffZip.ringNode true .x1 .x1 .x1 clearIndex clearIndex clearIndex)
        (bindVar env "half" k) t : m Store) = pure t' ∧ I (k+1) t' by
    obtain ⟨t,he,w,hr',hz,hl⟩ := ex_loop (I := I) h0 step
    refine ⟨t, he, flat D w, by rw [pack_flat]; exact hr', ?_, hl⟩
    intro k h
    have hd := (Nat.div_lt_iff_lt_mul D.N_pos).mpr h
    rw [flat, hz _ hd]
    simp [coeff, Negacyclic.coeffs_zero]
  intro k hk' t ht
  change k < 2 at hk'
  obtain ⟨w,hr',hz,hl⟩ := ht
  have hb := hk'.trans_le (two_le D κ)
  have he : ∀ u, clearIndex.eval κ (bindVar (bindVar env "half" k) "zi" u) = k * D.N := by
    intro u; simp [clearIndex, Index.eval, Size.eval, bindVar, hn, Nat.mul_comm]
  obtain ⟨v,hv,hrv,hlv⟩ := CoeffZip.out_ring true (S := S) (a := .x1) (b := .x1)
    (dst := .x1) (env := bindVar env "half" k) (p := k) (q := k) (r := k)
    hH0 (w k) (w k) hr' (by simp [bindVar,hn]) (by simp [bindVar,hk])
    he hb he hb he hb (by simp) (by simp)
  rw [Function.update_self, Function.update_idem] at hrv
  refine ⟨v, hv, _, hrv, ?_, fun n h => (hlv n h).trans (hl n h)⟩
  intro r h
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
  · simp [upd, not_le.mpr hlt, hz _ hlt]
  · simp [upd, CoeffZip.combine]

theorem out_fold {bo : RB} {d : Index} {o : ℕ} (hH0 : H.coins 0 = pure [])
    (x y : Rg D) (hr : Rep D κ s σ) (hn : env "N" = D.N) (hk : env "K" = D.K)
    (hd : ∀ u, d.eval κ (bindVar env "zi" u) = o * D.N) (ho : o < bo.len D κ)
    (hx : σ .x1 0 = x) (hy : σ .x1 1 = y) :
    Out D κ S H (foldAt bo d) env s (Function.update σ bo (upd (σ bo) o 1 (fun _ => x - y))) := by
  have ha := two_le D κ
  exact CoeffZip.out_ring true (p := 0) (q := 1) (r := o) hH0 x y hr hn hk
    (by intros; simp [Index.eval,Size.eval]) (by omega)
    (by intros; simp [Index.eval,Size.eval,bindVar,hn]) ha hd ho hx hy


theorem fold_eq {f : ℕ → ZMod D.q} {x y : Rg D}
    (hf : ∀ k < 2 * D.N, f k = rows x y D.N k) :
    pack D f 0 - pack D f 1 = x * y := by
  apply Negacyclic.ext
  funext k
  rw [Negacyclic.coeffs_sub, Pi.sub_apply, pack, pack, Negacyclic.coeffs_ofCoeffs,
    Negacyclic.coeffs_ofCoeffs, zero_mul, zero_add, one_mul, Nat.add_comm D.N,
    hf _ (by omega), hf _ (by omega), product]

private theorem upd_single {α : Type} (f g : ℕ → α) (c : ℕ) (x : α) (hx : x = g c) :
    upd (upd f 0 c g) c 1 (fun _ => x) = upd f 0 (c + 1) g := by
  funext r
  rcases lt_trichotomy r c with hr|hr|hr
  · rw [upd_lt hr]
    simp [upd, hr, show r < c + 1 by omega]
  · subst r; simp [upd, hx]
  · rw [upd_ge (by omega), upd_ge (by omega), upd_ge (by omega)]

private theorem upd_col {α : Type} (f g : ℕ → α) (c : ℕ) (p q : ℕ → α)
    (hq : q 0 = g c) :
    upd (upd (upd f 0 c g) c 1 p) c 1 q = upd f 0 (c + 1) g := by
  funext r
  rcases lt_trichotomy r c with hr|hr|hr
  · rw [upd_lt hr, upd_lt hr]
    simp [upd, hr, show r < c + 1 by omega]
  · subst r
    simp [upd, hq]
  · rw [upd_ge (by omega), upd_ge (by omega), upd_ge (by omega), upd_ge (by omega)]

set_option maxHeartbeats 1600000 in
/-- Each column forms the ordinary product in x1 and folds its two halves.
Only x1 and the requested output buffer may change. -/
theorem out_columns (pair : Bool) {sz : Size} {n o : ℕ} {bx bo : RB} {i j : Index}
    (hH0 : H.coins 0 = pure []) (x mp : ℕ → Rg D) (hsx : cnorm (x 0) ≤ 16) (hr : Rep D κ s σ)
    (hn : sz.eval κ env = n) (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hi : ∀ c a b, i.eval κ (ijEnv (bindVar env "col" c) a b) = (o + c) * D.N)
    (hj : pair = true → ∀ c u, j.eval κ (bindVar (bindVar env "col" c) "zi" u) = (o + (n + c)) * D.N)
    (hb : o + (if pair then 2 * n else n) ≤ RB.mpk.len D κ) (ho : n ≤ bo.len D κ)
    (hl : 1 ≤ bx.len D κ) (hxb : bx ≠ bo) (hmb : RB.mpk ≠ bo)
    (hxs : bx ≠ .x1) (hos : bo ≠ .x1)
    (hx : σ bx 0 = x 0) (h1 : x 1 = 1) (hm : σ .mpk = mp) :
    ∃ w, Out D κ S H (columns pair sz bx bo i j) env s
      (Function.update (Function.update σ .x1 w) bo (upd (σ bo) 0 n (vecMatF D mp (if pair then 2 else 1) n x o))) := by
  have hb1 : o + n ≤ RB.mpk.len D κ := by split at hb <;> omega
  let g := vecMatF D mp (if pair then 2 else 1) n x o
  let state := fun c w => Function.update (Function.update σ .x1 w) bo (upd (σ bo) 0 c g)
  let I := fun c t => ∃ w, Rep D κ t (state c w) ∧
    ∀ a, (∀ b : RB, b.name ≠ a) → t.lookup a = s.lookup a
  have init : I 0 s := by
    have e : state 0 (σ .x1) = σ := by
      funext b r
      by_cases h : b = bo
      · subst b; simp [state, upd]
      · simp [state, h]
    exact ⟨σ .x1, by rw [e]; exact hr, fun _ _ => rfl⟩
  unfold columns
  simp only [List.cons_append, List.nil_append]
  generalize he : Node.seq _ = body
  suffices step : ∀ c < sz.eval κ env, ∀ t, I c t →
      ∃ t', (Node.run (explutCircuit S) κ H body (bindVar env "col" c) t : m Store) =
        pure t' ∧ I (c + 1) t' by
    obtain ⟨s', heq, hs⟩ := ex_loop init step
    rw [hn] at hs
    obtain ⟨w,hw⟩ := hs
    exact ⟨w,s',heq,hw⟩
  subst body
  intro c hc t ht
  obtain ⟨w,ht,hlk⟩ := ht
  rw [hn] at hc
  have hk : bindVar env "col" c "K" = D.K := by simp [bindVar, hK]
  have hd : bindVar env "col" c "N" = D.N := by simp [bindVar, hN]
  obtain ⟨a,ha,hia⟩ := run_clear (S := S) hH0 ht hk hd
  obtain ⟨b,he,hf,hrb,hs,hlb⟩ := run_grid (S := S) (bx := bx) (byy := .mpk) (p := 0)
    (ix := ⟨0,[]⟩) (x := x 0) (y := mp (o+c))
    hH0 hia hk hd (by intros; simp [Index.eval, Size.eval]) (hi c) (by omega) hl hxs (by decide)
    (by simp [state,hxb,hxs,hx]) (by simp [state,hmb,hm]) hsx
  have hp := fold_eq hs
  have hrb' : Rep D κ b (state c (pack D hf)) := by
    unfold state at hrb ⊢
    rw [Function.update_comm hos, Function.update_idem] at hrb
    exact hrb
  apply ex_seq
  rw [Node.runAll_cons,ha,LawfulFailure.pure_eq,pure_bind,Node.runAll_cons,he,
    LawfulFailure.pure_eq,pure_bind]
  unfold foldHigh
  refine ex_out (out_fold (bo := bo) (o := c) hH0 (pack D hf 0) (pack D hf 1)
    hrb' hd hk (by intro u; simp [Index.eval,Size.eval,bindVar,hN,Nat.mul_comm])
    (by omega) (by simp [state,hos.symm]) (by simp [state,hos.symm])) fun t1 hr1 hl1 => ?_
  cases pair
  · refine ex_nil ⟨pack D hf,?_, fun a ha => (hl1 a ha).trans ((hlb a ha).trans (hlk a ha))⟩
    simp only [state, Function.update_self, Function.update_idem] at hr1
    have hv : pack D hf 0 - pack D hf 1 = g c := by
      rw [hp]
      simp [g, vecMatF]
    rw [upd_single _ _ _ _ hv] at hr1
    exact hr1
  change o + 2 * n ≤ _ at hb
  have hcol : ∀ u, (⟨0, [("col", "N")]⟩ : Index).eval κ
      (bindVar (bindVar env "col" c) "zi" u) = c * D.N := by
    intro u; simp [Index.eval, Size.eval, bindVar, hN, Nat.mul_comm]
  refine ex_out (CoeffZip.out_ring false (a := bo) (b := .mpk) (dst := bo)
    (p := c) (q := o + (n + c)) (r := c) hH0
    (x 0 * mp (o + c)) (mp (o + (n + c))) hr1 hd hk
    hcol (by omega) (hj rfl c) (by omega) hcol (by omega)
    (by rw [Function.update_self]; simpa [upd] using hp)
    (by simp [state, hmb, hm])) fun t2 hr2 hl2 => ?_
  refine ex_nil ⟨pack D hf,?_, fun a ha => (hl2 a ha).trans ((hl1 a ha).trans
    ((hlb a ha).trans (hlk a ha)))⟩
  have hv : x 0 * mp (o + c) + mp (o + (n + c)) = g c := by
    simp [g, vecMatF, Finset.sum_range_succ, h1]
  simp only [state, Function.update_self, Function.update_idem, CoeffZip.combine,
    Bool.false_eq_true, ite_false] at hr2
  rw [upd_col _ _ _ _ _ hv] at hr2
  exact hr2

theorem ex_columns {n : Node} {ns : List Node} {Q : Store → Prop}
    {τ : (ℕ → Rg D) → RB → ℕ → Rg D}
    (h : ∃ w, Out D κ S H n env s (τ w))
    (k : ∀ w s', Rep D κ s' (τ w) → (∀ x, (∀ b : RB, b.name ≠ x) → s'.lookup x = s.lookup x) →
      ∃ s'', (Node.runAll (explutCircuit S) κ H ns env s' : m Store) = pure s'' ∧ Q s'') :
    ∃ s'', (Node.runAll (explutCircuit S) κ H (n :: ns) env s : m Store) = pure s'' ∧ Q s'' := by
  obtain ⟨w,hw⟩ := h
  exact ex_out hw (k w)

theorem ex_columns' {n : Node} {ns : List Node} {Q : Store → Prop}
    {bo : RB} {g : ℕ → Rg D}
    (h : ∃ w, Out D κ S H n env s (Function.update (Function.update σ .x1 w) bo g))
    (k : ∀ s' (τ : RB → ℕ → Rg D), Rep D κ s' τ → τ bo = g →
      (∀ b, b ≠ bo → b ≠ .x1 → τ b = σ b) →
      (∀ x, (∀ b : RB, b.name ≠ x) → s'.lookup x = s.lookup x) →
      ∃ s'', (Node.runAll (explutCircuit S) κ H ns env s' : m Store) = pure s'' ∧ Q s'') :
    ∃ s'', (Node.runAll (explutCircuit S) κ H (n :: ns) env s : m Store) = pure s'' ∧ Q s'' := by
  obtain ⟨w,hw⟩ := h
  exact ex_out hw fun s' hr hl => k s' _ hr (Function.update_self ..)
    (fun _ hb hx => by rw [Function.update_of_ne hb,Function.update_of_ne hx]) hl

end AdvancedCryptography.ExpLUT.Arch.EncRun.Schoolbook
