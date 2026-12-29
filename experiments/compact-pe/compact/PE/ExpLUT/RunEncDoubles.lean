import PE.ExpLUT.RunEncScaleRows

/-!
# A gadget row from two products and repeated doubling

First compute the two seed rings. For each seed we emit its multiples
in increasing digit order. The two seeds are stored in the beginning of
x1, which is overwritten before any subsequent use.
-/

noncomputable section
set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Doubling
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

def seed (u x : RB) : Node :=
  .call ⟨VecMat, VecMat.tm⟩ [1,2,"N","K"]
    [⟨u.name,⟨0,[]⟩⟩, ⟨x.name,⟨0,[]⟩⟩] [⟨"x1",⟨0,[]⟩⟩]

def emit : Node := .seq [
  .copy ⟨"g2",⟨0,[("r", .mul "K" "N"), ("i","N")]⟩⟩ ⟨"x1",⟨0,[("r","N")]⟩⟩ "N",
  .call ⟨RAdd,RAdd.tm⟩ [1,"N","K"]
    [⟨"x1",⟨0,[("r","N")]⟩⟩, ⟨"x1",⟨0,[("r","N")]⟩⟩]
    [⟨"x1",⟨0,[("r","N")]⟩⟩]]

def expand : Node := .loop "r" 2 (.loop "i" "K" emit)

variable {D : Dims}

def value (u x : ℕ → Rg D) (r i : ℕ) := u 0 * x r * gad D.N D.K i

theorem succ (u x : ℕ → Rg D) (r i : ℕ) :
    value u x r i + value u x r i = value u x r (i+1) := by
  simp only [value, gad, pow_succ, mul_two, map_add, mul_add]

theorem entry (u x : ℕ → Rg D) (r i : ℕ) (hr : r < 2) (hi : i < D.K) :
    value u x r i = scaleGF D u x (r * D.K + i) := by
  have h : r * D.K + i < 2 * D.K := by
    have := Nat.mul_le_mul_right D.K hr
    rw [Nat.succ_mul] at this
    omega
  unfold value scaleGF
  rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.add_comm (r*D.K) i,
    Nat.add_mul_div_right _ _ D.K_pos, Nat.div_eq_of_lt hi, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable {κ S : ℕ} {H : Handler m} {env : String → ℕ} {s : Store} {σ : RB → ℕ → Rg D}
variable (hH0 : H.coins 0 = pure [])

theorem space (D : Dims) (κ : ℕ) : 2 ≤ RB.x1.len D κ := by
  simp only [RB.len, C2]
  have := D.K_pos
  omega

include hH0 in
theorem run_seed {a b : RB} (u x : ℕ → Rg D) (hr : Rep D κ s σ)
    (hn : env "N" = D.N) (hk : env "K" = D.K)
    (ha : 1 ≤ a.len D κ) (hb : 2 ≤ b.len D κ)
    (hu : σ a 0 = u 0) (hx : ∀ r < 2, σ b (0 + r) = x r) :
    ∃ w, Out D κ S H (seed a b) env s (Function.update σ .x1 w) ∧
      ∀ r < 2, w r = value u x r 0 := by
  obtain ⟨t,hh,hr',hl⟩ := out_VecMat (S := S) (mm := 1) (n := 2) (b0 := a) (b1 := b)
    (bo := .x1) (o0 := 0) (o1 := 0) (oo := 0) (ps := [1,2,"N","K"])
    (i0 := ⟨0,[]⟩) (i1 := ⟨0,[]⟩) (io := ⟨0,[]⟩)
    hH0 u x hr (by simp [pvOf,Size.eval,hn,hk]) hk (by simp [Index.eval,Size.eval]) ha
    (by simp [Index.eval,Size.eval]) hb (by simp [Index.eval,Size.eval]) (space D κ)
    (fun r h => by simpa [show r = 0 by omega] using hu) hx
  refine ⟨_, ⟨t,hh,hr',hl⟩, ?_⟩
  intro r h
  rw [show r = 0+r by simp, upd_mid h]
  simp [value,gad]

/-- The prefix of length n is already in its final order. -/
def state (σ : RB → ℕ → Rg D) (f : ℕ → Rg D) (n : ℕ) (w : ℕ → Rg D) :=
  Function.update (Function.update σ .x1 w) .g2 (upd (σ .g2) 0 n f)

def Keep (s t : Store) : Prop :=
  ∀ a, (∀ b : RB, b.name ≠ a) → t.lookup a = s.lookup a

set_option maxHeartbeats 750000 in
include hH0 in
theorem step (u x : ℕ → Rg D) (r i : ℕ) (hr : r < 2) (hi : i < D.K)
    {t : Store} {w : ℕ → Rg D}
    (ht : Rep D κ t (state σ (scaleGF D u x) (r*D.K+i) w))
    (hw : w r = value u x r i)
    (hn : env "N" = D.N) (hk : env "K" = D.K)
    (her : env "r" = r) (hei : env "i" = i) :
    ∃ t', Node.run (explutCircuit S) κ H emit env t = pure t' ∧
      Rep D κ t' (state σ (scaleGF D u x) (r*D.K+i+1)
        (upd w r 1 fun _ => value u x r (i+1))) ∧ Keep t t' := by
  have hs := space D κ
  have hidx : (⟨0,[("r","N")]⟩ : Index).eval κ env = r * D.N := by
    simp [Index.eval,Size.eval,hn,her,Nat.mul_comm]
  unfold emit
  refine ex_seq (ex_out (out_copy (n := 1) (b0 := .x1) (bo := .g2)
    (o0 := r) (oo := r*D.K+i) (fun _ => value u x r i) ht
    (by simp [Size.eval,hn]) hk hidx (by omega)
    (by simp [Index.eval,Size.eval,hn,hk,her,hei]; ring)
    (by have := Nat.mul_le_mul_right D.K hr; rw [Nat.succ_mul] at this
        simp only [RB.len, C2]; omega)
    (fun a ha => by simp [state,show a = 0 by omega,hw])) fun t1 hr1 hl1 => ?_)
  refine ex_out (out_RAdd (n := 1) (b0 := .x1) (b1 := .x1) (bo := .x1)
    (o0 := r) (o1 := r) (oo := r) hH0 (fun _ => value u x r i) (fun _ => value u x r i)
    hr1 (by simp [pvOf,Size.eval,hn,hk]) hk hidx (by omega) hidx (by omega) hidx (by omega)
    (fun a ha => by simp [state,show a=0 by omega,hw])
    (fun a ha => by simp [state,show a=0 by omega,hw])) fun t2 hr2 hl2 => ?_
  refine ex_nil ⟨?_, fun a ha => (hl2 a ha).trans (hl1 a ha)⟩
  simp only [state,Function.update_self,Function.update_idem,
    Function.update_of_ne (show RB.x1 ≠ RB.g2 by decide), succ] at hr2
  rw [Function.update_comm (show RB.g2 ≠ RB.x1 by decide), Function.update_idem,
    ScaleRows.append_write _ _ _ _ _ (fun a ha => by
      rw [show a = 0 by omega, Nat.add_zero, entry u x r i hr hi])] at hr2
  exact hr2

set_option maxHeartbeats 1250000 in
include hH0 in
/-- Expand either a product or a copy of the two seeds in x1. -/
theorem run_from {first : Node} (u x : ℕ → Rg D)
    (hn : env "N" = D.N) (hk : env "K" = D.K)
    (hs : ∃ w, Out D κ S H first env s (Function.update σ .x1 w) ∧
      ∀ r < 2, w r = value u x r 0) :
    ∃ w, Out D κ S H (.seq [first,expand]) env s
      (Function.update (Function.update σ .x1 w) .g2 (scaleGF D u x)) := by
  let f := scaleGF D u x
  let I := fun r i t => ∃ w, Rep D κ t (state σ f (r * D.K + i) w) ∧ Keep s t ∧
    (r < 2 → w r = value u x r i) ∧ (∀ l < 2, r < l → w l = value u x l 0)
  obtain ⟨w,⟨t,he,ht,hl⟩,hw⟩ := hs
  have hi : I 0 0 t := by
    have he : upd (σ .g2) 0 (0 * D.K + 0) f = σ .g2 := by funext r; simp [upd]
    have hd : state σ f (0 * D.K + 0) w = Function.update σ .x1 w := by
      unfold state
      rw [he, ← Function.update_of_ne (show RB.g2 ≠ RB.x1 by decide) w σ, Function.update_eq_self]
    exact ⟨w, by rw [hd]; exact ht, hl, hw _, fun l h _ => hw l h⟩
  suffices row : ∀ r < (2 : Size).eval κ env, ∀ a, I r 0 a →
      ∃ b, Node.run (explutCircuit S) κ H (.loop "i" "K" emit) (bindVar env "r" r) a =
        pure b ∧ I (r+1) 0 b by
    obtain ⟨z,hz,w',hzr,hzl,_⟩ := ex_loop (I := fun r => I r 0) hi row
    have hh : (Function.update σ .x1 w') RB.g2 = σ .g2 := by simp
    change Rep D κ z (state σ f (2 * D.K + 0) w') at hzr
    simp only [state, Nat.add_zero, ← hh] at hzr
    refine ⟨w', z, ?_, rep_full (b := .g2) hzr, hzl⟩
    change Node.run (explutCircuit S) κ H expand env t = pure z at hz
    simp only [Node.run_seq, Node.runAll_cons, he, hz, LawfulFailure.pure_eq, pure_bind,
      Node.runAll_nil]
  intro r hr' t ht'
  change r < 2 at hr'
  have hsize : ("K" : Size).eval κ (bindVar env "r" r) = D.K := by simp [Size.eval, bindVar, hk]
  suffices column : ∀ i < ("K" : Size).eval κ (bindVar env "r" r), ∀ a, I r i a →
      ∃ b, Node.run (explutCircuit S) κ H emit (bindVar (bindVar env "r" r) "i" i) a =
        pure b ∧ I r (i+1) b by
    obtain ⟨b,hb,hs⟩ := ex_loop (I := I r) ht' column
    rw [hsize] at hs
    obtain ⟨w,hw,hl,_,hnx⟩ := hs
    refine ⟨b,hb,w,?_,hl,fun hr => hnx _ hr (by omega),fun l hl h => hnx l hl (by omega)⟩
    rw [Nat.add_zero,Nat.succ_mul]
    exact hw
  intro i hi a ha
  rw [hsize] at hi
  obtain ⟨w,hw,hl,hcur,hnx⟩ := ha
  obtain ⟨b,hb,hs,hl'⟩ := step (S := S) (env := bindVar (bindVar env "r" r) "i" i)
    hH0 u x r i hr' hi hw (hcur hr') (by simp [bindVar,hn]) (by simp [bindVar,hk])
    (by simp [bindVar]) (by simp [bindVar])
  refine ⟨b,hb,_,hs,fun y hy => (hl' y hy).trans (hl y hy),?_,?_⟩
  · intro _
    simp [upd]
  · intro l h hrl
    rw [upd_ge hrl]
    exact hnx _ h hrl

include hH0 in
theorem run {a b : RB} (u x : ℕ → Rg D) (hr : Rep D κ s σ)
    (hn : env "N" = D.N) (hk : env "K" = D.K)
    (ha : 1 ≤ a.len D κ) (hb : 2 ≤ b.len D κ)
    (hu : σ a 0 = u 0) (hx : ∀ r < 2, σ b (0 + r) = x r) :
    ∃ w, Out D κ S H (.seq [seed a b,expand]) env s
      (Function.update (Function.update σ .x1 w) .g2 (scaleGF D u x)) := by
  exact run_from hH0 u x hn hk (run_seed (a := a) (b := b) hH0 u x hr hn hk ha hb hu hx)

/-- With multiplier one, a single copy supplies both starting values. -/
def copySeed (b : RB) : Node :=
  .copy ⟨"x1", ⟨0, []⟩⟩ ⟨b.name, ⟨0, []⟩⟩ (.mul 2 "N")

include hH0 in
theorem run_one {b : RB} (x : ℕ → Rg D) (hr : Rep D κ s σ)
    (hn : env "N" = D.N) (hk : env "K" = D.K)
    (hb : 2 ≤ b.len D κ) (hx : ∀ r < 2, σ b (0 + r) = x r) :
    ∃ w, Out D κ S H (.seq [copySeed b,expand]) env s
      (Function.update (Function.update σ .x1 w) .g2 (scaleGF D (oneF D) x)) := by
  refine run_from hH0 (oneF D) x hn hk ?_
  refine ⟨_, out_copy (c := .mul 2 "N") (n := 2) (b0 := b) (bo := .x1)
    (o0 := 0) (oo := 0) (i0 := ⟨0,[]⟩) (io := ⟨0,[]⟩) x hr
    (by simp [Size.eval, hn]) hk (by simp [Index.eval, Size.eval]) (by simpa using hb)
    (by simp [Index.eval, Size.eval]) (by simpa using space D κ) hx, ?_⟩
  intro r h
  simp [upd, h, value, oneF, gad]

/-- Replace two consecutive calls by a single sequence when consuming a run proof. -/
theorem cons {p q : Node} {ns : List Node} {Q : Store → Prop}
    (h : ∃ s', (Node.runAll (explutCircuit S) κ H (.seq [p,q] :: ns) env s : m Store) =
      pure s' ∧ Q s') :
    ∃ s', (Node.runAll (explutCircuit S) κ H (p :: q :: ns) env s : m Store) =
      pure s' ∧ Q s' := by
  change ∃ s', (Node.runAll (explutCircuit S) κ H ([p,q] ++ ns) env s : m Store) = pure s' ∧ Q s'
  rw [Node.runAll_append]
  simpa only [Node.runAll_cons, Node.run_seq, Node.runAll_nil, LawfulFailure.pure_eq, bind_assoc,
    pure_bind] using h

end AdvancedCryptography.ExpLUT.Arch.EncRun.Doubling
