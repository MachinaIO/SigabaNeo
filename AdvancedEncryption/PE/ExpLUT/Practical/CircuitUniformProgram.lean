import PE.ExpLUT.Practical.CircuitUniformFields

/-! Padded branching programs for the KeyGen and Dec inputs. Totalize
the depth and entries, zero the inactive suffix, and check the re-encoding. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FinitePE
open ExpLUTSaved.EncNet (Frame RawInput)
open ExpLUTSaved.Uniform.SetupNet (small large)
variable {p : Params} (h : FinitePE.Fits p)

abbrev Raw (p : Params) : Ctx S → (S → ProgramFields p) → Type :=
  Both Index (Both (Vec p.tMax Index) (Vec p.tMax (Vec p.W Index)))
def Program (p : Params) (G : Ctx S) (F : S → BP p) := Raw p G (fun t => fields (F t))

def widthCost (n : ℕ) := (n+1)*modStep (n+1)
def readCost (p : Params) := widthCost p.tMax + (p.tMax * widthCost p.ell +
  p.tMax*(p.W*widthCost p.w))
def normCost (d n : ℕ) := (d+1)*4 + widthCost n + (n+1)*3
def editCost (p : Params) := (p.tMax+1)*4 + (p.tMax+1)*3 +
  (p.tMax * normCost p.tMax p.ell + p.tMax*(p.W*normCost p.tMax p.w))
def bpRead (p : Params) := readCost p + editCost p

def rawCode (p : Params) :=
  (finCode (p.tMax+1)).pair (((finCode (p.ell+1)).vec p.tMax).pair
    (((finCode (p.w+1)).vec p.W).vec p.tMax))

def rawParser : Parser (rawCode p) (Raw (S := S) p) (readCost p) :=
  (indexParser (Nat.succ_pos _)).prod (((indexParser (Nat.succ_pos _)).vec _).prod
    (((indexParser (Nat.succ_pos _)).vec _).vec _))

def depth (z : ProgramFields p) := if 0 < z.1.val then z.1.val else 1
theorem bound (z : ProgramFields p) (ht : 0 < p.tMax) : depth z ≤ p.tMax := by
  unfold depth
  split
  · exact Nat.le_of_lt_succ z.1.isLt
  · exact ht

def normalize (h : FinitePE.Fits p) (z : ProgramFields p) : BP p :=
  let ht : 0 < p.tMax := h.alg.2.2.2.2.2.2.2.1
  let he : 0 < p.ell := h.alg.2.2.2.2.2.2.1
  let hw : 0 < p.w := h.alg.2.2.2.2.2.2.2.2.1
  let cast := fun i : Fin (depth z) => (⟨i.val,i.isLt.trans_le (bound z ht)⟩ : Fin p.tMax)
  ⟨depth z,by unfold depth; split <;> omega,bound z ht,
    fun i => ⟨_,Nat.mod_lt (z.2.1 (cast i)).val he⟩,
    fun i j => ⟨_,Nat.mod_lt (z.2.2 (cast i) j).val hw⟩⟩

include h in
theorem restore (F : BP p) : normalize h (fields F) = F := by
  apply fields_injective
  have e : depth (fields F) = F.depth := by simp [depth,fields,F.positive]
  refine Prod.ext (Fin.ext e) (Prod.ext (funext fun i => Fin.ext ?_)
    (funext fun i => funext fun j => Fin.ext ?_))
  all_goals
    by_cases hi : i.val < F.depth
    · simp [fields,normalize,hi,
        Nat.mod_eq_of_lt (Fin.isLt _),depth,F.positive]
    · simp [fields,normalize,hi,depth,F.positive]

private def restrict {d : ℕ} {D : S → ℕ} {a : S → Fin (n+1)}
    (hn : 0 < n) (w : Word G D) (hd : Net.Fits D (d+1))
    (i : Fin d) (v : Index G a) :
    Σ H, Plan G H (normCost d n) ×' Word H
      (fun t => if i.val < D t then (a t).val%n else 0) := by
  have b : n+1 < 2^(n+1) := Nat.lt_two_pow_self
  obtain ⟨_,r,k⟩ := less (wc i.val) w
    (fun _ => (Nat.lt_succ_of_lt i.isLt).trans Nat.lt_two_pow_self) hd
  obtain ⟨_,s,y⟩ := reduce n hn (Nat.le_trans (Nat.le_succ n) b.le)
    (Word.up v r) (fun t => (a t).isLt.trans b)
  obtain ⟨_,l,f⟩ := mux (k.inc s.sub) y (wc 0)
    (fun t => (Nat.mod_lt _ hn).trans (Nat.lt_succ_self n) |>.trans b)
    (fun _ => Nat.two_pow_pos _)
  exact ⟨_,(r.seq s).seq l,by simpa using f⟩

include h
def normalizeNet {z : S → ProgramFields p} (w : Raw p G z) :
    Σ H, Plan G H (editCost p) ×' Program p H (fun t => normalize h (z t)) := by
  have ht : 0 < p.tMax := h.alg.2.2.2.2.2.2.2.1
  have he : 0 < p.ell := h.alg.2.2.2.2.2.2.1
  have hw : 0 < p.w := h.alg.2.2.2.2.2.2.2.2.1
  have b : p.tMax+1 < 2^(p.tMax+1) := Nat.lt_two_pow_self
  have l : Net.Fits (fun t => (z t).1.val) (p.tMax+1) := fun t => (z t).1.isLt.trans b
  obtain ⟨_,r,k⟩ := less (wc 0) w.1 (fun _ => Nat.two_pow_pos _) l
  obtain ⟨D,s,v⟩ := mux k (Word.up w.1 r) (wc 1) l
    (fun _ => Nat.lt_succ_of_le ht |>.trans b)
  have d : Word D (fun t => depth (z t)) := by simpa [depth] using v
  have hd : Net.Fits (fun t => depth (z t)) (p.tMax+1) := fun t =>
    (Nat.lt_succ_of_le (bound (z t) ht)).trans b
  let F := fun t => fields (normalize h (z t))
  have a : Calc D (p.tMax*normCost p.tMax p.ell) (Vec p.tMax Index)
      (fun t => (F t).2.1) := by
    apply Calc.vec si
    intro i L e
    obtain ⟨_,g,y⟩ := restrict he (fun j => (d j).inc e) hd i
      (si ((r.seq s).sub.trans e) (w.2.1 i))
    refine ⟨_,g,?_⟩
    unfold Index
    convert y using 1
    funext t
    simp only [F,fields]
    by_cases hi : i.val < (normalize h (z t)).depth
    · rw [dite_eq_left hi,ite_eq_left (show i.val < depth (z t) from hi)]; rfl
    · rw [dite_eq_right hi,ite_eq_right (show ¬i.val < depth (z t) from hi)]; rfl
  have c : Calc D (p.tMax*(p.W*normCost p.tMax p.w)) (Vec p.tMax (Vec p.W Index))
      (fun t => (F t).2.2) := by
    apply Calc.vec (sv _ si)
    intro i
    apply Calc.vec si
    intro j L e
    obtain ⟨_,g,y⟩ := restrict hw (fun l => (d l).inc e) hd i
      (si ((r.seq s).sub.trans e) (w.2.2 i j))
    refine ⟨_,g,?_⟩
    unfold Index
    convert y using 1
    funext t
    simp only [F,fields]
    by_cases hi : i.val < (normalize h (z t)).depth
    · rw [dite_eq_left hi,ite_eq_left (show i.val < depth (z t) from hi)]; rfl
    · rw [dite_eq_right hi,ite_eq_right (show ¬i.val < depth (z t) from hi)]; rfl
  obtain ⟨_,g,y⟩ := (a.both c (sv _ si)) D (Sub.refl _)
  exact ⟨_,(r.seq s).seq g,Word.up d g,y⟩

def bpParser : Parser (bpCode p) (Program (S := S) p) (bpRead p) := by
  refine ⟨fun _ _ e _ a => rawParser.stable e a,fun _ _ w => rawParser.out w,?_⟩
  intro G x a
  obtain ⟨_,r,z,w,l⟩ := (rawParser (p := p)).inv a
  obtain ⟨_,g,y⟩ := normalizeNet h w
  refine ⟨_,r.seq g,_,y,fun t F e => ?_⟩
  rw [l t (fields F) e,restore h]

def decInput :
    Parser ((decCode h).pair (bpCode p))
      (Both (Both (PublicW (S := S) p) (Both (Vec p.keyLength (Narrow p)) (CipherW p)))
        (Program p)) (pkRead p+(p.keyLength*qRead p+ctRead p)+bpRead p) :=
  (decParser h).prod (bpParser h)

def keyInput :
    Parser ((masterCode h).pair (bpCode p))
      (Both (Both (PublicW (S := S) p) (Vec p.mBar (Vec p.tau (Narrow p)))) (Program p))
      (pkRead p+p.mBar*(p.tau*qRead p)+bpRead p) :=
  (masterParser h).prod (bpParser h)

end
end ExpLUTSaved.Uniform.DecNet
