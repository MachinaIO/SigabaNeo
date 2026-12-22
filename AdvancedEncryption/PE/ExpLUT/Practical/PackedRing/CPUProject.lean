import PE.ExpLUT.Practical.PackedRing.Fallback
import PE.ExpLUT.Practical.PackedRing.Project

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
/-- In the calendar order, the packed host path elides the two remainders. -/
def fastDrop (t m a b : ℕ) :=
  mul64 m (plus m (minus m a b) (if t/2 < b then t else 0)) (inverse m t)

theorem fast_drop (ht : Valid t) (hm : Valid m) (he : t < m) (ha : a < m) (hb : b < t) :
    fastDrop t m a b = generalDrop t m a b ∧ generalDrop t m a b = packedDrop t m a b := by
  have h₁ : Rep m a (a:ZMod m) := ⟨ha,rfl⟩
  have h₂ : Rep t b ((b:ℤ):ZMod t) := ⟨hb,by rw [Int.cast_natCast]⟩
  exact ⟨by rw [generalDrop,Nat.mod_eq_of_lt (hb.trans he),Nat.mod_eq_of_lt he];rfl,
    (drop_general ht hm he.ne h₁ h₂).val.symm.trans (drop_packed ht hm he h₁ h₂).val⟩

def narrow (v : Vec) (t : ℕ) : Vec := fun m => fastDrop t m (v m) (v t)

theorem fold_eq {v w : Vec} {l : List ℕ} {f g : Vec → ℕ → Vec}
    (hs : ∀ {t u : ℕ} {v w : Vec}, Valid t → Valid u → t < u → v t < t → v u < u →
      w t = v t → w u = v u → g w t u = f v t u ∧ f v t u < u)
    (hl : Supported l) (hp : l.Pairwise (· < ·)) (hv : ∀ t ∈ l, v t < t)
    (hm : Valid m) (he : ∀ t ∈ l, t < m) (ha : v m < m)
    (hw : ∀ t ∈ l, w t = v t) (hw' : w m = v m) :
    l.foldl g w m = l.foldl f v m := by
  induction l generalizing v w with
  | nil => exact hw'
  | cons t l ih =>
    obtain ⟨ht,hp⟩ := List.pairwise_cons.mp hp
    have h {u} := @hs t u v w (hl t (by simp))
    have hf (u) (hu : u ∈ l) := h (hl u (by simp [hu])) (ht u hu)
      (hv t (by simp)) (hv u (by simp [hu])) (hw t (by simp)) (hw u (by simp [hu]))
    have he' := h hm (he t (by simp)) (hv t (by simp)) ha (hw _ (by simp)) hw'
    exact ih (fun u hu => hl _ (by simp [hu])) hp (fun u hu => (hf u hu).2)
      (fun u hu => he _ (by simp [hu])) he'.2 (fun u hu => (hf u hu).1) he'.1

theorem fold_step {t u : ℕ} {y w : Vec} (ht : Valid t) (hu : Valid u) (hg : t<u)
    (hy : y t < t) (hr : y u < u) (hh : w t = y t) (hw : w u = y u) :
    narrow w t u = peel true y t u ∧ peel true y t u < u := by
  have hp := drop_packed (z := y t) ht hu hg ⟨hr,rfl⟩ ⟨hy,by rw [Int.cast_natCast]⟩
  simp only [peel,ite_true,narrow]
  refine ⟨?_,hp.fit⟩
  have h := fast_drop ht hu hg hr hy
  have he := h.1.trans h.2
  exact (congrArg₂ (fastDrop t u) hw hh).trans he

theorem narrow_eq {v : Vec} {l : List ℕ} (hl : Supported l)
    (hp : l.Pairwise (· < ·)) (hv : ∀ t ∈ l, v t < t)
    (hm : Valid m) (he : ∀ t ∈ l, t < m) (ha : v m < m) :
    l.foldl narrow v m = drops true v l m := by
  exact fold_eq (f := peel true) (g := narrow) fold_step hl hp hv hm he ha (by intros;rfl) rfl

def cpuPrep (x : Buffer) (digit : Option ℕ) (j : ℕ) : Vec := fun t =>
  match digit with
  | none => x t j
  | some d => mul64 t (x t j) (weight d t)

def cpuProject (x : Buffer) (digit : Option ℕ) : Buffer :=
  fun m i => calendar.pPrimes.reverse.foldl narrow (cpuPrep x digit i) m

def ringProject (x : Buffer) (digit : Option ℕ) : Buffer :=
  fun m i => drops false (cpuPrep x digit i) calendar.pPrimes.reverse m

theorem cpu_project {x : Buffer} {digit : Option ℕ} (hx : Canonical true x)
    (hd : ∀ d ∈ digit, d < 30) (hm : m ∈ calendar.qPrimes) (hi : i < N) :
    cpuProject x digit m i = project x digit m i ∧ ringProject x digit m i = project x digit m i := by
  obtain ⟨A,hA⟩ := encoding hx
  have hh (t : ℕ) (ht : Valid t) : cpuPrep x digit i t = prep x digit i t := by
    cases digit with
    | none => rfl
    | some d =>
      have ha := hx _ ht _ hi
      have hb := (weight_rep (hd d rfl) t ht).fit
      have := limits ht
      simp only [cpuPrep,prep,mul64_eq ht (show x t i < 2^64 by omega) hb,
        mul32_eq ht (show x t i < 2^32 by omega) hb]
  have hs : ∃ z, Represents basis (prep x digit i) z := by
    cases digit with
    | none => exact ⟨_,prepared hA ⟨i,hi⟩⟩
    | some d => exact ⟨_,weighted hA (hd d rfl) ⟨i,hi⟩⟩
  obtain ⟨z,hz⟩ := hs
  have hv : Represents basis (cpuPrep x digit i) z := by
    intro t ht;rw [hh _ ht];exact hz _ ht
  have hp : calendar.pPrimes.reverse.Pairwise (· < ·) := by decide +kernel
  have hl : Supported calendar.pPrimes.reverse := fun _ h => p_valid (List.mem_reverse.mp h)
  have he : ∀ t ∈ calendar.pPrimes.reverse, t < m := fun _ h => split_lt _ hm _ (List.mem_reverse.mp h)
  rw [cpuProject,narrow_eq hl hp (fun _ h => (hv _ (hl _ h)).fit) (q_valid hm) he (hv _ (q_valid hm)).fit]
  have h := drop_all hz hm
  have hd' (p : Bool) : Rep m (drops p (cpuPrep x digit i) calendar.pPrimes.reverse m)
      (Dc.dc calendar.p m z) := by
    rw [Params.p,← List.prod_reverse]
    exact drops_rep hl (hp.imp fun h => by cases p;exact h.ne;exact h)
      (fun _ h => hv _ (hl _ h)) (q_valid hm) (fun t h => by cases p;exact (he t h).ne;exact he t h)
      (hv _ (q_valid hm))
  exact ⟨(hd' true).val.symm.trans h.val,(hd' false).val.symm.trans h.val⟩

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
