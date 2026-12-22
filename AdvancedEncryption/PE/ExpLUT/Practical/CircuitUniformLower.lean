import PE.ExpLUT.Practical.CircuitUniformMemory

/-! Lower a relocatable kernel to the exact coin loader and gate language.
The loader invariant imposes no condition on the untouched suffix. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

open ExpLUTSaved.EncNet (Frame startStore readAll)
variable {m n r u : ℕ} {a w : List Bool} {s : Mem}

structure Initial (m n : ℕ) (a w : List Bool) (s : Mem) : Prop where
  coins : ∀ i : ℕ, i < m → s i = w[i]?.getD false
  inputs : ∀ i : ℕ, i < n → s (m+i) = a[i]?.getD false
  check : s (m+n) = decide (a.length = n)

theorem initial_store (h : m+n ≤ r) (t : Frame m n) :
    Initial m n t.2.val t.1.val (view (startStore h t)) := by
  have v := (EncNet.start_spec h).1
  refine ⟨fun i hi => v i _ (Or.inl ⟨hi,rfl⟩) (by change i < m+n+1; omega) t,
    fun i hi => v (m+i) _ (Or.inr (Or.inl ⟨i,rfl,hi,rfl⟩)) (by change m+i < m+n+1; omega) t,
    v (m+n) _ (Or.inr (Or.inr ⟨rfl,rfl⟩)) (Nat.lt_succ_self _) t⟩

def mock (s : Mem) : Store := { mem := fun i => some (s i.toNat) }
@[simp] theorem view_mock (s : Mem) : view (mock s) = s := by funext; simp [view,mock]

/-- Pointwise specialization of a layout. The other frames use the ordinary
loader store, so the supplied suffix can be arbitrary at the frame of interest. -/
theorem layout_at (t : Frame m n) (h : Initial m n t.2.val t.1.val s) :
    ∃ y, Net.Layout (EncNet.initial m n) y ∧ y t = mock s := by
  classical
  let k := (Nat.le_refl (m+n))
  refine ⟨fun d => if d = t then mock s else startStore k d,?_,by simp⟩
  intro i a u j d
  dsimp only
  split
  · subst d
    change view (mock s) i = _
    rw [view_mock]
    rcases u with ⟨l,rfl⟩ | ⟨b,rfl,l,rfl⟩ | ⟨rfl,rfl⟩
    · exact h.coins _ l
    · exact h.inputs _ l
    · exact h.check
  · exact (EncNet.start_spec k).1 i a u j d

def Bin.top (x : Bin) := max (max x.a x.b) x.dst
def Kernel.top (k : Kernel) := max ((k.ops.map Bin.top).max?.getD 0)
  (max k.flag.addr ((k.out.map Ref.addr).max?.getD 0))

def bounded (r i : ℕ) : Fin (r+1) := ⟨min i r,by omega⟩
def Bin.cap (r : ℕ) (x : Bin) : Step r :=
  ⟨⟨bounded r x.a,none⟩,⟨bounded r x.b,none⟩,x.fn,bounded r x.dst⟩
def Ref.cap (r : ℕ) (x : Ref) : Source r := ⟨bounded r x.addr,x.lit⟩
def Kernel.lower (r : ℕ) (k : Kernel) : Body r :=
  ⟨k.ops.map (Bin.cap r),k.flag.cap r,k.out.map (Ref.cap r)⟩

theorem cap_bin (x : Bin) (h : x.top ≤ r) : Bin.of (x.cap r) = x := by
  simp only [Bin.top,max_le_iff] at h
  simp only [Bin.cap,Bin.of,bounded,min_eq_left h.1.1,min_eq_left h.1.2,min_eq_left h.2]
  rfl

theorem cap_ref (x : Ref) (h : x.addr ≤ r) : Ref.of (x.cap r) = x := by
  simp only [Ref.cap,Ref.of,bounded,min_eq_left h]

private theorem leMax {xs : List ℕ} {i : ℕ} (e : i ∈ xs) : i ≤ xs.max?.getD 0 := by
  match h : xs.max? with
  | none => simp [List.max?_eq_none_iff.mp h] at e
  | some m => exact (List.max?_eq_some_iff.mp h).2 _ e

theorem lower_exact (k : Kernel) (h : k.top ≤ r) : Kernel.of (k.lower r) = k := by
  simp only [Kernel.top,max_le_iff] at h
  simp only [Kernel.of,Kernel.lower,List.map_map,cap_ref _ h.2.1]
  have u : k.ops.map (Bin.of ∘ Bin.cap r) = k.ops :=
    (List.map_congr_left (g := id) (fun x e => cap_bin x ((leMax (List.mem_map_of_mem e)).trans h.1))).trans (List.map_id _)
  have v : k.out.map (Ref.of ∘ Ref.cap r) = k.out :=
    (List.map_congr_left (g := id) (fun x e => cap_ref x ((leMax (List.mem_map_of_mem e)).trans h.2.2))).trans (List.map_id _)
  rw [u,v]

def Kernel.file (m n : ℕ) (k : Kernel) : File m n k.top := k.lower _

theorem lower_eval (k : Kernel) (t : Frame m n) :
    let h : m+n ≤ width m n k.top := by unfold width; omega
    eval t.2.val (expand (k.file m n)) t.1.val = k.run (view (startStore h t)) := by
  intro h
  rw [expand,eval,List.foldl_append,kernel_exact]
  change (startStore h t).out ++ (Kernel.of (k.lower (width m n k.top))).run _ = _
  rw [(EncNet.start_spec h).2,lower_exact k (by unfold width; omega),List.nil_append]
  rfl

structure Correct (k : Kernel) (S : Stage) : Prop where
  run : ∀ a w s, w.length = S.coinCount → Initial S.coinCount S.inputBound a w s → k.run s = S.eval a w

variable {k : Kernel} {S : Stage}
theorem Correct.gates (h : Correct k S) (a w : List Bool) (e : w.length = S.coinCount) :
    eval a (expand (k.file S.coinCount S.inputBound)) w = S.eval a w := by
  let t : Frame S.coinCount S.inputBound := (⟨w,e⟩,⟨a⟩)
  exact (lower_eval k t).trans (h.run a w _ e (initial_store _ t))

def Correct.circuit (h : Correct k S) : Circuit S :=
  ⟨_,expand (k.file S.coinCount S.inputBound),fun a w _ e => h.gates a w e⟩

end ExpLUTSaved.Uniform.Batch
