import PE.ExpLUT.Practical.CircuitUniformLower

/-! Read a generated plan in an arbitrary ambient memory. The initial
inputs and coins are the only assumptions on that memory. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

open ExpLUTSaved.EncNet (Frame)
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet FinitePE
variable {m n r u : ℕ} {s : Mem} {D : Ctx (Frame m n)}

def code (r : ℕ) (p : Plan (EncNet.initial m n) D u) : List Bin :=
  (p.code.map (Instr.decode r)).map Bin.of

theorem read_code (t : Frame m n) (h : Initial m n t.2.val t.1.val s)
    (p : Plan (EncNet.initial m n) D u) (le : D.len ≤ r)
    {a : Sig (Frame m n)} (b : Known D a) :
    Ref.read (exec (code r p) s) (Ref.of (b.src.decode r)) = a t := by
  obtain ⟨y,l,e⟩ := layout_at t h
  have d := b.read (p.sound (fun _ => []) l le).1 le t
  have k := (steps_exact [] (p.code.map (Instr.decode r)) (y t)).1
  rw [e,view_mock] at k
  unfold code
  rw [←k,←e]
  exact d

theorem exec_keep (xs : List Bin) (i : ℕ) (h : ∀ x ∈ xs, x.dst ≠ i) (s : Mem) :
    exec xs s i = s i := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [exec_cons,ih (fun y e => h y (List.mem_cons_of_mem _ e)),Bin.run,
      Function.update_of_ne (Ne.symm (h x (by simp)))]

theorem code_keep (p : Plan (EncNet.initial m n) D u) (l : m+n+1 ≤ r) :
    ∀ x ∈ code r p, m+n+1 ≤ x.dst := by
  intro x e
  simp only [code,List.mem_map] at e
  obtain ⟨_,⟨i,hi,rfl⟩,rfl⟩ := e
  have d := List.mem_map_of_mem (f := Instr.dst) hi
  rw [p.fresh,List.mem_range'] at d
  obtain ⟨j,_,e⟩ := d
  change m+n+1 ≤ min i.dst r
  rw [e]
  exact le_min (Nat.le_add_right _ _) l

theorem end_correct {S : Stage} {α : Type} {c : Codec α}
    {f : Frame S.coinCount S.inputBound → Option α}
    (p : Build (EncNet.initial S.coinCount S.inputBound) u (Encoded c) f)
    (e : ∀ t, c.put (f t) = S.eval t.2.val t.1.val) :
    Correct (Kernel.of (emit p)) S := by
  obtain ⟨D,l,b,y,⟨os,g⟩,j⟩ := p
  let m := S.coinCount
  let n := S.inputBound
  let r := width m n u
  have le : D.len ≤ r := by rw [l.exactLen]; exact Nat.add_le_add_left l.bound _
  constructor
  intro a w s hw h
  let t : Frame m n := (⟨w,hw⟩,⟨a⟩)
  have bo := read_code t h l le b
  have ou : ((outputs r os).map Ref.of).map (Ref.read (exec (code r l) s)) = c.code.enc (y t) := by
    rw [←g t]
    simp only [outputs,List.map_map]
    exact List.map_congr_left fun i _ => read_code t h l le i.2
  change (if Ref.read (exec (code r l) s) (Ref.of (b.src.decode r))
    then ((outputs r os).map Ref.of).map (Ref.read (exec (code r l) s)) else []) =
    S.eval t.2.val t.1.val
  rw [bo,ou,←e t]
  by_cases hv : (f t).isSome
  · simp [j t hv,Codec.put]
  · simp [Option.not_isSome_iff_eq_none.mp hv,Codec.put]

structure Test (m n : ℕ) where
  ops : List Bin
  bits : Fin m → Ref

abbrev Flags (m : ℕ) := List Bool → List Bool → Fin m → Bool

structure Tests (p : Test m n) (f : Flags m) : Prop where
  keep : ∀ x ∈ p.ops, m+n+1 ≤ x.dst
  ok : ∀ a w s, w.length = m → Initial m n a w s →
    ∀ i, Ref.read (exec p.ops s) (p.bits i) = f a w i

def Network (m n u : ℕ) (f : Flags m) :=
  Σ D, Plan (EncNet.initial m n) D u ×' ∀ i : Fin m, Known D (fun t => f t.2.val t.1.val i)

variable {f : Flags m}
def Network.test (p : Network m n u f) : Test m n :=
  ⟨code (width m n u) p.2.1,fun i => Ref.of ((p.2.2 i).src.decode (width m n u))⟩

theorem Network.tests (p : Network m n u f) : Tests p.test f := by
  refine ⟨code_keep p.2.1 (Nat.le_add_right _ _),?_⟩
  intro a w s h l i
  have le : p.1.len ≤ width m n u := by
    rw [p.2.1.exactLen]
    exact Nat.add_le_add_left p.2.1.bound _
  exact read_code (m := m) (n := n) (⟨w,h⟩,⟨a⟩) l p.2.1 le (p.2.2 i)

end ExpLUTSaved.Uniform.Batch
