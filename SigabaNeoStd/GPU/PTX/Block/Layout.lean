import SigabaNeoStd.GPU.PTX.Block.Access
import SigabaNeoStd.GPU.PTX.DecodeHelper
import SigabaNeoStd.GPU.PTX.Launch

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! The ABI-v1 layout in kernels with both parameters and shared variables.
Each CTA receives a separate copy of its shared storage. -/

set_option maxHeartbeats 1200000

def launch (grid threads dyn : UInt32) (cooperative := false) : PtxLaunchConfig :=
  ⟨grid, 1, 1, threads, 1, 1, dyn, cooperative⟩

structure Signature (d : KDecoded) (name : String) (dyn : ℕ) : Prop where
  params : d.params = (abiV1Vars name).vars
  fixed : (d.vars dyn).vars.filter (·.space == .param) = (abiV1Vars name).vars
  globals : (d.vars dyn).vars.filter (·.space == .global) = []
  dirs : d.dirs = []
  peers : d.peers = false
  distinct : ((abiV1Vars name).vars.map (·.name)).Nodup

variable {d : KDecoded} {ℓ : KLaunch} {sym : String} {dyn : ℕ}

private theorem no_global (sig : Signature d sym dyn) (c t w n : ℕ) :
    (d.vars dyn).locate c t .global w n = none := by
  unfold Vars.locate
  rw [sig.globals]
  rfl

theorem rank_zero (K : Clusters) (h : K.shape = (1,1,1)) (c : ℕ) : K.rank c = 0 := by
  simp [Clusters.rank, Clusters.place, h, linearIndex, Nat.mod_one]

private theorem checked (g b : ℕ) (hg : 0 < g) (hb : 0 < b) :
    (Lachesis.PTX.checkLaunchDirectives [] ⟨(g,1,1), (b,1,1), some (1,1,1)⟩).toOption =
      some (1,1,1) := by
  simp [Lachesis.PTX.checkLaunchDirectives, hg.ne', hb.ne', Lachesis.PTX.vol]
  rw [Nat.mod_one]
  rfl

theorem heap_large {I O : ℕ} {cfg : PtxLaunchConfig} {params : List UInt64}
    {ins : Fin I → ByteArray} {coins : ByteArray} {sizes : Fin O → ℕ} {ia : Fin I → ℕ}
    {oa : Fin O → ℕ} {sc : ℕ} {L : PtxHeapLayout I O} {scratch : ℕ → Option (Fin 256)}
    {outs : Fin O → ℕ → Option (Fin 256)} {A : Alloc} {n : ℕ}
    (ok : AdmissiblePtxLayout params.length (fun i => (ins i).size) ia sizes oa sc coins.size [] L)
    (hA : A ∈ (abiLaunch cfg params ins coins sizes sc L scratch outs).allocs)
    (hlo : A.base ≤ n) (hhi : n < A.base + A.size) : ptxHeapBase ≤ n := by
  simp only [abiLaunch, List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_ofFn,List.mem_filterMap] at hA
  rcases hA with (((rfl|rfl|rfl|rfl|rfl|rfl)|⟨j,rfl⟩)|⟨i,_,hi⟩)
  · exact ok.params_bounds.1.trans hlo
  · exact ok.inDesc_bounds.1.trans hlo
  · exact ok.outDesc_bounds.1.trans hlo
  · exact ok.scratch_bounds.1.trans hlo
  · rcases ok.coins_bounds.1 with h | h
    · dsimp only at hlo hhi; omega
    · exact h.trans hlo
  · exact ok.status_bounds.1.trans hlo
  · exact (ok.out_bounds j).1.trans hlo
  · split_ifs at hi
    injection hi with he
    subst A
    exact (ok.in_bounds i).1.trans hlo

theorem admits {I O : ℕ} {grid threads sm : UInt32} {coop : Bool}
    (sig : Signature d sym sm.toNat)
    (hg : 0 < grid.toNat) (hmax : grid.toNat < 2^31)
    (hb : 0 < threads.toNat) (hbmax : threads.toNat ≤ 1024)
    (params : List UInt64) (ins : Fin I → ByteArray) (coins : ByteArray)
    (sizes : Fin O → ℕ) (ia : Fin I → ℕ) (oa : Fin O → ℕ)
    (sc : ℕ) (L : PtxHeapLayout I O)
    (ok : AdmissiblePtxLayout params.length (fun i => (ins i).size) ia sizes oa sc coins.size [] L)
    (scratch : ℕ → Option (Fin 256)) (outs : Fin O → ℕ → Option (Fin 256)) :
    (abiLaunch (launch grid threads sm coop) params ins coins sizes sc L scratch outs).Admits d := by
  let core := {d with V := abiV1Vars sym, ext := none}
  have ps : core.params = (abiV1Vars sym).vars := by rfl
  have hp : core.params.length = 6 ∧ ∀ v ∈ core.params, v.size = 8 := by
    rw [ps]
    simp [abiV1Vars,abiV1Param]
  have hv : ∀ v ∈ core.V.vars, v.space = .param := by
    simp [core,abiV1Vars,abiV1Param]
  obtain ⟨_,_,hlen,hargs,hbound,hdj,_,_,_,_,_⟩ :=
    abiLaunch_admits core hp hv rfl sig.dirs sig.peers params ins coins sizes ia oa sc L ok scratch outs
  have eq : core.params = d.params := ps.trans sig.params.symm
  rw [eq] at hlen hargs
  refine ⟨⟨hmax,by simp [abiLaunch,launch],by simp [abiLaunch,launch]⟩, ⟨hbmax,by simp [abiLaunch,launch],by simp [abiLaunch,launch]⟩,
    hlen,hargs,hbound,hdj,?_,.nil,by simp [abiLaunch],?_,?_⟩
  · intro A hA c t n hlo hhi
    have large := heap_large ok hA hlo hhi
    rw [Vars.locateIn_generic]
    change (if sharedGeneric ≤ n ∧ n - sharedGeneric < 1 * Lachesis.PTX.ctaSharedWindow then _
      else if localGeneric ≤ n ∧ n - localGeneric < slotSpace then _ else _) = _
    unfold ptxHeapBase at large
    unfold sharedGeneric localGeneric slotSpace Lachesis.PTX.ctaSharedWindow
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact no_global sig _ _ _ _
  · rw [sig.dirs]
    exact checked _ _ hg hb
  · rw [sig.peers]
    rfl

/-- A contiguous access is determined by the aligned base and the locations
of its individual bytes. This lemma also applies to shared and param space. -/
theorem elems {e : Env Reg Loc} {sp : Win} {w addr : ℕ} {f : ℕ → Loc}
    (base : e.locate sp w addr = some (f 0))
    (all : ∀ j < w, e.locate sp 1 (addr+j) = some (f j)) :
    e.elems sp w 1 addr = some [(List.range w).map f] := by
  have gen (l : List ℕ) (h : ∀ j ∈ l, j < w) :
      (l.mapM fun j => e.locate sp 1 (addr+j)) = some (l.map f) := by
    induction l with
    | nil => rfl
    | cons j js ih =>
      simp [List.mapM_cons, all _ (h j List.mem_cons_self),
        ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]
  simp [Env.elems,base,gen _ (fun j hj => List.mem_range.mp hj)]

theorem globalOfNoGlobals {w o k : ℕ} {A : Alloc}
    (empty : (d.vars ℓ.dyn).vars.filter (·.space == .global) = []) (adm : ℓ.Admits d) (c t : ℕ)
    (ha : ℓ.allocs[k]? = some A)
    (hw : 0 < w) (hb : (A.base+o) % w = 0) (hi : o+w ≤ A.size) :
    (ℓ.env d c t).elems (.sp .global) w 1 (A.base+o) =
      some [(List.range w).map fun j => .heap k (o+j)] := by
  have loc (j al : ℕ) (hj : j < w) (h : (A.base+o+j) % al = 0) :
      (ℓ.env d c t).locate (.sp .global) al (A.base+o+j) = some (.heap k (o+j)) := by
    have no : (d.vars ℓ.dyn).locateIn ℓ.clusters c t (.sp .global) al (A.base+o+j) = none :=
      by
        change (d.vars ℓ.dyn).locate c t .global _ _ = _
        unfold Vars.locate
        rw [empty]
        rfl
    change ℓ.locate d c t (.sp .global) al (A.base+o+j) = _
    rw [KLaunch.locate, no]
    have got := allocLoc_at adm ha h (by omega) (by omega)
    rw [show A.base+o+j-A.base = o+j by omega] at got
    exact got
  exact elems (loc 0 w hw hb) (fun j hj => loc j _ hj (Nat.mod_one _))

theorem global {w o k : ℕ} {A : Alloc}
    (sig : Signature d sym ℓ.dyn) (adm : ℓ.Admits d) (c t : ℕ)
    (ha : ℓ.allocs[k]? = some A)
    (hw : 0 < w) (hb : (A.base+o) % w = 0) (hi : o+w ≤ A.size) :
    (ℓ.env d c t).elems (.sp .global) w 1 (A.base+o) =
      some [(List.range w).map fun j => .heap k (o+j)] :=
  globalOfNoGlobals sig.globals adm c t ha hw hb hi

theorem param (sig : Signature d sym ℓ.dyn) (c t : ℕ) (j : Fin 6) :
    (ℓ.env d c t).elems (.sp .param) 8 1 ((j.val+1)*262144) =
      some [(List.range 8).map fun b => .byte (abiV1Param sym j).name none b] := by
  have he : (ℓ.env d c t).locate (.sp .param) = (abiV1Vars sym).locate c t .param := by
    funext al a
    change (d.vars ℓ.dyn).locate c t .param al a = _
    unfold Vars.locate
    rw [sig.fixed]
    rfl
  apply elems
  · rw [he]
    fin_cases j <;> norm_num [Vars.locate,abiV1Vars,abiV1Param,List.findSome?_cons]
  · intro k hk
    rw [he]
    fin_cases j <;> norm_num [Vars.locate,abiV1Vars,abiV1Param,List.findSome?_cons]
    all_goals repeat' first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]

def sharedLoc (name : String) (c i : ℕ) : Loc := .byte name (some (c,none)) i

theorem shared {name : String} {size base align w i : ℕ}
    (one : (d.vars ℓ.dyn).vars.filter (·.space == .shared) = [⟨name,.shared,base,size,align,[]⟩])
    (shape : ℓ.cluster = (1,1,1)) (c t : ℕ)
    (hwin : base + size ≤ 2^24) (hw : 0 < w)
    (hal : align % w = 0) (hi : i % w = 0) (hb : i+w ≤ size) :
    (ℓ.env d c t).elems (.sp .shared) w 1 (base+i) =
      some [(List.range w).map fun j => sharedLoc name c (i+j)] := by
  have loc (j al : ℕ) (hj : j < w) (ha : align % al = 0) (hd : (i+j) % al = 0) :
      (ℓ.env d c t).locate (.sp .shared) al (base+i+j) = some (sharedLoc name c (i+j)) := by
    change (d.vars ℓ.dyn).locateIn ℓ.clusters c t (.sp .shared) _ _ = _
    have small : base+i+j < Lachesis.PTX.ctaSharedWindow := by
      unfold Lachesis.PTX.ctaSharedWindow; omega
    simp only [Vars.locateIn, rank_zero ℓ.clusters shape c, Nat.div_eq_of_lt small,
      Nat.mod_eq_of_lt small,↓reduceIte,Vars.locate,one,List.findSome?_cons]
    simp [show base + i + j < base + size by omega, show base ≤ base+i+j by omega, ha,
      show base + i + j - base = i+j by omega, hd,sharedLoc]
  exact elems (loc 0 w hw hal hi) (fun j hj => loc j 1 hj (Nat.mod_one _) (Nat.mod_one _))

end PtxSym.Block
