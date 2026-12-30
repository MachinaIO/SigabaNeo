import SigabaNeoStd.GPU.PTX.Block.Layout

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! Numeric memory facts for an ABI-v1 launch. They quantify over the
actual input descriptors, placement, initial outputs, and every lane. -/

set_option maxHeartbeats 1600000

def ro (o : ℕ) : Loc → Prop
  | .heap k _ => isWritableAllocIdx o k = false
  | .byte _ none _ => True
  | _ => False

def bytes (k off count : ℕ) (l : Loc) : Prop :=
  ∃ j < count, l = .heap k (off+j)

def stat := bytes 5 0 4

abbrev u := UInt64.ofNat

def addPtr (a b : ℕ) := u a + u b

structure View {I O : ℕ} (e : Env Reg Loc) (m : Mem) (L : PtxHeapLayout I O)
    (params : List UInt64) (ins : Fin I → ByteArray) (sizes : Fin O → ℕ) : Prop where
  p0 : Load e (ro O) m (.sp .param) 8 262144 (u L.paramsAddr).toNat
  p1 : Load e (ro O) m (.sp .param) 8 524288 (u L.inViewsDescAddr).toNat
  p2 : Load e (ro O) m (.sp .param) 8 786432 (u L.outViewsDescAddr).toNat
  p5 : Load e (ro O) m (.sp .param) 8 1572864 (u L.statusAddr).toNat
  scalar : ∀ j (h : j < params.length), Load e (ro O) m (.sp .global) 8
    (off (u L.paramsAddr) (8*j)).toNat (params[j]'h).toNat
  scalar32 : ∀ j (h : j < params.length), Load e (ro O) m (.sp .global) 4
    (off (u L.paramsAddr) (8*j)).toNat (low32 (params[j]'h)).toNat
  input : ∀ i : Fin I, Load e (ro O) m (.sp .global) 8
    (off (u L.inViewsDescAddr) (16*i.val)).toNat (u (L.inAddrs i)).toNat
  output : ∀ i : Fin O, Load e (ro O) m (.sp .global) 8
    (off (u L.outViewsDescAddr) (16*i.val)).toNat (u (L.outAddrs i)).toNat
  readAligned : ∀ (i : Fin I) (w o : ℕ), (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) → o % w = 0 → o + w ≤ (ins i).size →
    ∀ v : ℕ, v < 2^(8*w) →
    (∀ j < w, ((ins i).data.getD (o+j) 0).toNat = bits v (8*j) 8) →
    Load e (ro O) m (.sp .global) w (addPtr (L.inAddrs i) o).toNat v
  write : ∀ (i : Fin O) (w o : ℕ), (w = 4 ∨ w = 8) → o % w = 0 → o+w ≤ sizes i →
    e.elems (.sp .global) w 1 (addPtr (L.outAddrs i) o).toNat =
      some [(List.range w).map fun b => .heap (6+i.val) (o+b)]
  status : e.elems (.sp .global) 4 1 (u L.statusAddr).toNat =
      some [(List.range 4).map fun b => .heap 5 (0+b)]

variable {I O : ℕ} {d : KDecoded} {name : String} {cfg : PtxLaunchConfig}

theorem View.read {e : Env Reg Loc} {m : Mem} {L : PtxHeapLayout I O}
    {params : List UInt64} {ins : Fin I → ByteArray} {sizes : Fin O → ℕ}
    (v : View e m L params ins sizes) (i : Fin I) (w o : ℕ) (hw : w = 4 ∨ w = 8) :
    o % w = 0 → o + w ≤ (ins i).size → ∀ x : ℕ, x < 2^(8*w) →
    (∀ j < w, ((ins i).data.getD (o+j) 0).toNat = bits x (8*j) 8) →
    Load e (ro O) m (.sp .global) w (addPtr (L.inAddrs i) o).toNat x :=
  v.readAligned i w o (.inr (.inr hw))

private theorem add_toNat {a b : ℕ} (h : a+b < 2^64) : (u a + u b).toNat = a+b := by
  rw [← UInt64.ofNat_add,toNat_ofNat_lt h]

theorem view (sig : Signature d name cfg.sharedBytes.toNat)
    (params : List UInt64) (ins : Fin I → ByteArray) (coins : ByteArray)
    (sizes : Fin O → ℕ) (sc : ℕ) (L : PtxHeapLayout I O)
    (ok : AdmissiblePtxLayout params.length (fun i => (ins i).size) (fun _ => 8)
      sizes (fun _ => 8) sc coins.size [] L)
    (scratch : ℕ → Option (Fin 256)) (outs : Fin O → ℕ → Option (Fin 256))
    (adm : (abiLaunch cfg params ins coins sizes sc L scratch outs).Admits d)
    (c t : ℕ) :
    let ℓ := abiLaunch cfg params ins coins sizes sc L scratch outs
    View (ℓ.env d c t) (ℓ.init d) L params ins sizes := by
  intro ℓ
  obtain ⟨⟨A0,hA0,b0,s0,v0⟩,⟨A1,hA1,b1,s1,v1⟩,⟨A2,hA2,b2,s2,v2⟩,_,
    ⟨A5,hA5,b5,s5,_⟩,out⟩ :=
    abiLaunch_alloc_fixed (d := d) params ins coins sizes sc L scratch outs
  have hd := sig.distinct
  simp only [abiV1Vars,List.map_cons,List.map_nil,List.nodup_cons,
    List.mem_cons,List.not_mem_nil,or_false,not_or] at hd
  obtain ⟨⟨h01,h02,_,h04,h05⟩,⟨h12,_,h14,h15⟩,⟨_,h24,h25⟩,⟨h34,h35⟩,h45,_⟩ := hd
  obtain ⟨a0,a1,a2,_,a5⟩ := prog_init_params_six (d := d) (ℓ := ℓ)
    (n0 := (abiV1Param name 0).name) (n1 := (abiV1Param name 1).name)
    (n2 := (abiV1Param name 2).name) (n3 := (abiV1Param name 3).name)
    (n4 := (abiV1Param name 4).name) (n5 := (abiV1Param name 5).name)
    (a0 := L.paramsAddr) (a1 := L.inViewsDescAddr) (a2 := L.outViewsDescAddr)
    (a3 := L.scratchAddr) (a4 := L.coinsAddr) (a5 := L.statusAddr)
    (by rw [sig.params]; rfl) rfl h01 h02 h12 h05 h15 h25 h35 h45 h04 h14 h24 h34
  obtain ⟨_,h0,h0a⟩ := ok.params_bounds
  obtain ⟨_,h1,h1a⟩ := ok.inDesc_bounds
  obtain ⟨_,h2,h2a⟩ := ok.outDesc_bounds
  obtain ⟨_,h5,h5a⟩ := ok.status_bounds
  have get := param (d := d) (ℓ := ℓ) sig c t
  have heap {w o k : ℕ} {A : Alloc} (ha : ℓ.allocs[k]? = some A)
      (hw : 0 < w) (hb : (A.base+o) % w = 0) (hi : o+w ≤ A.size) :=
    global (d := d) (ℓ := ℓ) sig adm c t ha hw hb hi
  constructor
  · rw [toNat_ofNat_lt (by omega)]
    exact Load.of_map (get 0) (fun _ _ => trivial) (by norm_num;omega) (fun j _ => a0 j)
  · rw [toNat_ofNat_lt (by omega)]
    exact Load.of_map (get 1) (fun _ _ => trivial) (by norm_num;omega) (fun j _ => a1 j)
  · rw [toNat_ofNat_lt (by omega)]
    exact Load.of_map (get 2) (fun _ _ => trivial) (by norm_num;omega) (fun j _ => a2 j)
  · rw [toNat_ofNat_lt (by omega)]
    exact Load.of_map (get 5) (fun _ _ => trivial) (by norm_num;omega) (fun j _ => a5 j)
  · intro i hi
    rw [off_eq,add_toNat (by omega),← b0]
    exact Load.of_map (heap hA0 (by decide) (by omega) (by omega))
      (fun _ _ => rfl) (params[i].toNat_lt) (v0 _ hi)
  · intro i hi
    rw [off_eq,add_toNat (by omega),← b0, low32_toNat]
    refine Load.of_map (heap hA0 (by decide) (by omega) (by omega))
      (fun _ _ => rfl) (Nat.mod_lt _ (by decide)) ?_
    intro j hj
    refine (v0 i hi j (by omega)).trans (congrArg Val.num ?_)
    interval_cases j <;> norm_num [bits] <;> omega
  · intro i
    have := i.isLt
    have hi := (ok.in_bounds i).2.1
    rw [off_eq,add_toNat (by omega),← b1,toNat_ofNat_lt (by omega)]
    exact Load.of_map (heap hA1 (by decide) (by omega) (by omega))
      (fun _ _ => rfl) (by norm_num;omega) (v1 i)
  · intro i
    have := i.isLt
    have hi := (ok.out_bounds i).2.1
    rw [off_eq,add_toNat (by omega),← b2,toNat_ofNat_lt (by omega)]
    exact Load.of_map (heap hA2 (by decide) (by omega) (by omega))
      (fun _ _ => rfl) (by norm_num;omega) (v2 i)
  · intro i w o hw ho hb v hv val
    obtain ⟨A,hA,base,sz,bytes⟩ := abiLaunch_alloc_in (d := d) params ins coins sizes
      (fun _ => 8) (fun _ => 8) sc L ok scratch outs i
    obtain ⟨_,bound,align⟩ := ok.in_bounds i
    unfold addPtr
    rw [add_toNat (by omega),← base]
    refine Load.of_map (heap hA (by omega) (by rcases hw with rfl|rfl|rfl|rfl <;> omega) (by omega))
      (fun _ _ => ?_) hv ?_
    · simp [ro,isWritableAllocIdx]; omega
    · intro j hj
      have hj' : o+j < (ins i).data.size := by change o+j < (ins i).size; omega
      exact (bytes _ hj').trans (congrArg Val.num (by
        have eq := val j hj
        unfold Array.getD at eq
        rw [dite_eq_left hj'] at eq
        exact eq))
  · intro i w o hw ho hb
    obtain ⟨A,hA,base,sz⟩ := out i
    obtain ⟨_,bound,align⟩ := ok.out_bounds i
    unfold addPtr
    rw [add_toNat (by omega),← base]
    exact heap hA (by omega) (by rcases hw with rfl|rfl <;> omega) (by omega)
  · rw [toNat_ofNat_lt (by omega),← b5]
    exact heap (o := 0) hA5 (by decide) (by omega) (by omega)

end PtxSym.Block
