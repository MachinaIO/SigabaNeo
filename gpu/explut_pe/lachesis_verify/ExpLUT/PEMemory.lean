import ExpLUT.PEGrid
import ExpLUT.DecodeMemory

/-! Output arrays of the dense PE schedule in explut_pe_core.cuh.
    The byte spans describe source-level destinations. Connecting a particular
    compiled body to this layout requires an address refinement for that body. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def Shape.dense (p : Shape) :=
  ((p.limbs = 4 ∧ p.rows = 24) ∨ (p.limbs = 7 ∧ p.rows = 126)) ∧
  (p.steps = 1 ∨ p.steps = 2)

private def countOK : Action → Bool
  | .grid _ n => decide (0 < n ∧ n+31 < 2^31)
  | _ => true

theorem graph_counts (p : Shape) (s : Stage) (profile : p.dense)
    {op : Work} {n : Nat} (mem : Action.grid op n ∈ graph p s) :
    0 < n ∧ n+31 < 2^31 := by
  have all : (graph p s).all countOK = true := by
    rcases p with ⟨l,r,t⟩
    change ((l = 4 ∧ r = 24) ∨ (l = 7 ∧ r = 126)) ∧ (t = 1 ∨ t = 2) at profile
    rcases profile with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,rfl|rfl⟩ <;> cases s <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp all _ mem)

theorem graph_pe_grid [DecidableEq (Instr Reg)] (p : Shape) (s : Stage) (profile : p.dense)
    (d : KDecoded) (l : KLaunch) (g : PEGrid) (arg : Nat → Nat)
    {op : Work} (mem : Action.grid op (arg 524288) ∈ graph p s)
    (parsed : PEGrid.extract d.body = some g) (checked : checkPEGrid d = true)
    (block : l.block = (32,1,1)) (grid : l.grid = ((arg 524288+31)/32,1,1))
    (i : Nat) (hi : i < l.grid.1*l.block.1)
    (back : ∀ cmd ∈ g.prep, cmd.backed (l.env d (i/32) (i%32)) arg) :
    let e := l.env d (i/32) (i%32)
    ∃ t, Run e e.start (g.prep.map (PEPrep.record e arg)) t ∧
      Path e (g.cut i (arg 524288)) t [] :=
  pe_grid_launch d l g arg parsed checked block grid (graph_counts p s profile mem).2 i hi back

structure PEArray where
  base : Nat
  stride : Nat
  width : Nat
  count : Nat

def denseArray (a w n : Nat) : PEArray := ⟨a,w,w,n⟩

/-- The bases are those of the named destination fields in declaration
    order within each job. For key generation the base is input[0].target,
    and the stride includes the rest of the sampler input. -/
def peArrays (p : Shape) (base : Nat → Nat) (n : Nat) (op : Work) : List PEArray :=
  let l := p.limbs
  let m := p.rows
  let t := 3*l
  let j := 2*t
  let a := m+t
  let poly := 256*l
  match op with
  | .enc => [denseArray (base 0) poly a, denseArray (base 1) poly 1] ++
      (List.range 6).map fun k => denseArray (base (2+k)) poly j
  | .factor => [denseArray (base 0) (48*m*t) 16, denseArray (base 1) (48*m*m) 16,
      denseArray (base 2) 1 16]
  | .keyGen => [⟨base 0,8*(l+(a+1)*l*16+m*t*16)+72,128*l,4⟩]
  | .sample => [denseArray (base 0) (128*(2*a+t+l)) 4, denseArray (base 1) 1 4,
      denseArray (base 2) (poly*a) 4]
  | .decode => [denseArray (base 0) poly 1,denseArray (base 1) 1 1]
  | .autProbe .. => []
  | .setup | .companion | .switch .. | .digits .. | .mul .. | .product ..
  | .helper .. | .lut .. | .dec => [denseArray (base 0) poly n]

/-- Check the multidimensional indices used for scratch.digits and
    scratch.partial before treating the buffers as flat. -/
theorem pe_scratch_slots (i j t : Nat) :
    i/j*j+i%j = i ∧ (i/(j*t)*j+i/t%j)*t+i%t = i := by
  have h (x y : Nat) : x/y*y+x%y = x := by rw [Nat.mul_comm,Nat.div_add_mod]
  refine ⟨h _ _,?_⟩
  rw [Nat.mul_comm j t, ← Nat.div_div_eq_div_mul,h,h]

def PEArray.limit (a : PEArray) := a.base + a.count*a.stride

def PEArray.owns (a : PEArray) (i x : Nat) :=
  i < a.count ∧ a.base+i*a.stride ≤ x ∧ x < a.base+i*a.stride+a.width

structure PEAllocation (r : Arena) (out : List PEArray) : Prop where
  room : ∀ a ∈ out, r.base ≤ a.base ∧ a.limit ≤ r.base+r.size ∧ a.width ≤ a.stride
  separate : ∀ a ∈ out, ∀ b ∈ out, a ≠ b → a.limit ≤ b.base ∨ b.limit ≤ a.base

def peOwn (out : List PEArray) (n i x : Nat) :=
  i < n ∧ ∃ a ∈ out, a.owns i x

/-- An input can be shared outside the mutable slices, or read in place. -/
def peRead (out : List PEArray) (n i x : Nat) :=
  i < n ∧ (peOwn out n i x ∨ ∀ j, ¬peOwn out n j x)

private theorem ends {r : Arena} {out : List PEArray} (alloc : PEAllocation r out)
    {a : PEArray} (ha : a ∈ out) {i x : Nat} (own : a.owns i x) :
    a.base ≤ x ∧ x < a.limit ∧ r.base ≤ x ∧ x < r.base+r.size := by
  obtain ⟨lower,upper,w⟩ := alloc.room a ha
  obtain ⟨count,lo,hi⟩ := own
  have := Nat.mul_le_mul_right a.stride count
  rw [Nat.succ_mul] at this
  unfold PEArray.limit at *
  omega

private theorem distinct {r : Arena} {out : List PEArray} (alloc : PEAllocation r out)
    {n i j x : Nat} (hi : peOwn out n i x) (hj : peOwn out n j x) : i = j := by
  obtain ⟨_,a,ha,ai⟩ := hi
  obtain ⟨_,b,hb,bj⟩ := hj
  have := ends alloc ha ai
  have := ends alloc hb bj
  by_cases h : a = b
  · subst b
    have w := (alloc.room a ha).2.2
    unfold PEArray.owns at *
    rcases lt_trichotomy i j with lt|eq|gt
    · have := Nat.mul_le_mul_right a.stride lt
      rw [Nat.succ_mul] at this
      omega
    · exact eq
    have := Nat.mul_le_mul_right a.stride gt
    rw [Nat.succ_mul] at this
    omega
  have := alloc.separate _ ha _ hb h
  omega

theorem pe_disjoint {r : Arena} {p : Shape} {base : Nat → Nat} {op : Work} {n : Nat}
    (alloc : PEAllocation r (peArrays p base n op)) {i j x : Nat}
    (ne : i ≠ j)
    (w : peOwn (peArrays p base n op) n i x) :
    r.base ≤ x ∧ x < r.base+r.size ∧
    ¬peOwn (peArrays p base n op) n j x ∧ ¬peRead (peArrays p base n op) n j x := by
  have own := w
  obtain ⟨_,a,ha,ai⟩ := w
  have deny := fun h => ne (distinct (j := j) alloc own h)
  exact ⟨(ends alloc ha ai).2.2.1,(ends alloc ha ai).2.2.2,deny,
    fun h => h.2.elim deny (fun hs => hs _ own)⟩

/-- Commit one lane's final bytes. The image may depend on the launch
    snapshot, including prior in-place values of the same lane. -/
noncomputable def peCommit (out : List PEArray) (n : Nat) (image : Nat → ByteMemory)
    (m : ByteMemory) (i : Nat) : ByteMemory := by
  classical
  exact fun x => if peOwn out n i x then image i x else m x

theorem pe_wait {r : Arena} {out : List PEArray} (alloc : PEAllocation r out)
    (n : Nat) (image : Nat → ByteMemory) (m : ByteMemory) {order : List Nat}
    (perm : order.Perm (List.range ((n+31)/32*32))) (x : Nat) :
    let u := order.foldl (peCommit out n image) m
    (∀ i, peOwn out n i x → u x = image i x) ∧
    ((∀ i, ¬peOwn out n i x) → u x = m x) := by
  have frame (is : List Nat) (v : ByteMemory) (h : ∀ j ∈ is, ¬peOwn out n j x) :
      is.foldl (peCommit out n image) v x = v x := by
    induction is generalizing v with
    | nil => rfl
    | cons j js ih =>
      rw [List.foldl_cons,ih _ (fun k hk => h _ (.tail _ hk))]
      simp [peCommit,h j (.head _)]
  refine ⟨fun i hi => ?_,fun h => frame _ _ fun j _ => h j⟩
  have mem : i ∈ order := perm.mem_iff.mpr (List.mem_range.mpr (by have := hi.1; omega))
  have nd : order.Nodup := perm.nodup_iff.mpr List.nodup_range
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem mem
  have absent := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  rw [List.foldl_append,List.foldl_cons,frame post _ (fun j hj h => absent (distinct alloc hi h ▸ hj))]
  simp [peCommit,hi]

theorem pe_pending {r : Arena} {out : List PEArray} (alloc : PEAllocation r out)
    (n : Nat) (image : Nat → ByteMemory) (m : ByteMemory) {order : List Nat}
    {i x : Nat} (pending : i ∉ order) (input : peRead out n i x) :
    order.foldl (peCommit out n image) m x = m x := by
  induction order generalizing m with
  | nil => rfl
  | cons j order ih =>
    have deny : ¬peOwn out n j x := by
      intro hj
      exact input.2.elim (fun hi => pending (by simp [distinct alloc hi hj]))
        (fun ro => ro _ hj)
    rw [List.foldl_cons,ih _ (fun h => pending (.tail _ h))]
    simp [peCommit,deny]

/-- A full padded peDec launch publishes the same four rows consumed by
    decode_small_memory or decode_noisy_memory. Producers need only supply
    their own final words. The wait tolerates every lane order. -/
theorem pe_dec_wait {r : Arena} {p : PhaseInput} {shape : Shape} {n : Nat}
    (size : n = 16*shape.limbs) (positive : 0 < n)
    (space : r.Buffer p.res (10*n+1))
    (image : Nat → ByteMemory) (m : ByteMemory)
    (rows : ∀ j < 8*n, HoldsWord (image (j/(2*n))) (p.res+8*j) (rowImage p n j))
    {order : List Nat} (perm : order.Perm (List.range 32)) :
    let out := peArrays shape (fun _ => p.res) 4 .dec
    order.foldl (peCommit out 4 image) m = publishRows m p n (List.range (8*n)) := by
  let a := denseArray p.res (16*n) 4
  have defn : peArrays shape (fun _ => p.res) 4 .dec = [a] := by
    simp [peArrays,a,show 256*shape.limbs = 16*n by omega]
  dsimp only
  rw [defn]
  have alloc : PEAllocation r [a] := by
    constructor
    · intro b hb
      rw [List.mem_singleton.mp hb]
      simp only [a,denseArray,PEArray.limit]
      obtain ⟨_,lo,hi⟩ := space
      omega
    · simp
  have fit (j : Nat) (hj : j < 8*n) := (rows j hj).1
  obtain ⟨v,frame⟩ := publishWords_array (List.Perm.refl (List.range (8*n))) m p.res _ fit
  funext x
  have wait := pe_wait alloc 4 image m perm x
  by_cases h : p.res ≤ x ∧ x < p.res+8*(8*n)
  · let j := (x-p.res)/8
    let k := (x-p.res)%8
    have hj : j < 8*n := by unfold j; omega
    have hk : k < 8 := Nat.mod_lt _ (by decide)
    have eq : x = p.res+8*j+k := by unfold j k; omega
    have own : peOwn [a] 4 (j/(2*n)) x := by
      have bound : j/(2*n) < 4 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have le := Nat.div_mul_le_self j (2*n)
      have gt : j < (j/(2*n)+1)*(2*n) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
      have e : j/(2*n)*(16*n) = 8*(j/(2*n)*(2*n)) := by ring
      refine ⟨bound,a,.head _,bound,?_⟩
      simp only [a,denseArray,e]
      rw [Nat.succ_mul] at gt
      omega
    exact (wait.1 _ own).trans (by
      rw [eq]
      exact ((rows j hj).2 k hk).trans ((v j hj).2 k hk).symm)
  have outside : ∀ i, ¬peOwn [a] 4 i x := by
    rintro i ⟨_,b,hb,bi⟩
    have bounds := ends alloc hb bi
    rw [List.mem_singleton.mp hb] at bounds
    simp only [a,denseArray,PEArray.limit] at bounds
    omega
  exact (wait.2 outside).trans (frame x (by omega)).symm

#print axioms pe_pending
#print axioms pe_dec_wait
#print axioms graph_counts
#print axioms graph_pe_grid
#print axioms pe_scratch_slots
#print axioms pe_disjoint
#print axioms pe_wait

theorem pe_small_readback {r : Arena} {p : PhaseInput} {m : ByteMemory}
    {code : Code} {inv : Nat → Nat → Nat} {v : Nat → Nat} {table : Int → Nat}
    (t : DecodeTail) (h : DecodeData p 4 table inv v)
    (hc : p.Canonical 64) (nz : ∀ k, table k % B ≠ 0)
    (hb : code = phaseHead 4 1289 36864 74752 ++ t.body 793 795 5120)
    (exit : code[1289]? = some (none,.exit))
    (hv : t.checked 793 795 (tailMarks 4) = true) (hm : Formula.matchesDecision 4 t = true)
    (fit : p.fits) (buf : DecodeBuffers r p 64 36864 74752 m t table)
    (image : Nat → ByteMemory)
    (rows : ∀ j < 8*64, HoldsWord (image (j/(2*64))) (p.res+8*j) (rowImage p 64 j))
    {order : List Nat} (perm : order.Perm (List.range 32)) (steps : Nat) :
    let out := peArrays ⟨4,24,steps⟩ (fun _ => p.res) 4 .dec
    let u := order.foldl (peCommit out 4 image) m
    let bit := nearestHalfByte (towers p 4).prod
      (radixCRT h.valid v : ZMod (towers p 4).prod).valMinAbs.natAbs
    DecodeBlock r u p (decodeKernel 4 code)
      (decodeTrace p 4 36864 74752 5120 t table bit) (address p.res 5120) bit := by
  dsimp only
  rw [pe_dec_wait (shape := ⟨4,24,steps⟩) (n := 64) (p := p) rfl (by decide)
    buf.result image m rows perm, ← crtByte_nearest h]
  exact decode_small_memory t h hc nz hb exit hv hm fit buf (.refl _)

#print axioms pe_small_readback


theorem pe_noisy_readback {r : Arena} {p : PhaseInput} {m : ByteMemory}
    {code : Code} {inv : Nat → Nat → Nat} {v : Nat → Nat} {table : Int → Nat}
    (t : DecodeTail) (h : DecodeData p 7 table inv v)
    (hc : p.Canonical 112) (nz : ∀ k, table k % B ≠ 0)
    (hb : code = phaseHead 7 2652 263424 528640 ++ t.body 1373 8 8960)
    (exit : code[2652]? = some (none,.exit))
    (hv : t.checked 1373 8 (tailMarks 7) = true) (hm : Formula.matchesDecision 7 t = true)
    (fit : p.fits) (buf : DecodeBuffers r p 112 263424 528640 m t table)
    (image : Nat → ByteMemory)
    (rows : ∀ j < 8*112, HoldsWord (image (j/(2*112))) (p.res+8*j) (rowImage p 112 j))
    {order : List Nat} (perm : order.Perm (List.range 32)) (steps : Nat) :
    let out := peArrays ⟨7,126,steps⟩ (fun _ => p.res) 4 .dec
    let u := order.foldl (peCommit out 4 image) m
    let bit := nearestHalfByte (towers p 7).prod
      (radixCRT h.valid v : ZMod (towers p 7).prod).valMinAbs.natAbs
    DecodeBlock r u p (decodeKernel 7 code)
      (decodeTrace p 7 263424 528640 8960 t table bit) (address p.res 8960) bit := by
  dsimp only
  rw [pe_dec_wait (shape := ⟨7,126,steps⟩) (n := 112) (p := p) rfl (by decide)
    buf.result image m rows perm, ← crtByte_nearest h]
  exact decode_noisy_memory t h hc nz hb exit hv hm fit buf (.refl _)

#print axioms pe_noisy_readback
end ExpLUT
