import ExpLUT.Decision
import ExpLUT.Memory

namespace ExpLUT
open Lachesis Lachesis.Front Formula
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def decodeLayout (L : Nat) : Vars :=
  let name := if L = 4 then "_ZN6explut2pe7executeINS0_2PEILi4ELi24EE8peDecodeEEEvT_i"
              else "_ZN6explut2pe7executeINS0_2PEILi7ELi126EE8peDecodeEEEvT_i"
  ⟨[⟨name ++ "_param_0", .param, 262144, 32, 8, []⟩,
    ⟨name ++ "_param_1", .param, 524288, 4, 4, []⟩]⟩

def decodeKernel (L : Nat) (code : Code) : KDecoded :=
  { body := code, sregs := [.ntid .x,.ctaid .x,.tid .x], V := decodeLayout L,
    ext := none, dirs := [], peers := false, paired := false, warned := {} }

def PhaseInput.packed (p : PhaseInput) := p.ring + B*(p.pk + B*(p.ct + B*p.res))
def PhaseInput.fits (p : PhaseInput) := p.ring < B ∧ p.pk < B ∧ p.ct < B ∧ p.res < B
def PhaseInput.args (p : PhaseInput) := decodeArgs p.res p.ct p.pk p.ring

def decodeLaunch (r : Arena) (m : ByteMemory) (p : PhaseInput) : KLaunch :=
  { scalarLaunch r m [p.packed,1] with block := (32,1,1) }

variable {r : Arena} {m : ByteMemory} {p : PhaseInput} {L : Nat} {code : Code}

private theorem admittedDecode (r : Arena) (m : ByteMemory) (L : Nat) (code : Code)
    (fit : p.fits) : (decodeLaunch r m p).Admits (decodeKernel L code) := by
  refine ⟨by simp [decodeLaunch,scalarLaunch], by simp [decodeLaunch,scalarLaunch], rfl,
    ?_, ?_, ?_, ?_, .nil, ?_, rfl, rfl⟩
  · intro v x h
    simp [decodeKernel,KDecoded.params,decodeLayout,decodeLaunch,scalarLaunch] at h
    rcases h with h|h <;> obtain ⟨rfl,rfl⟩ := h
    · change p.packed < 256^32
      unfold PhaseInput.packed
      unfold PhaseInput.fits at fit
      unfold B at *
      omega
    · change 1 < 256^4; decide
  · intro v h
    rw [List.mem_singleton.mp h]
    exact r.limit
  · intro i j v w hi hj hne
    have hi' : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
    have hj' : j < 1 := (List.getElem?_eq_some_iff.mp hj).1
    omega
  · intro _ _ c t n _ _
    rw [Vars.locateIn_generic]
    split_ifs <;> rfl
  · intro _ h
    exact False.elim (List.not_mem_nil h)

/-- Publication in instruction order, with no changes to the heap on reads. -/
def decodeStore (m : ByteMemory) : Access → ByteMemory
  | .write a v => storeWord m a v
  | .write8 a v => fun x => if x = a then some (byteOf v 0) else m x
  | _ => m

/-- Numeric obligations on the byte arena alone. All loads see the effects
    of previous stores by the same thread. -/
def DecodeAt (r : Arena) (p : PhaseInput) (m : ByteMemory) : Access → Prop
  | .read (.sp .global) 8 a v => r.Buffer a 1 ∧ HoldsWord m a v
  | .read (.sp .param) k a v => Access.read (.sp .param) k a v ∈ p.args
  | .write a _ => r.Buffer a 1
  | .write8 a _ => r.base ≤ a ∧ a < r.base+r.size
  | _ => False

def DecodeResident (r : Arena) (p : PhaseInput) (m : ByteMemory) (tr : List Access) :=
  ∀ pre x post, tr = pre ++ x :: post → DecodeAt r p (pre.foldl decodeStore m) x

/-- Resolved bytes for each access. Stores must address the arena, reads
    must match initializers of the corresponding pre-instruction snapshot. -/
def DecodeResolved (r : Arena) (m : ByteMemory) (p : PhaseInput) (d : KDecoded)
    (i : Nat) (u : ByteMemory) (x : Access) :=
  let e := (decodeLaunch r m p).env d 0 i
  match x with
  | .read sp k a v =>
    v < 2^(8*k) ∧ ∃ ls, e.elems sp k 1 a = some [ls] ∧
      ls.map ((decodeLaunch r u p).init d) = (List.range k).map (fun j => Val.num (byteOf v j).val) ∧
      (sp = Win.sp .param → ∀ z ∈ ls, ∃ s b, z = Loc.byte s none b)
  | .write a _ => e.elems (.sp .global) 8 1 a = some [heapWord r a]
  | .write8 a _ => e.elems (.sp .global) 1 1 a = some [[Loc.heap 0 (a-r.base)]]
  | _ => False

private theorem packedByte {k v : Nat} (h : p.packed / 2^(8*k) % B = v)
    (j : Nat) (hj : j < 8) : bits p.packed (8*(k+j)) 8 = (byteOf v j).val := by
  change p.packed / 2^(8*(k+j)) % 2^8 = v / 2^(8*j) % 2^8
  rw [Nat.mul_add,pow_add,← Nat.div_div_eq_div_mul,← h,
    ← Nat.mod_mul_right_div_self _ (2^(8*j)) (2^8),← Nat.mod_mul_right_div_self (_ % B) (2^(8*j)) (2^8)]
  rw [Nat.mod_mod_of_dvd _ (show 2^(8*j)*2^8 ∣ B by
    rw [← pow_add]
    exact pow_dvd_pow 2 (by omega : 8*j+8 ≤ 64))]

private theorem resolveParam (r : Arena) (m u : ByteMemory) (code : Code) (i : Nat)
    (hl : L = 4 ∨ L = 7) (fit : p.fits) {x : Access} (hx : x ∈ p.args) :
    DecodeResolved r m p (decodeKernel L code) i u x := by
  obtain ⟨hr,hp,hc,hs⟩ := fit
  have fix (k a : Nat) : ((decodeLaunch r m p).env (decodeKernel L code) 0 i).elems (.sp .param) k 1 a =
      ((scalarLaunch ⟨0,1,by decide⟩ (fun _ => none) []).env (decodeKernel L []) 0 0).elems (.sp .param) k 1 a := by
    unfold Env.elems
    rfl
  have slice (k v : Nat) (h : p.packed / 2^(8*k) % B = v) (name : String)
      (eq : name = (if L = 4 then "_ZN6explut2pe7executeINS0_2PEILi4ELi24EE8peDecodeEEEvT_i"
              else "_ZN6explut2pe7executeINS0_2PEILi7ELi126EE8peDecodeEEEvT_i") ++ "_param_0") :
      ((List.range 8).map fun j => Loc.byte name none (k+j)).map
        ((decodeLaunch r u p).init (decodeKernel L code)) =
        (List.range 8).map (fun j => Val.num (byteOf v j).val) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    subst name
    rcases hl with rfl|rfl <;> exact congrArg Val.num (packedByte h j (List.mem_range.mp hj))
  simp only [PhaseInput.args,decodeArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · let name := (if L = 4 then "_ZN6explut2pe7executeINS0_2PEILi4ELi24EE8peDecodeEEEvT_i"
              else "_ZN6explut2pe7executeINS0_2PEILi7ELi126EE8peDecodeEEEvT_i") ++ "_param_1"
    refine ⟨by decide,(List.range 4).map (Loc.byte name none),?_,?_,?_⟩
    · rw [fix]; unfold name; rcases hl with rfl|rfl <;> decide +kernel
    · rcases hl with rfl|rfl <;> rfl
    · intro _ z hz
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
      exact ⟨_,_,rfl⟩
  · have packed : p.packed / 2^(8*24) % B = p.res := by unfold PhaseInput.packed; unfold B at *; omega
    refine ⟨hs,_,?_,slice 24 _ packed _ rfl,?_⟩
    · rw [fix]; rcases hl with rfl|rfl <;> decide +kernel
    · intro _ z hz
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
      exact ⟨_,_,rfl⟩
  · have packed : p.packed / 2^(8*16) % B = p.ct := by unfold PhaseInput.packed; unfold B at *; omega
    refine ⟨hc,_,?_,slice 16 _ packed _ rfl,?_⟩
    · rw [fix]; rcases hl with rfl|rfl <;> decide +kernel
    · intro _ z hz
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
      exact ⟨_,_,rfl⟩
  · have packed : p.packed / 2^(8*8) % B = p.pk := by unfold PhaseInput.packed; unfold B at *; omega
    refine ⟨hp,_,?_,slice 8 _ packed _ rfl,?_⟩
    · rw [fix]; rcases hl with rfl|rfl <;> decide +kernel
    · intro _ z hz
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
      exact ⟨_,_,rfl⟩
  · have packed : p.packed / 2^(8*0) % B = p.ring := by unfold PhaseInput.packed; unfold B at *; omega
    refine ⟨hr,_,?_,slice 0 _ packed _ rfl,?_⟩
    · rw [fix]; rcases hl with rfl|rfl <;> decide +kernel
    · intro _ z hz
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
      exact ⟨_,_,rfl⟩

private theorem resolveAt {u : ByteMemory} {x : Access} (i : Nat)
    (hl : L = 4 ∨ L = 7) (fit : p.fits) (hx : DecodeAt r p u x) :
    DecodeResolved r m p (decodeKernel L code) i u x := by
  unfold DecodeAt at hx
  split at hx
  · rename_i a v
    obtain ⟨ha,hv⟩ := hx
    obtain ⟨_,ls,he,hb⟩ := arena_read [p.packed,1] ha hv
    rw [arena_elems _ _ ha] at he
    cases he
    refine ⟨hv.1,heapWord r a,?_,hb,by simp⟩
    have e := arena_elems m [p.packed,1] ha
    unfold Env.elems at e ⊢
    exact e
  · exact resolveParam r m u code i hl fit hx
  · have e := arena_elems m [p.packed,1] hx
    unfold DecodeResolved
    dsimp only
    unfold Env.elems at e ⊢
    exact e
  · rename_i a v
    let e := (decodeLaunch r m p).env (decodeKernel L code) 0 i
    have loc : e.locate (.sp .global) 1 a = some (.heap 0 (a-r.base)) := by
      change (decodeLaunch r m p).allocLoc 1 a = _
      obtain ⟨lo,hi⟩ := hx
      simp [KLaunch.allocLoc,decodeLaunch,scalarLaunch,lo,hi,Nat.mod_one]
    change e.elems (.sp .global) 1 1 a = _
    simp [Env.elems,loc,show List.range 1 = [0] by rfl]
  · contradiction

private theorem resolveBack {u : ByteMemory} {x : Access} {i : Nat} {d : KDecoded}
    (h : DecodeResolved r m p d i u x) :
    Access.backed ((decodeLaunch r m p).env d 0 i) x := by
  cases x with
  | read => obtain ⟨fit,ls,he,_⟩ := h; exact ⟨fit,ls,he⟩
  | write | write8 => exact ⟨_,h⟩
  | _ => contradiction

def decodeFoot (e : E) : Access → List Loc
  | .read sp k a _ => locations e sp k a
  | .write a _ => locations e (.sp .global) 8 a
  | .write8 a _ => locations e (.sp .global) 1 a
  | _ => []

def decodeLanes (p : PhaseInput) (tr : List Access) (i : Nat) :=
  if i = 0 then tr else p.args

def DecodeBlock (r : Arena) (m : ByteMemory) (p : PhaseInput) (d : KDecoded)
    (tr : List Access) (addr bit : Nat) :=
  let l := decodeLaunch r m p
  let env := fun i => l.env d 0 i
  let lanes := decodeLanes p tr
  l.Admits d ∧
  (∀ i < 32, Progress (env i) (env i).start (lanes i)) ∧
  (∀ i < 32, ∀ pre x post, lanes i = pre ++ x :: post →
    DecodeResolved r m p d i (pre.foldl decodeStore m) x) ∧
  (∀ i < 32, ∀ j < 32, i ≠ j → ∀ x ∈ lanes i, ¬ x.input →
    ∀ y ∈ lanes j, ∀ z ∈ decodeFoot (env i) x, z ∉ decodeFoot (env j) y) ∧
  (tr.foldl decodeStore m addr).map Fin.val = some bit

private theorem decodeGrid {exitPC addr bit : Nat} {ct pk : Int} {front : List Access}
    (hl : L = 4 ∨ L = 7) (fit : p.fits) (bitFit : bit < 256)
    (head : code.take 23 = decodeHead exitPC ct pk)
    (exit : code[exitPC]? = some (none,.exit))
    (res : DecodeResident r p m (front ++ [.write8 addr bit]))
    (active : let e := (decodeLaunch r m p).env (decodeKernel L code) 0 0
              (∀ x ∈ front ++ [.write8 addr bit], Access.backed e x) →
              Progress e e.start (front ++ [.write8 addr bit])) :
    DecodeBlock r m p (decodeKernel L code) (front ++ [.write8 addr bit]) addr bit := by
  let tr := front ++ [Access.write8 addr bit]
  let d := decodeKernel L code
  let env := fun i => (decodeLaunch r m p).env d 0 i
  have param (i : Nat) (hi : i ≠ 0) (x : Access) (hx : x ∈ decodeLanes p tr i) :
      x ∈ p.args := by simpa [decodeLanes,hi] using hx
  have allRes : ∀ i < 32, ∀ pre x post, decodeLanes p tr i = pre ++ x :: post →
      DecodeResolved r m p d i (pre.foldl decodeStore m) x := by
    intro i hi pre x post eq
    by_cases h : i = 0
    · subst i
      exact resolveAt _ hl fit (res pre x post eq)
    exact resolveParam _ _ _ _ _ hl fit (param _ h x (by rw [eq]; simp))
  have each (i : Nat) (hi : i < 32) (x : Access) (hx : x ∈ decodeLanes p tr i) :
      ∃ u, DecodeResolved r m p d i u x := by
    obtain ⟨pre,post,eq⟩ := List.append_of_mem hx
    exact ⟨_,allRes i hi pre x post eq⟩
  refine ⟨admittedDecode _ _ _ _ fit,?_,allRes,?_,?_⟩
  · intro i hi
    by_cases h : i = 0
    · subst i
      exact active (fun x hx => resolveBack (each 0 (by decide) x hx).choose_spec)
    rw [decodeLanes,ite_eq_right h]
    refine decode_inactive (env i) (code.drop 23) exitPC ct pk _ _ _ _ i
      (by omega) hi rfl rfl ?_ ?_ rfl exit ?_
    · simp [env,d,decodeLaunch,decodeKernel,KLaunch.env,threadEnv,sregOf,coord,pos,Nat.mod_eq_of_lt hi]
    · change code = _
      rw [← head,List.take_append_drop]
    · intro x hx
      exact resolveBack (resolveParam r m m code i hl fit hx)
  · intro i hi j hj ne x hx w y hy z hz hz'
    have zero : i = 0 := by
      by_contra h
      have mem := param i h x hx
      simp only [PhaseInput.args,decodeArgs,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl <;> exact w trivial
    have arg := param j (by omega) y hy
    have ay : ∃ s b, z = Loc.byte s none b := by
      have h := resolveParam r m m code j hl fit arg
      simp only [PhaseInput.args,decodeArgs,List.mem_cons,List.not_mem_nil,or_false] at arg
      rcases arg with rfl|rfl|rfl|rfl|rfl <;>
        obtain ⟨_,ls,he,_,loc⟩ := h <;> apply loc rfl <;>
        rw [decodeFoot,locations,he] at hz' <;> exact hz'
    obtain ⟨s,b,rfl⟩ := ay
    obtain ⟨u,h⟩ := each i hi x hx
    cases x with
    | read => exact w trivial
    | write a v =>
      change (env i).elems (.sp .global) 8 1 a = _ at h
      rw [decodeFoot,locations,h] at hz
      change Loc.byte s none b ∈ heapWord r a at hz
      simp [heapWord] at hz
    | write8 a v =>
      change (env i).elems (.sp .global) 1 1 a = _ at h
      rw [decodeFoot,locations,h] at hz
      change Loc.byte s none b ∈ [Loc.heap 0 (a-r.base)] at hz
      simp at hz
    | _ => contradiction
  · simp [List.foldl_append,decodeStore,byteOf,bits,Nat.mod_eq_of_lt bitFit]

variable {table : Int → Nat} {inv : Nat → Nat → Nat} {v : Nat → Nat}

def decodeTrace (p : PhaseInput) (L : Nat) (ct pk off : Int) (t : DecodeTail)
    (table : Int → Nat) (bit : Nat) :=
  (phaseTrace p L ct pk ++ t.commands.flatMap (TailCmd.access p.ring table)) ++
    [.write8 (address p.res off) bit]

theorem decode_small_lanes (t : DecodeTail)
    (h : DecodeData p 4 table inv v) (hc : p.Canonical 64) (nz : ∀ k, table k % B ≠ 0)
    (hb : code = phaseHead 4 1289 36864 74752 ++ t.body 793 795 5120)
    (exit : code[1289]? = some (none,.exit))
    (hv : t.checked 793 795 (tailMarks 4) = true) (hm : matchesDecision 4 t = true)
    (fit : p.fits) (res : DecodeResident r p m (decodeTrace p 4 36864 74752 5120 t table (crtByte h))) :
    DecodeBlock r m p (decodeKernel 4 code)
      (decodeTrace p 4 36864 74752 5120 t table (crtByte h)) (address p.res 5120) (crtByte h) := by
  unfold decodeTrace at res ⊢
  refine decodeGrid (ct := 36864) (pk := 74752) (by decide) fit ?_ ?_ exit res ?_
  · unfold crtByte
    exact Nat.lt_of_le_of_lt (Bool.toNat_le _) (by decide)
  · rw [hb]
    rfl
  · dsimp only
    rw [List.append_assoc]
    intro ok
    refine decode_small_crt _ t h hc nz rfl rfl rfl hb rfl hv hm ?_
    rw [DecodeTail.trace,decode_byte hm h hc]
    exact ok

#print axioms decode_small_lanes

theorem decode_noisy_lanes (t : DecodeTail)
    (h : DecodeData p 7 table inv v) (hc : p.Canonical 112) (nz : ∀ k, table k % B ≠ 0)
    (hb : code = phaseHead 7 2652 263424 528640 ++ t.body 1373 8 8960)
    (exit : code[2652]? = some (none,.exit))
    (hv : t.checked 1373 8 (tailMarks 7) = true) (hm : matchesDecision 7 t = true)
    (fit : p.fits) (res : DecodeResident r p m (decodeTrace p 7 263424 528640 8960 t table (crtByte h))) :
    DecodeBlock r m p (decodeKernel 7 code)
      (decodeTrace p 7 263424 528640 8960 t table (crtByte h)) (address p.res 8960) (crtByte h) := by
  unfold decodeTrace at res ⊢
  refine decodeGrid (ct := 263424) (pk := 528640) (by decide) fit ?_ ?_ exit res ?_
  · unfold crtByte
    exact Nat.lt_of_le_of_lt (Bool.toNat_le _) (by decide)
  · rw [hb]
    rfl
  · dsimp only
    rw [List.append_assoc]
    intro ok
    refine decode_noisy_crt _ t h hc nz rfl rfl rfl hb rfl hv hm ?_
    rw [DecodeTail.trace,decode_byte hm h hc]
    exact ok

#print axioms decode_noisy_lanes
end ExpLUT
