import ExpLUT.DecodeLanes
import ExpLUT.Publication

/-! Synchronized transfer from four published row arrays to peDecode.
The producer contract starts with the stores and leaves their computation
by the peDec kernel separate. -/
namespace ExpLUT
open Lachesis Formula
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

/-- Each row has n live words followed by n auxiliary words. -/
def rowImage (p : PhaseInput) (n i : Nat) :=
  if i % (2*n) < n then p.row (i/(2*n)) (i%(2*n)) else 0

def publishRows (m : ByteMemory) (p : PhaseInput) (n : Nat) (order : List Nat) :=
  publishWords m p.res (rowImage p n) order

/-- The input words are disjoint from the whole result allocation. -/
def DecodeSource (r : Arena) (p : PhaseInput) (n : Nat) (m : ByteMemory) (a v : Nat) :=
  r.Buffer a 1 ∧ HoldsWord m a v ∧ (a+8 ≤ p.res ∨ p.res+80*n+8 ≤ a)

/-- Data and layout before the producer's stores. The result buffer has
    room for the four rows, the phase, and a rounded-up decision byte. -/
structure DecodeBuffers (r : Arena) (p : PhaseInput) (n ct pk : Nat)
    (m : ByteMemory) (t : DecodeTail) (table : Int → Nat) : Prop where
  result : r.Buffer p.res (10*n+1)
  ciphertext : ∀ i < n, DecodeSource r p n m (p.ct+ct+8*i) (p.y i)
  publicMsg : ∀ i < n, DecodeSource r p n m (p.pk+pk+8*i) (p.z i)
  primes : ∀ i < n, DecodeSource r p n m (p.ring+8*(i/16)) (p.q i)
  ring : ∀ d off, TailCmd.load d off ∈ t.commands →
    DecodeSource r p n m (address p.ring off) (table off)

variable {r : Arena} {p : PhaseInput} {n ct pk : Nat} {m : ByteMemory}
  {t : DecodeTail} {table : Int → Nat} {order : List Nat}

private theorem rowBound (hc : p.Canonical n) (i : Nat) (hi : i < 8*n) :
    rowImage p n i < B := by
  unfold rowImage
  split
  · rename_i h
    have hr : i/(2*n) < 4 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hq := (hc _ h).2.2.1
    have := (hc _ h).2.2.2 _ hr
    omega
  decide

private theorem rowAt (hc : p.Canonical n) (perm : order.Perm (List.range (8*n)))
    (j i : Nat) (hj : j < 4) (hi : i < n) :
    HoldsWord (publishRows m p n order) (p.res+8*(2*n*j+i)) (p.row j i) := by
  have stride : 2*n*j+i < 8*n := by
    have := Nat.mul_le_mul_left (2*n) (show j ≤ 3 by omega)
    omega
  have h := (publishWords_array perm m p.res _ (rowBound hc)).1 _ stride
  have lo : i < 2*n := by omega
  have eq : rowImage p n (2*n*j+i) = p.row j i := by
    rw [rowImage,Nat.add_comm _ i,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo,
      Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt lo,zero_add,ite_eq_left hi]
  rw [eq] at h
  exact h

/-- The invariant permits changes only to the phase and final byte. -/
private def SameRows (p : PhaseInput) (n : Nat) (m u : ByteMemory) :=
  UnchangedOutside m u (p.res+64*n) (2*n+1)

private def Safe (r : Arena) (p : PhaseInput) (n : Nat) (m : ByteMemory) (x : Access) :=
  ∀ u, SameRows p n m u → DecodeAt r p u x ∧ SameRows p n m (decodeStore u x)

private theorem residentOfSafe {tr : List Access}
    (all : ∀ x ∈ tr, Safe r p n m x) : DecodeResident r p m tr := by
  have keep (xs : List Access) (sub : ∀ x ∈ xs, x ∈ tr) (u : ByteMemory)
      (h : SameRows p n m u) : SameRows p n m (xs.foldl decodeStore u) := by
    induction xs generalizing u with
    | nil => exact h
    | cons x xs ih =>
      exact ih (fun z hz => sub z (List.mem_cons_of_mem _ hz)) _
        (all x (sub _ List.mem_cons_self) u h).2
  intro pre x post eq
  exact (all x (by rw [eq]; simp) _ (keep pre
    (fun z hz => by rw [eq]; exact List.mem_append_left _ hz) m (fun _ _ => rfl))).1

private theorem readSource {a v : Nat} (hc : p.Canonical n)
    (perm : order.Perm (List.range (8*n))) (src : DecodeSource r p n m a v) :
    Safe r p n (publishRows m p n order) (.read (.sp .global) 8 a v) := by
  obtain ⟨ha,⟨hv,bytes⟩,sep⟩ := src
  have frame := (publishWords_array perm m p.res _ (rowBound hc)).2
  intro u same
  refine ⟨⟨ha,hv,fun j hj => ?_⟩,same⟩
  rw [same _ (by omega)]
  unfold publishRows
  rw [frame _ (by omega),bytes j hj]

private theorem paramSafe {k a v : Nat}
    (h : Access.read (.sp .param) k a v ∈ p.args) :
    Safe r p n m (.read (.sp .param) k a v) := fun _ same => ⟨h,same⟩

private def chunks (f : Nat → List Access) (i : Nat) : Nat → List Access
  | 0 => []
  | k+1 => f i ++ chunks f (i+1) k

private theorem chunkMem {x : Access} {f : Nat → List Access} {i k : Nat}
    (h : x ∈ chunks f i k) : ∃ j, i ≤ j ∧ j < i+k ∧ x ∈ f j := by
  induction k generalizing i with
  | zero => simp [chunks] at h
  | succ k ih =>
    rw [chunks,List.mem_append] at h
    rcases h with h|h
    · exact ⟨i,le_rfl,by omega,h⟩
    obtain ⟨j,hj,hj',hm⟩ := ih h
    exact ⟨j,by omega,by omega,hm⟩

private def inputs (p : PhaseInput) (ct pk i : Nat) : List Access :=
  (if i%16 = 0 then [.read (.sp .global) 8 (address p.ring (8*(i/16 : Nat))) (p.q i)] else []) ++
  [.read (.sp .global) 8 (address p.ct ((ct:Int)+8*i)) (p.y i),
   .read (.sp .global) 8 (address p.pk ((pk:Int)+8*i)) (p.z i)]

private def rows (p : PhaseInput) (n : Nat) (base : Nat → Nat) (d j : Nat) :=
  chunks (fun i => [.read (.sp .global) 8 (address (base j) (8*i-(d:Int))) (p.row j i)]) 0 n

private def stores (p : PhaseInput) (n i : Nat) : List Access :=
  [.write (address p.res (64*n+8*i)) ((if i < n then p.phase i 4 else 0) % B)]

private def memoryTrace (p : PhaseInput) (n ct pk : Nat) (base : Nat → Nat) (d : Nat)
    (again : List Access) (t : DecodeTail) (table : Int → Nat) (bit : Nat) :=
  (((p.args ++ chunks (inputs p ct pk) 0 n) ++
    (chunks (rows p n base d) 0 4 ++ (again ++ chunks (stores p n) 0 (2*n)))) ++
      t.commands.flatMap (TailCmd.access p.ring table)) ++ [.write8 (address p.res (80*n)) bit]

private theorem fromRows (buf : DecodeBuffers r p n ct pk m t table) (hc : p.Canonical n)
    (perm : order.Perm (List.range (8*n))) (base : Nat → Nat) (d : Nat)
    (eq : ∀ j < 4, base j = p.res + 8*(2*n*j) + d)
    (again : List Access) (args : ∀ x ∈ again, x ∈ p.args) (bit : Nat) :
    DecodeResident r p (publishRows m p n order) (memoryTrace p n ct pk base d again t table bit) := by
  have bound := r.limit
  have size := buf.result.2.2
  have align := buf.result.1
  have lo := buf.result.2.1
  unfold B at bound
  have params (x : Access) (hx : x ∈ p.args) : Safe r p n (publishRows m p n order) x := by
    simp only [PhaseInput.args,decodeArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> apply paramSafe <;> simp [PhaseInput.args,decodeArgs]
  apply residentOfSafe (n := n)
  intro x hx
  simp only [memoryTrace,List.mem_append] at hx
  rcases hx with (((h|h)|(h|h|h))|h)|h
  · exact params _ h
  · obtain ⟨i,_,hi,hx⟩ := chunkMem h
    rw [Nat.zero_add] at hi
    rw [inputs,List.mem_append] at hx
    rcases hx with hx|hx
    · split at hx
      · rw [List.mem_singleton.mp hx]
        have src := buf.primes i hi
        have := src.1.2.2
        rw [show address p.ring (8*(i/16 : Nat)) = p.ring+8*(i/16) by
          unfold address ofInt; omega]
        exact readSource hc perm src
      simp at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · have src := buf.ciphertext i hi
      have := src.1.2.2
      rw [show address p.ct ((ct:Int)+8*i) = p.ct+ct+8*i by unfold address ofInt; omega]
      exact readSource hc perm src
    · have src := buf.publicMsg i hi
      have := src.1.2.2
      rw [show address p.pk ((pk:Int)+8*i) = p.pk+pk+8*i by unfold address ofInt; omega]
      exact readSource hc perm src
  · obtain ⟨j,_,hj,hx⟩ := chunkMem h
    obtain ⟨i,_,hi,hx⟩ := chunkMem hx
    rw [Nat.zero_add] at hi
    rw [List.mem_singleton.mp hx]
    have := Nat.mul_le_mul_left (2*n) (show j ≤ 3 by omega)
    rw [show address (base j) (8*i-(d:Int)) = p.res+8*(2*n*j+i) by
      rw [eq j hj]; unfold address ofInt; omega]
    intro u same
    obtain ⟨hv,bytes⟩ := rowAt (m := m) hc perm j i hj hi
    refine ⟨⟨slot_buffer buf.result (by omega),hv,fun k hk => ?_⟩,same⟩
    rw [same _ (by omega),bytes k hk]
  · exact params _ (args _ h)
  · obtain ⟨i,_,hi,hx⟩ := chunkMem h
    rw [List.mem_singleton.mp hx]
    rw [show address p.res (64*n+8*i) = p.res+8*(8*n+i) by unfold address ofInt; omega]
    intro u same
    refine ⟨slot_buffer buf.result (by omega),?_⟩
    intro a ha
    rw [decodeStore,storeWord_frame _ _ _ _ (by omega),same _ ha]
  · obtain ⟨c,mem,hx⟩ := List.mem_flatMap.mp h
    cases c with
    | alu => simp [TailCmd.access] at hx
    | load d off =>
      rw [List.mem_singleton.mp hx]
      exact readSource hc perm (buf.ring d off mem)
  · rw [List.mem_singleton.mp h]
    rw [show address p.res (80*n) = p.res+80*n by unfold address ofInt; omega]
    intro u same
    refine ⟨⟨by omega,by omega⟩,?_⟩
    intro a ha
    simp only [decodeStore,ite_eq_right (show a ≠ p.res+80*n by omega)]
    exact same a ha

private def base4 (res : Nat) : Nat → Nat
  | 0 => add res 256
  | j+1 => add (base4 res j) 1024

private def base7 (res j : Nat) :=
  add res (AluOp.apply (.mulWide 32 true) [j,1792])

variable {code : Code} {inv : Nat → Nat → Nat} {v : Nat → Nat}

theorem decode_small_resident (buf : DecodeBuffers r p 64 36864 74752 m t table)
    (hc : p.Canonical 64) (perm : order.Perm (List.range 512)) (bit : Nat) :
    DecodeResident r p (publishRows m p 64 order)
      (decodeTrace p 4 36864 74752 5120 t table bit) := by
  have size := buf.result.2.2
  have bound := r.limit
  unfold B at bound
  have base : ∀ j < 4, base4 p.res j = p.res + 8*(2*64*j) + 256 := by
    intro j hj
    have cases4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases4 with rfl|rfl|rfl|rfl
    all_goals (simp only [base4,add,AluOp.apply]; omega)
  exact fromRows buf hc perm _ _ base
    [.read (.sp .param) 8 262144 p.ring,.read (.sp .param) 8 262168 p.res]
    (by simp [PhaseInput.args,decodeArgs]) bit

#print axioms decode_small_resident

theorem decode_small_memory (t : DecodeTail)
    (h : DecodeData p 4 table inv v) (hc : p.Canonical 64) (nz : ∀ k, table k % B ≠ 0)
    (hb : code = phaseHead 4 1289 36864 74752 ++ t.body 793 795 5120)
    (exit : code[1289]? = some (none,.exit))
    (hv : t.checked 793 795 (tailMarks 4) = true) (hm : matchesDecision 4 t = true)
    (fit : p.fits) (buf : DecodeBuffers r p 64 36864 74752 m t table)
    (perm : order.Perm (List.range 512)) :
    DecodeBlock r (publishRows m p 64 order) p (decodeKernel 4 code)
      (decodeTrace p 4 36864 74752 5120 t table (crtByte h)) (address p.res 5120) (crtByte h) := by
  exact decode_small_lanes t h hc nz hb exit hv hm fit (decode_small_resident buf hc perm _)

#print axioms decode_small_memory

theorem decode_noisy_resident (buf : DecodeBuffers r p 112 263424 528640 m t table)
    (hc : p.Canonical 112) (perm : order.Perm (List.range 896)) (bit : Nat) :
    DecodeResident r p (publishRows m p 112 order)
      (decodeTrace p 7 263424 528640 8960 t table bit) := by
  have size := buf.result.2.2
  have bound := r.limit
  unfold B at bound
  have base : ∀ j < 4, base7 p.res j = p.res + 8*(2*112*j) + 0 := by
    intro j hj
    have cases4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases4 with rfl|rfl|rfl|rfl
    · change (p.res + 0) % 2^64 = _; omega
    · change (p.res + 1792) % 2^64 = _; omega
    · change (p.res + 3584) % 2^64 = _; omega
    · change (p.res + 5376) % 2^64 = _; omega
  exact fromRows buf hc perm _ _ base
    [.read (.sp .param) 8 262144 p.ring]
    (by simp [PhaseInput.args,decodeArgs]) bit

#print axioms decode_noisy_resident

theorem decode_noisy_memory (t : DecodeTail)
    (h : DecodeData p 7 table inv v) (hc : p.Canonical 112) (nz : ∀ k, table k % B ≠ 0)
    (hb : code = phaseHead 7 2652 263424 528640 ++ t.body 1373 8 8960)
    (exit : code[2652]? = some (none,.exit))
    (hv : t.checked 1373 8 (tailMarks 7) = true) (hm : matchesDecision 7 t = true)
    (fit : p.fits) (buf : DecodeBuffers r p 112 263424 528640 m t table)
    (perm : order.Perm (List.range 896)) :
    DecodeBlock r (publishRows m p 112 order) p (decodeKernel 7 code)
      (decodeTrace p 7 263424 528640 8960 t table (crtByte h)) (address p.res 8960) (crtByte h) := by
  exact decode_noisy_lanes t h hc nz hb exit hv hm fit (decode_noisy_resident buf hc perm _)

#print axioms decode_noisy_memory
end ExpLUT
