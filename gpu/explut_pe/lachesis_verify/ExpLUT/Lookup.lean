import ExpLUT.Limbs

namespace ExpLUT
open Lachesis Lachesis.Front

def lookupBody : Code := kernel% "../ptx/probes.ptx" "lookup"

def rankPoint (n : Nat) (s : S) : Prop :=
  s.pc = 18 ∧ s.regs 15 = some (n/B%B) ∧ s.regs 12 = some (n%B)

def lookupReads (p a u count h l : Nat) :=
  let last := add a ((count-1)*16)
  params [p,a,u] ++ [.read (.sp .global) 8 (address a 3072) count,
    .read (.sp .global) 8 (address last 0) h, .read (.sp .global) 8 (address last 8) l]

private theorem offset (a count : Nat) (hc : 0 < count) (hc' : count ≤ 192) :
    address (add a ((count-1)*16)) 0 = address (add a (shl count 4)) (-16) ∧
    address (add a ((count-1)*16)) 8 = address (add a (shl count 4)) (-8) := by
  have h : shl count 4 = count * 16 := by
    change (count <<< 4) % 2^64 = _
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [h]
  simp only [address, add, AluOp.apply, ofInt]
  constructor <;> omega

private theorem rank (h l u : Nat) (hh : h < B) (hl : l < B) (hu : u < B) :
    add (hi h u) (carry (hi l u) (lo h u)) = mag h l * u / B / B % B ∧
    add (hi l u) (lo h u) = mag h l * u / B % B := by
  have hs : mag h l * u = h*u*B + l*u := by unfold mag; ring
  have ht : hi l u < B := by
    rw [high hl hu]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.mul_lt_mul_of_lt_of_lt hl hu)
  have ht' : lo h u < B := Nat.mod_lt _ (by decide : 0 < B)
  have hc := carry_eq ht ht'
  rw [hs, hc, high hh hu, high hl hu]
  simp only [add, lo, AluOp.apply, B]
  constructor <;> omega

/-- The actual binary-search kernel, stopped after its rank calculation. -/
theorem lookup_rank (p a u count h l : Nat) (hc : 0 < count) (hc' : count ≤ 192)
    (hh : h < B) (hl : l < B) (hu : u < B)
    (e : E) (hb : e.code = lookupBody) (he : e.entry = 0)
    (ok : ∀ x ∈ lookupReads p a u count h l, Access.backed e x) :
    Path e (rankPoint (mag h l * u / B)) e.start (lookupReads p a u count h l) := by
  refine prefixCert ?_ hb he ok
  unfold lookupReads
  dsimp only
  rw [(offset a count hc hc').1, (offset a count hc hc').2]
  repeat first
    | refine Cert.load rfl ?_
    | refine Cert.alu _ rfl rfl rfl ?_
  refine Cert.reached ?_
  have ht := rank h l u hh hl hu
  refine ⟨?_,congrArg some ht.1,congrArg some ht.2⟩
  change e.entry + 18 = 18
  rw [he]

#print axioms lookup_rank

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

abbrev Interval := Nat × Nat

def width (i : Interval) := i.2 - i.1
def midpoint (i : Interval) := (i.2 + i.1)/2

def narrow (i : Interval) (r x : Nat) : Interval :=
  if r < x then (i.1, midpoint i) else (midpoint i + 1, i.2)

private theorem shorter {i : Interval} (h : i.1 < i.2) (r x : Nat) :
    width (narrow i r x) < width i := by
  unfold width narrow midpoint
  split <;> simp only <;> omega

/-- A matching high limb is the only path that reads a second word. -/
def probeReads (a m r x : Nat) : List Access :=
  let base := add a (m*16)
  .read (.sp .global) 8 (address base 0) (x/B) ::
    if r/B = x/B then [.read (.sp .global) 8 (address base 8) (x%B)] else []

/-- Exact ordered reads and the resulting zero-based insertion index. -/
def search (a r : Nat) (table : Nat → Nat) (i : Interval) : List Access × Nat :=
  if _h : i.1 < i.2 then
    let m := midpoint i
    let rest := search a r table (narrow i r (table m))
    (probeReads a m r (table m) ++ rest.1, rest.2)
  else ([],i.1)
termination_by width i
decreasing_by exact shorter _h _ _

def searchTrace (p a r : Nat) (table : Nat → Nat) (i : Interval) : List Access :=
  let result := search a r table i
  result.1 ++ [.write32 (address p 0) result.2]

private def headAt (p a r n : Nat) (i : Interval) (s : S) :=
  i.1 ≤ i.2 ∧ i.2 ≤ n ∧ s.pc = (if i.1 < i.2 then 20 else 41) ∧
  s.regs 0 = some p ∧ s.regs 3 = some a ∧
  s.regs 15 = some (r/B) ∧ s.regs 12 = some (r%B) ∧
  s.regs 18 = some i.1 ∧ s.regs 4 = some i.2

private theorem computed {e : E} {cut : S → Prop} {s : S} {tail tr}
    {o : AluOp} {d : Reg} {srcs : List (Src Reg)} (xs : List Nat) (z : Nat)
    (hs : srcs.mapM (TState.val e s) = some xs) (ha : srcs.length = o.arity)
    (hu : o.unspec xs = none) (hz : o.apply xs = z)
    (k : Cert e cut (s.set d z).adv tail tr) :
    Cert e cut s ((none,.alu o d srcs) :: tail) tr := by
  subst z
  exact Cert.alu xs hs ha hu k

private theorem cmpLt {x y : Nat} (hx : x < B) (hy : y < B) :
    lt x y = if x < y then 1 else 0 := by
  simp [lt, AluOp.apply, Cmp.on, Cmp.test, B] at *
  split_ifs <;> omega

private theorem cmpNe {x y : Nat} (hx : x < B) (hy : y < B) :
    AluOp.apply (.setp .ne 64 true) [x,y] = if x = y then 0 else 1 := by
  unfold B at *
  simp [AluOp.apply, Cmp.on, Cmp.test, toInt]
  split_ifs <;> omega

local macro "registers" : tactic => `(tactic|
  simp [TState.adv, TState.set, TState.val, *])

/-- Common join at PC 35, including the true back edge and false fallthrough. -/
private theorem joinSearch {e : E} {s : S} {p a r n x : Nat} {i : Interval}
    (h : i.1 < i.2) (hn : i.2 ≤ n) (hn' : n ≤ 192)
    (pc : s.pc = 35) (hp : s.regs 0 = some p) (ha : s.regs 3 = some a)
    (rh : s.regs 15 = some (r/B)) (rl : s.regs 12 = some (r%B))
    (l : s.regs 18 = some i.1) (u : s.regs 4 = some i.2)
    (m : s.regs 20 = some (midpoint i))
    (b : s.regs 26 = some (if r < x then 1 else 0)) :
    Cert e (boundary (headAt p a r n (narrow i r x))) s (lookupBody.drop 35) [] := by
  have hm : i.1 ≤ midpoint i ∧ midpoint i < i.2 := by unfold midpoint; omega
  let j := narrow i r x
  have hj : j.1 ≤ j.2 ∧ j.2 ≤ n := by
    unfold j narrow
    split <;> simp only <;> omega
  let z := if r < x then 1 else 0
  refine computed [midpoint i,1] (midpoint i+1) (by registers) rfl rfl
    (Nat.mod_eq_of_lt (by omega)) ?_
  refine computed [z,0] z (by unfold z; registers) rfl rfl ?_ ?_
  · unfold z; split <;> rfl
  refine computed [i.1,midpoint i + 1,z] j.1 (by registers) rfl rfl ?_ ?_
  · unfold z j narrow; split <;> rfl
  refine computed [midpoint i,i.2,z] j.2 (by registers) rfl rfl ?_ ?_
  · unfold z j narrow; split <;> rfl
  refine computed [j.1,j.2] (if j.1 < j.2 then 1 else 0) rfl rfl rfl
    (cmpLt (by unfold B; omega) (by unfold B; omega)) ?_
  change Cert _ (boundary (headAt p a r n j)) _ _ _
  by_cases hj' : j.1 < j.2
  · refine Cert.take ?_ (Cert.reached (Or.inl ⟨hj.1,hj.2,?_,?_,?_,?_,?_,?_,?_⟩))
    all_goals registers
  · refine Cert.skip ?_ (Cert.reached (Or.inl ⟨hj.1,hj.2,?_,?_,?_,?_,?_,?_,?_⟩))
    all_goals registers

private theorem searchStep {e : E} {s : S} {p a r n x : Nat} {i : Interval}
    (hb : e.code = lookupBody) (h : i.1 < i.2) (hn' : n ≤ 192)
    (hr : r < B*B) (hx : x < B*B) (hs : headAt p a r n i s) :
    Cert e (boundary (headAt p a r n (narrow i r x))) s (lookupBody.drop 20)
      (probeReads a (midpoint i) r x) := by
  obtain ⟨_,hn,pc,hp,ha,rh,rl,l,u⟩ := hs
  rw [ite_eq_left h] at pc
  have hm : midpoint i < i.2 := by unfold midpoint; omega
  have hrh : r/B < B := by unfold B at *; omega
  have hxh : x/B < B := by unfold B at *; omega
  have hl : address (add (add a (midpoint i * 16)) 8) 0 =
      address (add a (midpoint i * 16)) 8 := by
    simp only [address, add, AluOp.apply, ofInt]; omega
  unfold probeReads
  refine computed [i.2,i.1] (i.2+i.1) (by registers) rfl rfl (Nat.mod_eq_of_lt (by omega)) ?_
  refine computed [i.2+i.1,1] (midpoint i) rfl rfl rfl ?_ ?_
  · change ((i.2+i.1)%2^64) >>> 1 = _
    rw [Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]; rfl
  refine computed [midpoint i,4] (midpoint i * 16) rfl rfl rfl ?_ ?_
  · change (midpoint i <<< 4)%2^64 = _
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  refine Cert.alu [a,midpoint i * 16] (by registers) rfl rfl
    (Cert.alu _ rfl rfl rfl (Cert.load rfl ?_))
  refine computed [r/B,x/B] (if r/B < x/B then 1 else 0) (by registers) rfl rfl
    (cmpLt hrh hxh) (Cert.alu _ rfl rfl rfl ?_)
  by_cases hlt : r/B < x/B
  · have h' : r < x := by unfold B at *; omega
    rw [ite_eq_right hlt.ne]
    refine Cert.take (by registers) ?_
    rw [hb]
    apply joinSearch h hn hn' <;> registers; rfl
  refine Cert.skip (by registers) ?_
  refine computed [r/B,x/B] (if r/B = x/B then 0 else 1) (by registers) rfl rfl
    (cmpNe hrh hxh) (Cert.alu _ rfl rfl rfl ?_)
  by_cases heq : r/B = x/B
  · simp only [ite_eq_left heq, ← hl]
    refine Cert.skip (by registers) (Cert.load rfl ?_)
    refine computed [r%B,x%B] (if r%B < x%B then 1 else 0) (by registers) rfl rfl
      (cmpLt (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))) ?_
    refine computed [1,0,if r%B < x%B then 1 else 0] (if r < x then 1 else 0) rfl rfl rfl ?_ ?_
    · have hiff : r%B < x%B ↔ r < x := by unfold B at *; omega
      simp only [hiff]; split <;> rfl
    apply joinSearch h hn hn' <;> registers
  · have h' : ¬r < x := by unfold B at *; omega
    simp only [ite_eq_right heq]
    refine Cert.take (by registers) ?_
    rw [hb]
    apply joinSearch h hn hn' <;> registers; rfl

private theorem searchLoop {e : E} {p a r n : Nat} {table : Nat → Nat}
    (hb : e.code = lookupBody) (hn : n ≤ 192) (hr : r < B*B)
    (ht : ∀ j < n, table j < B*B) :
    LoopRefines e (headAt p a r n) width (searchTrace p a r table) := by
  constructor
  intro i s hf hs ok
  have pc := hs.2.2.1
  have hu := hs.2.1
  by_cases h : i.1 < i.2
  · let m := midpoint i
    have hm : m < n := by unfold m midpoint; omega
    have eq : searchTrace p a r table i =
        probeReads a m r (table m) ++ searchTrace p a r table (narrow i r (table m)) := by
      unfold searchTrace
      rw [search, dite_eq_left h]
      exact List.append_assoc _ _ _
    right
    refine ⟨_,_,shorter h r (table m),eq,segmentCert (searchStep hb h hn hr (ht m hm) hs)
      (by rw [pc,hb,ite_eq_left h]) hf ?_⟩
    rw [eq] at ok
    exact fun x hx => ok x (List.mem_append_left _ hx)
  · left
    refine segmentCert (body := lookupBody.drop 41) ?_ (by rw [pc,hb,ite_eq_right h]) hf ok
    obtain ⟨hl,_,_,hp,_,_,_,l,_⟩ := hs
    unfold searchTrace
    rw [search,dite_eq_right h]
    have hw : i.1 < 2^32 := by omega
    refine computed [i.1] i.1 (by registers) rfl rfl ?_
      (Cert.alu [p] (by registers) rfl rfl ?_)
    · change i.1 % 2^64 % 2^32 = i.1
      omega
    change Cert _ _ _ _ [.write32 (address p 0) i.1]
    conv => rhs; arg 1; arg 2; rw [← Nat.mod_eq_of_lt hw]
    exact Cert.store32 _ rfl rfl (Cert.stop rfl)

def rankOf (table : Nat → Nat) (n u : Nat) := table (n-1)*u/B

def tableReads (p a u n : Nat) (table : Nat → Nat) :=
  lookupReads p a u n (table (n-1)/B) (table (n-1)%B)

private theorem initSearch {p a u n : Nat} {table : Nat → Nat}
    (hn : 0 < n) (hn' : n ≤ 192) (hu : u < B)
    (ht : table (n-1) < B*B) (hr : rankOf table n u < B*B)
    (e : E) (he : e.entry = 0) :
    Cert e (boundary (headAt p a (rankOf table n u) n (0,n))) e.start lookupBody
      (tableReads p a u n table) := by
  unfold tableReads lookupReads
  dsimp only
  rw [(offset a n hn hn').1, (offset a n hn hn').2]
  repeat first
    | refine Cert.load rfl ?_
    | refine Cert.alu _ rfl rfl rfl ?_
  have hz : AluOp.apply (.setp .eq 64 true) [n,0] = 0 := by
    simp [AluOp.apply, Cmp.on, Cmp.test, toInt]; split_ifs <;> omega
  refine Cert.skip (congrArg some hz) (Cert.alu _ rfl rfl rfl
    (Cert.reached (Or.inl ⟨hn.le,le_rfl,?_,rfl,rfl,?_,?_,rfl,rfl⟩)))
  · change e.entry + 20 = if 0 < n then 20 else 41
    simp [he,hn]
  all_goals
    have ht' := rank (table (n-1)/B) (table (n-1)%B) u (by unfold B at *; omega)
      (Nat.mod_lt _ (by decide)) hu
    have hm : mag (table (n-1)/B) (table (n-1)%B) = table (n-1) :=
      Nat.div_add_mod' _ _
    rw [hm, ← rankOf, Nat.mod_eq_of_lt (show rankOf table n u / B < B by unfold B at *; omega)] at ht'
  · exact congrArg some ht'.1
  · exact congrArg some ht'.2

/-- PTX entry through exit, even for a nonmonotone table or a zero total. -/
theorem lookup_trace (p a u n : Nat) (table : Nat → Nat)
    (hn : 0 < n) (hn' : n ≤ 192) (hu : u < B) (ht : ∀ j < n, table j < B*B) :
    Refines lookupBody (tableReads p a u n table ++
      searchTrace p a (rankOf table n u) table (0,n)) := by
  have ht' := ht (n-1) (by omega)
  have hr : rankOf table n u < B*B := (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr
    (Nat.mul_lt_mul_of_lt_of_lt ht' hu)
  intro e hb he ok
  apply Path.resume (prefixCert (initSearch hn hn' hu ht' hr e he) hb he
    (fun _ h => ok _ (List.mem_append_left _ h)))
  exact fun t hf hs => (searchLoop hb hn' hr ht).run _ t hf hs
    (fun _ h => ok _ (List.mem_append_right _ h))

/-- Zero-based form of CDT.Table.lookup. The first strict upper endpoint
    exists because the last cumulative mass exceeds the scaled rank. -/
def FirstBin (table : Nat → Nat) (n r j : Nat) : Prop :=
  j < n ∧ r < table j ∧ ∀ k < j, table k ≤ r

private theorem firstBin {table : Nat → Nat} {n r : Nat} (a : Nat)
    (mono : ∀ j k, j ≤ k → k < n → table j ≤ table k)
    (i : Interval) (h : i.1 ≤ i.2) (hu : i.2 ≤ n)
    (lo : ∀ j < i.1, table j ≤ r)
    (hi : ∃ k, i.1 ≤ k ∧ k ≤ i.2 ∧ k < n ∧ r < table k) :
    FirstBin table n r (search a r table i).2 := by
  rw [search]
  split
  · let m := midpoint i
    have hm : i.1 ≤ m ∧ m < i.2 := by unfold m midpoint; omega
    apply firstBin a mono (narrow i r (table m))
    all_goals unfold narrow; split <;> simp only
    all_goals try omega
    · intro j hj
      exact le_trans (mono j m (by omega) (by omega)) (Nat.le_of_not_lt (by assumption))
    · exact ⟨m,hm.1,le_rfl,by omega,by assumption⟩
    · obtain ⟨k,hk,hk',hkn,hr⟩ := hi
      refine ⟨k,?_,hk',hkn,hr⟩
      by_contra! hn
      have := mono k m (by omega) (by omega)
      omega
  · obtain ⟨k,hk,hk',hkn,hr⟩ := hi
    have he : k = i.1 := by omega
    subst k
    exact ⟨hkn,hr,lo⟩
termination_by width i
decreasing_by apply shorter; assumption

theorem lookup (p a u n : Nat) (table : Nat → Nat)
    (hn : 0 < n) (hn' : n ≤ 192) (hu : u < B) (ht : ∀ j < n, table j < B*B)
    (mono : ∀ j k, j ≤ k → k < n → table j ≤ table k) (pos : 0 < table (n-1)) :
    let r := rankOf table n u
    let result := search a r table (0,n)
    FirstBin table n r result.2 ∧
      Refines lookupBody (tableReads p a u n table ++
        (result.1 ++ [.write32 (address p 0) result.2])) := by
  refine ⟨firstBin a mono (0,n) hn.le le_rfl (by simp) ?_,lookup_trace p a u n table hn hn' hu ht⟩
  exact ⟨n-1, Nat.zero_le _, Nat.sub_le _ _, by omega,
    (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr (Nat.mul_lt_mul_of_pos_left hu pos)⟩

#print axioms lookup_trace
#print axioms lookup

/-- A fixed footprint suffices for all dynamic branches. The count word
    follows 192 pairs, even when only an initial segment is populated. -/
structure LookupMemory (e : E) (p a u n : Nat) : Prop where
  args : ∀ x ∈ params [p,a,u], Access.backed e x
  limit : a + 3080 ≤ B
  count : ∃ ls, e.elems (.sp .global) 8 1 (a+3072) = some [ls]
  words : ∀ j < 2*n, ∃ ls, e.elems (.sp .global) 8 1 (a+8*j) = some [ls]
  out : ∃ ls, e.elems (.sp .global) 4 1 p = some [ls]

private theorem binBacked {e : E} {p a u n j x : Nat}
    (mem : LookupMemory e p a u n) (hn : n ≤ 192) (hj : j < n) (hx : x < B*B) :
    Access.backed e (.read (.sp .global) 8 (address (add a (j*16)) 0) (x/B)) ∧
    Access.backed e (.read (.sp .global) 8 (address (add a (j*16)) 8) (x%B)) := by
  have lim := mem.limit
  unfold B at *
  have h0 : address (add a (j*16)) 0 = a+8*(2*j) := by
    simp only [address, add, AluOp.apply, ofInt]; omega
  have h1 : address (add a (j*16)) 8 = a+8*(2*j+1) := by
    simp only [address, add, AluOp.apply, ofInt]; omega
  rw [h0,h1]
  exact ⟨⟨by omega, mem.words _ (by omega)⟩,⟨by omega, mem.words _ (by omega)⟩⟩

private theorem searchBacked {e : E} {p a u n : Nat} {table : Nat → Nat}
    (mem : LookupMemory e p a u n) (hn : n ≤ 192) (ht : ∀ j < n, table j < B*B)
    (r : Nat) (i : Interval) (hi : i.2 ≤ n) :
    ∀ x ∈ (search a r table i).1, Access.backed e x := by
  rw [search]
  split
  · have hm : midpoint i < n := by unfold midpoint; omega
    have hb := binBacked mem hn hm (ht _ hm)
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · unfold probeReads at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb.1
      split at hx
      · rw [List.mem_singleton.mp hx]; exact hb.2
      · contradiction
    · exact searchBacked mem hn ht r (narrow i r (table (midpoint i)))
        (by unfold narrow; split <;> simp only <;> omega) _ hx
  · simp
termination_by width i
decreasing_by apply shorter; assumption

theorem lookup_backed {e : E} {p a u n : Nat} {table : Nat → Nat}
    (mem : LookupMemory e p a u n) (hb : e.code = lookupBody) (he : e.entry = 0)
    (hn : 0 < n) (hn' : n ≤ 192) (hu : u < B) (ht : ∀ j < n, table j < B*B) :
    Progress e e.start (tableReads p a u n table ++
      searchTrace p a (rankOf table n u) table (0,n)) := by
  apply lookup_trace p a u n table hn hn' hu ht e hb he
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact mem.args x hx
    have h := binBacked mem hn' (show n-1 < n by omega) (ht (n-1) (by omega))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hlim := mem.limit
      have heq : address a 3072 = a+3072 := by unfold B at hlim; unfold address ofInt; omega
      rw [heq]
      exact ⟨by omega,mem.count⟩
    · exact h.1
    · exact h.2
  · rcases List.mem_append.mp hx with hx | hx
    · exact searchBacked mem hn' ht _ (0,n) le_rfl _ hx
    · have hp : p < B := (mem.args (.read (.sp .param) 8 (2^18) p) List.mem_cons_self).1
      have heq : address p 0 = p := by unfold B at hp; unfold address ofInt; omega
      rw [List.mem_singleton.mp hx, heq]
      exact mem.out

#print axioms lookup_backed

end ExpLUT
