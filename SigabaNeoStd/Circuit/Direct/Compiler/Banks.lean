import SigabaNeoStd.Circuit.Direct.Compiler.Glue

/-! Storage for bounded early exit. The next enable and each retained
bit are outputs of NAND blocks. Read-only buffers bypass the multiplexers. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Block
set_option autoImplicit false
variable {g : Implementation} {κ : Nat} {e : WiringEnv} {s t : Store} {R : Locks}

theorem next_bit {w a : Nat} (ha : a < 2^w) (on_ : Bool) :
    (nextEnable w).block.run (append 1 (fun _ => on_) a.testBit) 0 =
      (on_ && !decide (a ≠ 0)) := by
  simp only [nextEnable,band_bit,inv_bit,seq_run,wire_run]
  have h : (fun j => append 1 (fun _ => on_) a.testBit (1+j)) = a.testBit :=
    funext (append_right 1)
  rw [h,probe_bit ha]
  rfl

theorem bank_run (n w : Nat) (on_ : Bool) (a b : Array Nat)
    (hl : (if on_ then a else b).size = n)
    (hf : Fits w (if on_ then a else b).toList) :
    (bank n w).run on_ a b = if on_ then a else b := by
  apply Array.ext
  · simp [Bank.run,bank,hl]
  intro j _ hj
  have hj' : j < n := by rwa [← hl]
  have hm : (if on_ then a else b)[j] ∈ (if on_ then a else b).toList := by
    simp
  simp only [Bank.run,bank,List.getElem_toArray,List.getElem_map,List.getElem_range]
  apply bits_nat (hf _ hm)
  intro i hi
  rw [mux_bit _ _ (word_index hj' hi),append_left (by decide : 0 < 1),
    Nat.add_assoc 1 (n*w) (j*w+i),append_right,append_right,
    append_left (word_index hj' hi),append_right,values_at _ _ hi,values_at _ _ hi]
  cases on_ <;> simp_all only [Bool.false_eq_true,↓reduceIte,List.getD_eq_getElem?_getD,
    Array.getElem?_toList,Array.getElem?_eq_getElem,Option.getD_some]

theorem banks_lookup (g : Implementation) (κ : Nat) (names : List String) (b : String) :
    (banks g κ names).lookup b = if b ∈ names then
      some (bank (tableLength g κ b) ((width g {buf := b}).eval κ (g.sizeEnv κ))) else none := by
  let f := fun key => bank (tableLength g κ key) ((width g {buf := key}).eval κ (g.sizeEnv κ))
  suffices ∀ l : List String, (l.map fun a => (a,f a)).lookup b =
      (if b ∈ l then some (f b) else none) by
    simpa only [List.mem_eraseDups,banks,f] using this names.eraseDups
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : b = a
    · subst a; simp
    · simp [List.lookup_cons,ha,ih,show (b == a) = false by simpa using ha]

private theorem member_lookup {b : String} {v : Array Nat} (h : (s.map Prod.fst).Nodup)
    (hv : (b,v) ∈ s) : s.lookup b = some v := by
  induction s with
  | nil => contradiction
  | cons p s ih =>
    obtain ⟨a,x⟩ := p
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp hv with h'|h'
    · cases h'; simp
    · have he : b ≠ a := by
        rintro rfl
        exact h.1 (List.mem_map.mpr ⟨(b,v),h',rfl⟩)
      simp [List.lookup_cons,show (b == a) = false by simpa using he,ih h.2 h']

private theorem canonical (h : (s.map Prod.fst).Nodup) :
    (s.map Prod.fst).map (fun b => (b,(s.lookup b).getD #[])) = s := by
  rw [List.map_map]
  refine (List.map_congr_left (g := id) (l := s) ?_).trans (List.map_id s)
  rintro ⟨b,v⟩ hv
  simp [member_lookup h hv]

theorem commit_ok {names : List String} (hs : Bounded g κ e R s)
    (ht : Bounded g κ e (protect names s) t) (hnd : (g.buffers.map Buffer.name).Nodup)
    (on_ : Bool) :
    commit (banks g κ names) on_ t s = if on_ then t else s := by
  have nd : (s.map Prod.fst).Nodup := by rwa [hs.keys]
  let u := if on_ then t else s
  have hu : Bounded g κ e (protect names s) u := by
    unfold u
    split
    · exact ht
    · exact hs.pin names
  have nu : (u.map Prod.fst).Nodup := by rwa [hu.keys]
  change _ = u
  conv => rhs; rw [← canonical nu,hu.keys,← hs.keys,List.map_map]
  unfold commit
  apply List.map_congr_left
  rintro ⟨b,v⟩ hv
  have h := member_lookup nd hv
  simp only [Function.comp_apply,banks_lookup,Prod.mk.injEq,true_and]
  by_cases hb : b ∈ names
  · rw [ite_eq_left hb]
    have hex : (u.lookup b).isSome = true := by
      rw [List.lookup_isSome_iff]
      have m : b ∈ u.map Prod.fst := by rw [hu.keys,← hs.keys]; exact List.mem_map_of_mem hv
      obtain ⟨p,hp,he⟩ := List.mem_map.mp m
      exact ⟨p,hp,by simp [he]⟩
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hex
    have he : (if on_ then (t.lookup b).getD #[] else v) = z := by
      unfold u at hz
      cases on_
      · exact Option.some.inj (h.symm.trans hz)
      · simp only [ite_true] at hz ⊢
        rw [hz]; rfl
    obtain ⟨a,ha,hl,hf⟩ := hu.typed _ _ hz
    have hw := hu.widths _ (List.mem_of_find?_eq_some ha)
    rw [hz,Option.getD_some,← he]
    refine bank_run _ _ _ _ _ ?_ ?_
    · simp [he,tableLength,ha,hl]
    · simp only [he,width,ha,Option.map_some,Option.getD_some,← hw]
      exact hf
  · rw [ite_eq_right hb,hu.locked b hb,h]
    rfl

end SigabaNeo.Circuit.Direct.Compiler
