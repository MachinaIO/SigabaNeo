import ExpLUT.HelperOrder
import ExpLUT.HelperCopy

/-! Three disjoint arrays in the private depot. Writes preserve every slot outside the written range. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Helper
open Switch (Tower unroll Gives)


variable {p : Lane} {h : Heap} {m : Bytes} {u : ByteMemory} {i j k n : Nat}

def Saved (p : Lane) (m : Bytes) (k : Nat) :=
  ∀ a < words p.L, Holds p m (words p.L+a) (p.word k a)

def Scratch (p : Lane) (m : Bytes) (k n : Nat) :=
  Saved p m k ∧
  (∀ a < words p.L, Holds p m (2*words p.L+a) (p.reduced k a)) ∧
  ∀ a < words p.L, Holds p m a (if a < n then p.word (k+1) a else 0)

private theorem fill (st : Stable h u m) (len : i+n = words p.L)
    (base : Nat) (v : Nat → Nat) (f : Nat → List Access)
    (put : ∀ a < words p.L, ∀ r, Stable h u r →
      ∃ t, Runs p h r (f a) t ∧ Stable h u t ∧ Put p r t (base+a) (v a)) :
    ∃ t, Runs p h m (unroll f i n) t ∧ Stable h u t ∧
      (∀ a < words p.L, i ≤ a → Holds p t (base+a) (v a)) ∧
      ∀ a w, (a < base+i ∨ base+words p.L ≤ a) → Holds p m a w → Holds p t a w := by
  induction n generalizing i m with
  | zero => exact ⟨m,Runs.nil _ _ _,st,fun _ _ _ => by omega,fun _ _ _ h => h⟩
  | succ n ih =>
    obtain ⟨r,run,s,slots⟩ := put i (by omega) _ st
    obtain ⟨t,more,last,written,same⟩ := ih (i := i+1) s (by omega)
    refine ⟨t,run.append more,last,?_,?_⟩
    · intro a ha le
      by_cases eq : a = i
      · subst a; exact same _ _ (by omega) slots.1
      · exact written a ha (by omega)
    · intro a w out old
      exact same _ _ (by omega) (slots.2 _ _ (by omega) old)

private theorem coefficients (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (hk : k < 6*p.L) (len : i+n = 16) :
    Runs p h m (unroll (p.coeffAt k) i n) m := by
  induction n generalizing i with
  | zero => exact Runs.nil _ _ _
  | succ n ih =>
    have mods : Runs p h m (p.moduli k i) m := by
      unfold Lane.moduli
      split
      · suffices ∀ l : List Nat, (∀ a ∈ l, a < p.L) → Runs p h m (l.map p.mod) m from
          this _ (fun _ h => List.mem_range.mp h)
        intro l
        induction l with
        | nil => exact fun _ => Runs.nil _ _ _
        | cons j l ih =>
          intro small
          exact (helper_mod ok data st (small j (by simp))).append
            (ih fun a h => small a (by simp [h]))
      · exact Runs.nil _ _ _
    exact (helper_mat ok data st hk (show i < 16 by omega)).append (mods.append (ih (by omega)))

end Helper
open Helper
open Switch (unroll)
variable {p : Lane} {h : Heap} {m : Bytes} {u : ByteMemory} {k : Nat}

theorem helper_initialize (p : Lane) (st : Stable h u m) :
    ∃ n, Runs p h m (unroll p.zero 0 (Helper.words p.L)) n ∧ Stable h u n ∧ Saved p n 0 := by
  obtain ⟨n,run,stable,init,_⟩ := Helper.fill (p := p) (n := Helper.words p.L) (i := 0)
    st (by omega) (Helper.words p.L) (fun _ => 0) p.zero (by
      intro a ha r stable
      have eq : p.zero a = Switch.clearAt (Helper.words p.L+a) := by
        unfold Lane.zero Switch.clearAt
        rw [show depot+bytes p.L+8*a = depot+8*(Helper.words p.L+a) by
          unfold bytes Switch.bytes Helper.words Switch.words; omega]
      rw [eq]; exact helper_clear stable (by omega))
  refine ⟨n,run,stable,?_⟩
  intro a ha
  simpa [Lane.word,Lane.total] using init a ha (by omega)

theorem helper_start_work (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (hk : k < 6*p.L) (saved : Saved p m k) :
    ∃ t, Runs p h m ([p.mod (p.limb k)] ++ unroll (p.coeffAt k) 0 16 ++
      unroll (p.storeDigit k) 0 (Helper.words p.L) ++ unroll Switch.clearAt 0 (Helper.words p.L)) t ∧
      Stable h u t ∧ Scratch p t k 0 := by
  have md := helper_mod ok data st (helper_sizes ok hk).2.2.1
  have coeff := Helper.coefficients ok data st hk (i := 0) (n := 16) rfl
  obtain ⟨r,run,fresh,digits,frame⟩ := Helper.fill (p := p) (n := Helper.words p.L) (i := 0)
    st (by omega) (2*Helper.words p.L) (p.reduced k) (p.storeDigit k) (by
      intro a ha r stable
      unfold Lane.storeDigit
      rw [show depot+2*bytes p.L+8*a = depot+8*(2*Helper.words p.L+a) by
        unfold bytes Switch.bytes Helper.words Switch.words; omega]
      exact helper_put stable (by omega) _)
  obtain ⟨t,wipe,last,zeros,same⟩ := Helper.fill (p := p) (n := Helper.words p.L) (i := 0)
    fresh (by omega) 0 (fun _ => 0) Switch.clearAt (by
      intro a ha r stable
      rw [Nat.zero_add]
      exact helper_clear stable (by omega))
  refine ⟨t,((md.append coeff).append run).append wipe,last,?_,?_,?_⟩
  · intro a ha
    exact same _ _ (by omega) (frame _ _ (by omega) (saved a ha))
  · intro a ha
    exact same _ _ (by omega) (digits a ha (by omega))
  · intro a ha
    simpa using zeros a ha (by omega)

theorem helper_copy_work (st : Stable h u m) (p : Lane) (k : Nat) :
    ∃ n, Runs p h m (unroll (p.copyAt k) 0 (Helper.words p.L)) n ∧ Stable h u n ∧ Saved p n (k+1) := by
  obtain ⟨n,run,last,out,_⟩ := Helper.fill (p := p) (n := Helper.words p.L) (i := 0)
    st (by omega) (Helper.words p.L) (p.word (k+1)) (p.copyAt k) (by
      intro a ha r stable
      unfold Lane.copyAt
      rw [show depot+bytes p.L+8*a = depot+8*(Helper.words p.L+a) by
        unfold bytes Switch.bytes Helper.words Switch.words; omega]
      exact helper_put stable (by omega) _)
  exact ⟨n,run,last,fun a ha => out a ha (by omega)⟩

#print axioms helper_initialize
#print axioms helper_start_work
#print axioms helper_copy_work
end ExpLUT
