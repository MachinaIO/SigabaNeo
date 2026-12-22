import ExpLUT.HelperFill

/-! Private-memory execution of the complete multiply-accumulate loop. Every read uses the current overlay. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Helper
open Switch (Tower unroll Gives)


variable {p : Lane} {h : Heap} {m : Bytes} {u : ByteMemory} {i j k n : Nat}

private theorem gather (ok : p.Ready) (st : Stable h u m) (hk : k < 6*p.L) (hj : j < p.L)
    (row : Scratch p m k (16*j)) (len : i+n = 16) :
    Walk p h u m (unroll (p.gatherAt k j) i n) m := by
  induction n generalizing i with
  | zero => exact .nil st
  | succ n ih =>
    have eq : ExpLUT.address (p.addr k j).digit (8*i) = depot+8*(2*words p.L+(16*j+i)) := by
      simp [Lane.addr,ExpLUT.address,ofInt,depot,Switch.depot,bytes,Switch.bytes,words,Switch.words]
      rcases ok.shape with hl|hl <;> omega
    have size : 16*j+i < words p.L := by unfold words Switch.words; omega
    have atSlot := row.2.1 _ size
    rw [Lane.reduced,ite_eq_left (by omega),show (16*j+i)/16 = j by omega,
      show (16*j+i)%16 = i by omega] at atSlot
    have good := helper_good ok hk hj
    have bound : p.digit k j i < B := (good.right i (by omega)).trans (good.small.trans (by decide))
    have run := helper_private_read h (by omega) bound atSlot
    rw [unroll,Lane.gatherAt,Lane.touch,Mac.Node.events]
    simp only [Mac.Field.access,Mac.Field.base,Mac.Field.off,Mac.Addr.atBase,eq,List.cons_append,List.nil_append]
    exact .next st run (ih (by omega))

private theorem saveAll (ok : p.Ready) (st : Stable h u m) (hj : j < p.L)
    (row : Scratch p m k (16*j+i)) (len : i+n = 16) :
    ∃ t, Walk p h u m (unroll (p.saveAt k j) i n) t ∧ Stable h u t ∧ Scratch p t k (16*(j+1)) := by
  induction n generalizing i m with
  | zero =>
    rw [show 16*j+i = 16*(j+1) by omega] at row
    exact ⟨m,.nil st,st,row⟩
  | succ n ih =>
    have eq : ExpLUT.address (p.addr k j).dest (8*i) = depot+8*(16*j+i) := by
      simp [Lane.addr,ExpLUT.address,ofInt,depot,Switch.depot]
      rcases ok.shape with h|h <;> omega
    have prev : ExpLUT.address ((p.addr k j).atBase .acc) (8*i) = depot+8*(words p.L+(16*j+i)) := by
      simp [Mac.Addr.atBase,Lane.addr,ExpLUT.address,ofInt,depot,Switch.depot,AluOp.apply,
        words,Switch.words,bytes,Switch.bytes]
      rcases ok.shape with h|h <;> omega
    have room : 16*j+i < words p.L := by unfold words Switch.words; omega
    have atSlot := row.1 _ room
    have word (b : Nat) : p.word b (16*j+i) = p.total b j i := by
      rw [Lane.word,ite_eq_left (by omega),show (16*j+i)/16 = j by omega,show (16*j+i)%16 = i by omega]
    rw [word] at atSlot
    have q := ok.modulus _ hj
    have read := helper_private_read h (by omega)
      ((helper_total ok k hj i).trans (by unfold B; omega)) atSlot
    obtain ⟨s,run,next,put⟩ := helper_put (p := p) (i := 16*j+i) st (by omega) ((p.row k j).out i)
    have step : Scratch p s k (16*j+(i+1)) := by
      refine ⟨fun a ha => put.2 _ _ (by omega) (row.1 a ha),
        fun a ha => put.2 _ _ (by omega) (row.2.1 a ha),?_⟩
      intro a ha
      by_cases same : a = 16*j+i
      · subst a
        rw [ite_eq_left (by omega),word]
        exact put.1
      · simp only [show (16*j+(i+1)) = 16*j+i+1 by omega,show (a < 16*j+i+1) = (a < 16*j+i) by
          exact propext (by omega)]
        exact put.2 _ _ (by omega) (row.2.2 a ha)
    obtain ⟨t,walk,last,out⟩ := ih next step (by omega)
    rw [unroll,Lane.saveAt]
    simp only [Lane.touch,Mac.Node.events,Mac.Field.access,Mac.Field.base,Mac.Field.off,prev,eq,
      List.cons_append,List.nil_append]
    exact ⟨t,.next st read (.next st run walk),last,out⟩

private theorem rounds (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (hk : k < 6*p.L) (len : j+n = p.L) (row : Scratch p m k (16*j)) :
    ∃ t, Runs p h m (unroll (p.round k) j n) t ∧ Stable h u t ∧ Scratch p t k (16*p.L) := by
  induction n generalizing j m with
  | zero =>
    rw [Nat.add_zero] at len
    subst j; exact ⟨m,Runs.nil _ _ _,st,row⟩
  | succ n ih =>
    have hj : j < p.L := by omega
    have first := gather ok st hk hj row (i := 0) (n := 16) rfl
    obtain ⟨s,write,next,step⟩ := saveAll ok st hj (i := 0) (n := 16) row rfl
    have run := helper_order ok data hk hj (first.append write)
    obtain ⟨t,more,last,out⟩ := ih next (by omega) step
    exact ⟨t,run.append more,last,out⟩

private theorem reload (ok : p.Ready) (h : Heap) (row : Scratch p m k (16*p.L))
    (len : i+n = words p.L) : Runs p h m (unroll (p.reloadAt k) i n) m := by
  induction n generalizing i with
  | zero => exact Runs.nil _ _ _
  | succ n ih =>
    have hi := (helper_perm (show i < words p.L by omega)).1
    have slot := row.2.2 _ hi
    rw [show (if perm p.L i < 16*p.L then p.word (k+1) (perm p.L i) else 0) =
        p.word (k+1) (perm p.L i) by unfold Lane.word; split <;> rfl] at slot
    exact (helper_private_read h (by omega) (helper_bound ok _ _) slot).append (ih (by omega))

private theorem iterations (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (len : k+n = 6*p.L) (saved : Saved p m k) :
    ∃ t, Runs p h m (unroll p.iter k n) t ∧ Stable h u t := by
  induction n generalizing k m with
  | zero => exact ⟨m,Runs.nil _ _ _,st⟩
  | succ n ih =>
    have hk : k < 6*p.L := by omega
    obtain ⟨a,start,sa,work⟩ := helper_start_work ok data st hk saved
    obtain ⟨b,towers,sb,row⟩ := rounds ok data sa hk (j := 0) (n := p.L) (by omega) work
    have read := reload ok h row (i := 0) (n := words p.L) (by omega)
    obtain ⟨c,copy,sc,done⟩ := helper_copy_work sb p k
    obtain ⟨t,more,last⟩ := ih sc (by omega) done
    exact ⟨t,(((start.append towers).append read).append copy).append more,last⟩

end Helper
open Helper
open Switch (unroll)

theorem helper_private {p : Lane} {h : Heap} {m : Bytes} {u : ByteMemory}
    (ok : p.Ready) (data : Resident p u) (st : Stable h u m) :
    ∃ t, Runs p h m (unroll p.zero 0 (Helper.words p.L) ++ unroll p.iter 0 (6*p.L)) t ∧
      Stable h u t := by
  obtain ⟨r,init,fresh,saved⟩ := helper_initialize p st
  obtain ⟨t,run,last⟩ := Helper.iterations ok data fresh (n := 6*p.L) (by omega) saved
  exact ⟨t,init.append run,last⟩

#print axioms helper_private
end ExpLUT
