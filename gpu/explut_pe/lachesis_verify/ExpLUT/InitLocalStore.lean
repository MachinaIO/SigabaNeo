import ExpLUT.InitLocal

/-! Private copy-out in KeyGen. Private writes preserve named parameters
and all heap cells, including the distinction between stored and initial
bytes. The model below also tracks the written private bytes. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Local
variable {l : Lane} {m : Bytes} {r : RF} {base off ptr d x v : Nat}

structure Same (h : Heap) (m u : Bytes) : Prop where
  fresh : Fresh u
  stored : Replay.stored h u = Replay.stored h m
  snapshot : Replay.snapshot h u = Replay.snapshot h m

theorem Same.trans {h : Heap} {u z : Bytes} (f : Same h m u) (g : Same h u z) : Same h m z :=
  ⟨g.fresh,g.stored.trans f.stored,g.snapshot.trans f.snapshot⟩

theorem push (l : Lane) {a k : Nat} (fr : Fresh m) (v : Nat) :
    let z := writeLE m (l.chunk a k) v
    Same l.h m z ∧ ∀ x, z[l.byte x]? =
      if a ≤ x ∧ x < a+k then some (byteOf v (x-a)) else m[l.byte x]? := by
  induction k generalizing m a v with
  | zero =>
    refine ⟨⟨fr,rfl,rfl⟩,?_⟩
    intro x
    rw [ite_eq_right (by omega)]; rfl
  | succ k ih =>
    have chunk : l.chunk a (k+1) = l.byte a :: l.chunk (a+1) k := by
      rw [Lane.chunk,Lane.chunk,List.range_succ_eq_map,List.map_cons,List.map_map]
      simp [Function.comp_def,Nat.add_assoc,Nat.add_comm 1]
    have low : (⟨v%256,Nat.mod_lt _ (by decide)⟩ : Fin 256) = byteOf v 0 := by
      apply Fin.ext
      simp [byteOf,bits]
    let u := m.insert (l.byte a) (byteOf v 0)
    have same : Same l.h m u := by
      have sto : stored l.h u = stored l.h m := by
        funext x
        cases loc : location l.h x with
        | none => simp [stored,loc]
        | some b =>
          obtain ⟨z,j,t,rfl,_⟩ := replay_location loc
          simp [stored,loc,u,Lane.byte,Std.HashMap.getElem?_insert]
      refine ⟨?_,sto,by unfold Replay.snapshot; rw [sto]⟩
      intro name j
      simp [u,Lane.byte,privatePlace,Std.HashMap.getElem?_insert,fr name j]
    obtain ⟨valid,atx⟩ := ih (a := a+1) same.fresh (v/256)
    rw [chunk,writeLE,low]
    refine ⟨same.trans valid,?_⟩
    intro x
    rw [atx]
    split
    next hx =>
      rw [ite_eq_left (by omega),show x-a = x-(a+1)+1 by omega]
      congr 1
      apply Fin.ext
      change v/256 / 2^(8*(x-(a+1))) % 2^8 = v / 2^(8*(x-(a+1)+1)) % 2^8
      rw [Nat.div_div_eq_div_mul,Nat.mul_succ,Nat.add_comm (8*(x-(a+1))),pow_add]
      rfl
    next hx =>
      by_cases he : a = x
      · subst x; simp [u]
      · rw [ite_eq_right (by omega)]
        simp [u,Lane.byte,Std.HashMap.getElem?_insert,he]

private theorem storeOne {w : World} {f : Replay.Frame} {ls₀ : List Loc} {n : Nat}
    (val : (f.view w.e).val w.e (.disp ptr 64 off) = some x)
    (loc : w.e.elems (.sp .local) 8 1 x = some [ls₀])
    (src : regs w f d = some v) (small : v < B)
    (fetch : w.e.code[f.pc]? = some (none,.st .weak (.sp .local) 8 (.disp ptr 64 off) [.reg d]))
    (ok : w.allow (.acc ⟨ls₀,.write .weak v⟩) = true) :
    run w (n+1) f = run {w with m := writeLE w.m ls₀ v} n f.adv := by
  unfold run
  rw [Checked.drive,List.getElem?_toArray,fetch]
  have issue : ∃ q, Replay.issue w.e w.init w.m f none
      (.st .weak (.sp .local) 8 (.disp ptr 64 off) [.reg d]) = some q ∧
      q.out = ⟨[[.acc ⟨ls₀,.write .weak v⟩]],[]⟩ ∧ q.next = f.adv := by
    rw [Replay.issue]
    have data : [Src.reg d].mapM (TState.val w.e (f.view w.e)) = some [v] := by
      change (f.view w.e).regs d = some v at src
      simp [TState.val,src]
    have rem : v % 18446744073709551616 = v := Nat.mod_eq_of_lt small
    split
    · grind only
    next p h =>
      have hp := Option.some.inj (h.symm.trans val)
      subst p
      simp only [List.length_cons,List.length_nil]
      split
      next ls vs hl hv =>
        have el := Option.some.inj (hl.symm.trans loc)
        have ev := Option.some.inj (hv.symm.trans data)
        subst ls vs
        simp [rem]
      · grind only
  obtain ⟨q,hq,hout,next⟩ := issue
  simp [hq,hout,next,ok,publish,event,done]



theorem store {f : Replay.Frame} {j : Nat}
    (addr : regs (l.w m) f ptr = some (786432+base))
    (al : base%8 = 0) (room : base+8*j+8 ≤ l.a.bytes) (fr : Fresh m)
    (src : regs (l.w m) f d = some v) (small : v < B)
    (fetch : l.body[f.pc]? = some (none,.st .weak (.sp .local) 8 (.disp ptr 64 (↑(8*j))) [.reg d])) :
    ∃ u, Same l.h m u ∧
      (∀ x, u[l.byte x]? = if base+8*j ≤ x ∧ x < base+8*j+8 then
         some (byteOf v (x-(base+8*j))) else m[l.byte x]?) ∧
      ∀ n, run (l.w m) (n+1) f = run (l.w u) n f.adv := by
  have loc := word l m room (by simp [Nat.add_mod,al])
  have val := disp (w := l.w m) (f := f) addr (Nat.add_assoc _ _ (8*j)) (by have := bound l.a; omega)
  obtain ⟨same,bytes⟩ := push l (a := base+8*j) (k := 8) fr v
  refine ⟨_,same,bytes,fun n => ?_⟩
  have he : (l.w m).e.code = l.body := rfl
  rw [← he] at fetch
  have hh := storeOne (w := l.w m) (f := f) (ptr := ptr) (d := d) (n := n) (off := 8*j)
    (v := v) (x := 786432+(base+8*j)) (ls₀ := l.chunk (base+8*j) 8) val loc src small fetch
    (accept l m _ _).2
  rw [rebase] at hh
  exact hh

def ascend (ptr d j : Nat) : Nat → Code
  | 0 => []
  | k+1 => (none,.ld .weak (.sp .local) 8 [d+j] (.disp ptr 64 (↑(8*j)))) :: ascend ptr d (j+1) k

def save (ptr : Nat) (src : Nat → Nat) (j : Nat) : Nat → Code
  | 0 => []
  | k+1 =>
    (none,.st .weak (.sp .local) 8 (.disp ptr 64 (↑(8*j))) [.reg (src j)]) :: save ptr src (j+1) k

theorem ascend_length (ptr d j k : Nat) : (ascend ptr d j k).length = k := by
  induction k generalizing j <;> simp_all [ascend]

theorem ascend_ok {n j k : Nat} {vs : Nat → Nat}
    (addr : r ptr = some (786432+base)) (al : base%8 = 0) (room : base+8*n ≤ l.a.bytes)
    (mem : l.resident m base n vs) (low : ptr < d) (len : j+k = n) :
    ∃ s, Block (l.w m) r (ascend ptr d j k) s ∧ Below r s (d+j) ∧
      ∀ t, j ≤ t → t < n → s (d+t) = some (vs t) := by
  induction k generalizing j r with
  | zero => exact ⟨r,Block.nil,fun _ _ => rfl,by intros; omega⟩
  | succ k ih =>
    have head := read (d := d+j) addr al room mem (by omega : j < n)
    obtain ⟨s,tail,keep,rest⟩ := ih (j := j+1) (r := put r (d+j) (vs j))
      ((put_lt _ _ (by omega)).trans addr) (by omega)
    refine ⟨s,Block.cons head tail,fun i hi => (keep _ (by omega)).trans (put_lt _ _ hi),?_⟩
    intro t lo hi
    by_cases eq : t = j
    · subst t
      rw [keep (d+j) (by omega),put_same]
    exact rest t (by omega) hi

theorem save_ok {n j k : Nat} {vs src : Nat → Nat} {f : Replay.Frame} {tail : Code}
    (addr : regs (l.w m) f ptr = some (786432+base))
    (al : base%8 = 0) (room : base+8*n ≤ l.a.bytes) (fr : Fresh m)
    (live : ∀ t < n, regs (l.w m) f (src t) = some (vs t) ∧ vs t < B)
    (len : j+k = n)
    (prev : l.resident m base j vs)
    (code : l.body.drop f.pc = save ptr src j k ++ tail) :
    ∃ u, ∃ g : Replay.Frame, Same l.h m u ∧ l.resident u base n vs ∧
      regs (l.w u) g = regs (l.w m) f ∧ g.pc = f.pc+k ∧ l.body.drop g.pc = tail ∧
      ∀ fuel, run (l.w m) (fuel+k) f = run (l.w u) fuel g := by
  induction k generalizing m f j with
  | zero =>
    rw [Nat.add_zero] at len
    subst j
    exact ⟨m,f,⟨fr,rfl,rfl⟩,prev,rfl,rfl,code,fun _ => rfl⟩
  | succ k ih =>
    rw [save,List.cons_append] at code
    obtain ⟨fetch,next⟩ := access code
    obtain ⟨word,small⟩ := live j (by omega)
    obtain ⟨u,same,bytes,exec⟩ := store (l := l) (m := m) (f := f) (j := j) (base := base)
      addr al (by omega) fr word small fetch
    have mem : l.resident u base (j+1) vs := by
      intro t ht
      refine ⟨(live t (by omega)).2,fun b hb => ?_⟩
      rw [bytes]
      by_cases eq : t = j
      · subst t; rw [ite_eq_left (by omega),show base+8*j+b-(base+8*j) = b by omega]
      rw [ite_eq_right (by omega)]
      exact (prev t (by omega)).2 b hb
    obtain ⟨z,g,end',saved,rg,pg,body,path⟩ := ih (m := u) (f := f.adv)
      (j := j+1) addr same.fresh live (by omega) mem next
    refine ⟨z,g,same.trans end',saved,rg,?_,body,fun fuel => ?_⟩
    · rw [pg]; change f.pc+1+k = _; omega
    rw [← Nat.add_assoc,exec,path]

end Local
end ExpLUT.InitPTX
