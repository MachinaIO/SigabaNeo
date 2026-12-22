import ExpLUT.InitMix

/-! The complete per-coefficient addition followed by publication. The proof
retains the initial array until the very last load, as in the in-place CUDA
paths. There is no assumption about replay, store acceptance or a poststate. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Mix
variable {a : Mix} {l : Lane} {m : Bytes} {base j k : Nat} {x y q : Nat → Nat} {r s : RF}

theorem length (a : Mix) (j k : Nat) : (a.code j k).length ≤ 6*k := by
  induction k generalizing j with
  | zero => simp [code]
  | succ k ih =>
    have := ih (j+1)
    rw [code,List.length_append]
    have le : (a.step j).length ≤ 6 := by
      unfold step setup reduce
      split <;> simp
    omega

theorem loop (data : a.Inputs l m base x y q) (live : a.Live l base x q r)
    (len : j+k = a.count) (ready : j < a.count → a.LoadedQ q j r)
    (prev : ∀ t < j, r (a.last t) = some (result x y q t)) :
    ∃ s, Block (l.w m) r (a.code j k) s ∧
      a.Live l base x q s ∧ ∀ t < a.count, s (a.last t) = some (result x y q t) := by
  induction k generalizing r j with
  | zero =>
    rw [Nat.add_zero] at len
    subst j
    exact ⟨_,Block.nil,live,prev⟩
  | succ k ih =>
    have hj : j < a.count := by omega
    obtain ⟨s,block,below,qlo,hq,out⟩ := one data live (ready hj) hj
    have live' := live.keep data.safe (s := s) fun z hz =>
      below z (Nat.lt_of_lt_of_le hz (a.geom j).1)
    have prev' : ∀ t < j+1, s (a.last t) = some (result x y q t) := by
      intro t ht
      by_cases eq : t = j
      · subst t; exact out
      have lt : t < j := by omega
      exact (below _ (Nat.lt_of_lt_of_le (a.geom t).2.2.1
        (a.mono (by omega : t+1 ≤ j)))).trans (prev _ lt)
    obtain ⟨u,tail,done,cells⟩ := ih live' (by omega : j+1+k = a.count)
      (fun next => following live' data.safe next qlo hq) prev'
    exact ⟨u,block.append tail,done,cells⟩

def fragment (a : Mix) := a.code 0 a.count ++ a.port.stores 0 a.count

theorem publish {f : Replay.Frame} {tail : Code}
    (data : a.Inputs l m base x y q) (fr : Fresh m)
    (live : a.Live l base x q (regs (l.w m) f))
    (code : l.body.drop f.pc = a.fragment ++ tail) :
    ∃ u, ∃ g : Replay.Frame, Fresh u ∧ g.pc = f.pc+(a.code 0 a.count).length+a.count ∧
      l.body.drop g.pc = tail ∧
      stored l.h u = paint (base+a.off) (result x y q) 0 a.count (stored l.h m) ∧
      snapshot l.h u = paint (base+a.off) (result x y q) 0 a.count (snapshot l.h m) ∧
      ∀ n, run (l.w m) (n+a.count+(a.code 0 a.count).length) f = run (l.w u) n g := by
  obtain ⟨s,block,final,values⟩ := loop data live (Nat.zero_add a.count)
    (initial live data.safe) (by simp)
  rw [fragment,List.append_assoc] at code
  obtain ⟨g,rg,pc,rest,replay⟩ := block f _ rfl code
  have last : ∀ j, 0 ≤ j → j < a.port.count →
      regs (l.w m) g (a.port.src j) = some (result x y q j) ∧ result x y q j < B := by
    intro j _ hj
    obtain ⟨lt,_,fit⟩ := data.bounds j hj
    exact ⟨(congrFun rg _).trans (values j hj),
      Nat.lt_trans (Nat.mod_lt _ (by omega : 0 < q (j/16))) (by omega)⟩
  obtain ⟨u,z,fr',pc',end',_,sto,snap,store⟩ := store_seq (l := l) (f := g) (p := a.port)
    (m := m) (v := result x y q) (base := base) data.slot fr
    ((congrFun rg a.ptr).trans final.dest) (Nat.zero_add a.count) last rest
  refine ⟨u,z,fr',by rw [pc',pc],end',sto,snap,fun n => ?_⟩
  rw [replay,store]

theorem finish {f : Replay.Frame} {tail : Code} {fuel : Nat}
    (data : a.Inputs l m base x y q) (fr : Fresh m)
    (live : a.Live l base x q (regs (l.w m) f))
    (code : l.body.drop f.pc = a.fragment ++ (none,.exit) :: tail)
    (room : 7*a.count < fuel) :
    ∃ u g, run (l.w m) fuel f = some ⟨g,u⟩ ∧ g.pc = l.body.length ∧ Fresh u ∧
      stored l.h u = paint (base+a.off) (result x y q) 0 a.count (stored l.h m) ∧
      snapshot l.h u = paint (base+a.off) (result x y q) 0 a.count (snapshot l.h m) := by
  obtain ⟨u,g,fresh,_,rest,sto,snap,replay⟩ := publish data fr live code
  have := a.length 0 a.count
  let n := fuel-((a.code 0 a.count).length+a.count+1)
  specialize replay (n+1)
  rw [show n+1+a.count+(a.code 0 a.count).length = fuel by unfold n; omega] at replay
  exact ⟨u,_,replay.trans (leave (w := l.w u) (f := g) (access rest).1 rfl),rfl,fresh,sto,snap⟩

end Mix
end ExpLUT.InitPTX
