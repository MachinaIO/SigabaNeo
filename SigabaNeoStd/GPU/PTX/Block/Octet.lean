import SigabaNeoStd.GPU.PTX.Block.WarpSegment
import SigabaNeoStd.GPU.PTX.Block.Shuffle

/-! Ballots and indexed shuffles on the four disjoint groups of eight lanes
in a warp. A vote has no payload outside its mask. An indexed shuffle must
also prove that its effective source lane belongs to the group. -/

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

section Geometry

variable {n : ℕ} {P : Machine (Threads n)} {c : Fin n} {w : Fin 8} {g : Fin 4}

def octetOf (c : Fin n) (w : Fin 8) (g : Fin 4) (t : Threads n) : Prop :=
  warpOf c w t ∧ t.2.val % 32 / 8 = g.val

theorem Geometry.octetMember (d : Geometry P) {t : Threads n} (h : octetOf c w g t)
    (u : Threads n) : part P (.exchange .octet) t u ↔ octetOf c w g u := by
  obtain ⟨⟨a,b⟩,j⟩ := h
  simp only [part,Scope.width,reduceCtorEq,false_or,d.cta,d.tid,a,Fin.val_inj,octetOf,warpOf]
  omega

theorem octetCover (d : Geometry P) : Cover P (octetOf c w g) .octet := by
  refine ⟨?_,fun _ h => d.octetMember h,?_⟩
  · refine ⟨(c,⟨32*w.val+8*g.val,by omega⟩),⟨rfl,?_⟩,?_⟩ <;> dsimp <;> omega
  · intro t ht k hk
    have hj := ht.2
    simp only [Span.includes,Env.lane,d.tid] at hk
    refine ⟨(c,⟨32*w.val+k.val,by omega⟩),⟨⟨rfl,?_⟩,?_⟩,?_⟩
    · dsimp;omega
    · dsimp;omega
    · apply Fin.ext
      simp only [Env.lane,d.tid]
      omega

theorem warpOctets {R W : Loc → Prop} {x y : State (Threads n)}
    (rd wr : Fin 4 → Loc → Prop)
    (inputs : ∀ i l, rd i l → R l)
    (outputs : ∀ l, W l ↔ ∃ i, wr i l)
    (free : ∀ i j l, wr i l → rd j l ∨ wr j l → i = j)
    (go : ∀ i, Spec P (octetOf c w i) 1 (rd i) (wr i) x y)
    (idle : ∀ t, warpOf c w t → Waiting P 1 t (y.thread t)) :
    Spec P (warpOf c w) 1 R W x y := by
  have parts : Partition (warpOf c w) R W (octetOf c w) rd wr :=
    ⟨fun t => ⟨fun h => ⟨⟨t.2.val % 32 / 8,by omega⟩,h,rfl⟩,fun ⟨_,h⟩ => h.1⟩,
      fun _ _ _ a b => Fin.ext (a.2.symm.trans b.2),inputs,outputs,free⟩
  exact Spec.parallel parts go idle

end Geometry

namespace Warp

/-- A single simultaneous snapshot, with no offers from the other groups. -/
def sendAt (g : Fin 4) (pc : ℕ) (x : Value) : Offers :=
  fun k => if k.val / 8 = g.val then some ⟨pc,x k⟩ else none

variable {e : Env Reg Loc} {s : Thread} {pc : ℕ} {ρ : Bank} {g : Fin 4}
  {d p a b c m : Reg} {x bv cv mask : Value}

theorem sendAt.ok (g : Fin 4) (x : Value) (hs : s.pc = pc) :
    MeetOk s (sendAt g pc x) = true := by
  simp only [MeetOk,Offers.all,List.all_eq_true]
  intro k _
  by_cases hk : k.val / 8 = g.val <;> simp [sendAt,hk,hs]

theorem sendAt.absent (x : Value) (hg : e.lane.val / 8 = g.val) :
    ∀ k, ¬ Span.octet.includes e.lane k → sendAt g pc x k = none := by
  intro k hk
  simp only [Span.includes,hg] at hk
  simp [sendAt,hk]

theorem octetBallot {neg : Bool} (hg : e.lane.val / 8 = g.val)
    (h : Holds e s pc ρ)
    (hc : e.code[pc]? = some (none,.vote .ballot d (.reg a) neg (.reg m)))
    (hx : find ρ a = some x) (hm : find ρ m = some mask)
    (hf : mask e.lane % 2^32 = Span.octet.mask e.lane) :
    let o := sendAt g pc (predicate x neg)
    ∃ z, Exchange .octet e s o z ∧ Holds e z (pc+1) ((d,fun _ => voteOf .ballot o)::ρ) := by
  intro o
  have hz := (h.set d (fun _ => voteOf .ballot o)).resume
  refine ⟨_,⟨h.safe,?_,sendAt.absent _ hg,?_,?_⟩,hz⟩
  · rw [reached,h.line,hc]
    simp only [TState.val,h.get _ _ hm,Option.map_some]
    exact congrArg some hf
  · simp [offered,h.line,hc,TState.val,h.get _ _ hx,o,sendAt,predicate,hg]
  · have ok : MeetOk s o = true := sendAt.ok g _ h.line
    simp [exchangeStep,octetStep,guard,h.line,hc,ok]

theorem octetShuffle (hg : e.lane.val / 8 = g.val) (h : Holds e s pc ρ)
    (hc : e.code[pc]? = some (none,.shfl .idx d p (.reg a) (.reg b) (.reg c) (.reg m)))
    (hx : find ρ a = some x) (hb : find ρ b = some bv)
    (hv : find ρ c = some cv) (hm : find ρ m = some mask)
    (hf : mask e.lane % 2^32 = Span.octet.mask e.lane)
    (src : (select .idx bv cv e.lane).1 % 32 / 8 = g.val) :
    ∃ z, Exchange .octet e s (sendAt g pc (payload x)) z ∧ Holds e z (pc+1)
      ((p,valid .idx bv cv)::(d,shuffled .idx x bv cv)::ρ) := by
  have hz := ((h.set d (shuffled .idx x bv cv)).set p (valid .idx bv cv)).resume
  refine ⟨_,⟨h.safe,?_,sendAt.absent _ hg,?_,?_⟩,hz⟩
  · rw [reached,h.line,hc]
    simp only [TState.val,h.get _ _ hm,Option.map_some]
    exact congrArg some hf
  · simp [offered,h.line,hc,TState.val,h.get _ _ hx,sendAt,payload,hg]
  · have ok := sendAt.ok g (payload x) h.line
    simp only [exchangeStep,octetStep,h.line,hc,ok,TState.val,h.get _ _ hb,h.get _ _ hv]
    unfold select at src
    simp [guard,sendAt,src,shuffled,valid,select]
    rfl

end Warp
end PtxSym.Block
