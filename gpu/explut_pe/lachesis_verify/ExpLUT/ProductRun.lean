import ExpLUT.ProductNTT

/-! Proof by typed register dependencies of both production peMul transforms. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace ProductNTT
open Switch (Tower unroll Gives)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


private theorem advanced {p : Params} (hj : p.j < 7) (hr : p.ring+16000 ≤ B)
    {n : Nat} (hn : n ≤ 512) :
    AluOp.apply (.add 64) [p.ring,AluOp.apply (.mulWide 32 true) [p.j,n]] = p.ring+n*p.j := by
  have h := Nat.mul_le_mul hn (show p.j ≤ 7 by omega)
  have eq : AluOp.apply (.mulWide 32 true) [p.j,n] = n*p.j := by
    change ofInt 64 (toInt 32 p.j * toInt 32 n) = _
    rw [show toInt 32 p.j = ↑p.j by unfold toInt; split <;> omega,
      show toInt 32 n = ↑n by unfold toInt; split <;> omega,mul_comm,← Int.natCast_mul]
    unfold ofInt; omega
  rw [eq]
  unfold B at hr
  exact Nat.mod_eq_of_lt (by omega : p.ring+n*p.j < 2^64)

private theorem one {s : S} {t : Tower} {p : Params} {d : Nat} {c : Spec} {g : Node}
    (good : t.Good) (hj : p.j < 7) (hr : p.ring+16000 ≤ B) (ok : g.valid)
    (haveRegs : Known p t s (g.needs c)) (below : Before d (g.needs c)) :
    Gives s d (g.body c d) (g.events c p t) (fun u => Known p t u (g.writes d)) := by
  intro e cut tail rest cont
  have bounds := switch_bounds good
  cases g <;> simp [Known,Before,Node.needs,factors,Signal.value] at haveRegs below
  case shift b n =>
    obtain ⟨j,base⟩ := haveRegs
    obtain ⟨_,lo⟩ := below
    simp only [Node.body,List.cons_append,List.nil_append]
    iterate 2 lowerALU
    refine cont _ rfl ?_ ?_
    · intro i hi; simp (disch := omega) only [nextReg,peek]
    · simp [Known,Node.writes,Signal.value,nextReg,atReg]
      cases b <;> simp [Node.valid] at ok <;> subst n
      · exact advanced hj hr (by decide)
      · exact advanced hj hr (by decide)
  case read f =>
    refine Cert.load ?_ (cont _ rfl ?_ ?_)
    · simp [TState.val,haveRegs,address]
    · intro i hi; simp (disch := omega) only [nextReg,peek]
    · simp [Known,Node.writes,Signal.value,nextReg,atReg]
  case src i =>
    refine Cert.load ?_ (cont _ rfl ?_ ?_)
    · simp [TState.val,haveRegs,address,Params.atPtr,specBase,disp]
    · intro j hj; simp (disch := omega) only [nextReg,peek]
    · simp [Known,Node.writes,Signal.value,nextReg,atReg,Switch.Input.value,inv,Tower.layer,
        Nat.mod_eq_of_lt (good.2.2.2.2 i (of_decide_eq_true ok))]
  case advance =>
    simp only [Node.body,List.cons_append,List.nil_append]
    lowerALU
    refine cont _ rfl ?_ ?_
    · intro i hi; simp (disch := omega) only [nextReg,peek]
    · simp [Known,Node.writes,Signal.value,nextReg,atReg]; rfl
  case twist i x w =>
    obtain ⟨hx,hq,hw,hu⟩ := haveRegs
    obtain ⟨bx,bq,bw,bu⟩ := below
    refine Switch.mulBlock bx bw bu bq hx hw hu hq ?_
    intro u pc keep value
    refine cont _ pc keep ?_
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact value.trans (congrArg some (shoup_eq (good.2.2.2.2 i (of_decide_eq_true ok)) (bounds.1 i).1 good.2.1))
  case pair lev i x y w =>
    obtain ⟨hx,hy,hq,hw,hu⟩ := haveRegs
    obtain ⟨bx,by',bq,bw,bu⟩ := below
    have eq := switch_butterfly good false lev i (of_decide_eq_true ok)
    refine Switch.fwdBlock bx by' bw bu bq hx hy hw hu hq ?_
    intro u pc keep value
    refine cont _ pc keep ?_
    simp [Known,Node.writes]
    exact ⟨value.1.trans (congrArg some (congrArg Prod.fst eq)),
      value.2.trans (congrArg some (congrArg Prod.snd eq))⟩
  case rev lev i x y w =>
    obtain ⟨hx,hy,hq,hw,hu⟩ := haveRegs
    obtain ⟨bx,by',bq,bw,bu⟩ := below
    have eq := inversePair good lev i (of_decide_eq_true ok)
    refine Switch.revBlock bx by' bw bu bq hx hy hw hu hq ?_
    intro u pc keep value
    refine cont _ pc keep ?_
    simp [Known,Node.writes]
    exact ⟨value.1.trans (congrArg some (congrArg Prod.fst eq)),
      value.2.trans (congrArg some (congrArg Prod.snd eq))⟩
  case norm i x w =>
    obtain ⟨hx,hq,hw,hu⟩ := haveRegs
    obtain ⟨bx,bq,bw,bu⟩ := below
    refine Switch.mulBlock bx bw bu bq hx hw hu hq ?_
    intro u pc keep value
    refine cont _ pc keep ?_
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact value.trans (congrArg some (shoup_eq (invLT good 4 i) good.2.2.1 good.2.1))
  case finalMul i x w =>
    obtain ⟨hx,hq,hw,hu⟩ := haveRegs
    obtain ⟨bx,bq,bw,bu⟩ := below
    refine Switch.mulBlock bx bw bu bq hx hw hu hq ?_
    intro u pc keep value
    refine cont _ pc keep ?_
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact value.trans (congrArg some (shoup_eq (show scale t i < t.q from Nat.mod_lt _ good.1) (bounds.1 ((32-i)%32)).1 good.2.1))
  case forward i x =>
    obtain ⟨ptr,val⟩ := haveRegs
    have bound : t.forward i < t.q := bounds.2.1 false 4 i
    have small := Nat.mod_eq_of_lt (bound.trans (by have := good.2.1; omega : t.q < B))
    simp only [Node.events,List.cons_append,List.nil_append]
    rw [← small]
    refine Cert.localWord _ ?_ val (cont _ rfl (fun _ _ => rfl) ?_)
    · simp [TState.val,ptr,address,Params.atPtr]
    · simp [Known,Node.writes]
  case store i x =>
    obtain ⟨ptr,val⟩ := haveRegs
    have bound : inverse t i < t.q := Nat.mod_lt _ good.1
    have small := Nat.mod_eq_of_lt (bound.trans (by have := good.2.1; omega : t.q < B))
    simp only [Node.events,List.cons_append,List.nil_append]
    rw [← small]
    refine Cert.localWord _ ?_ val (cont _ rfl (fun _ _ => rfl) ?_)
    · simp [TState.val,ptr,address,Params.atPtr]
    · simp [Known,Node.writes]

end ProductNTT
open ProductNTT
open Switch (Gives Tower)
theorem product_ntt_chain {s : S} {p : Params} {t : Tower} {c : ProductNTT.Spec} {d : Nat} {gs : List Node}
    {bk : Book} (good : t.Good) (hj : p.j < 7) (hr : p.ring+16000 ≤ B) (low : c.first ≤ d)
    (known : Known p t s bk) (bound : Before d bk)
    (ok : validate c d bk gs = true) :
    Gives s (c.first) (body c d gs) (events c p t gs) (fun u => c.back → u.regs c.next = some (add (p.atPtr .root) 512)) := by
  induction gs generalizing s d bk with
  | nil =>
    intro e cut tail rest cont
    apply cont s rfl (fun _ _ => rfl)
    intro back
    have mem : (c.next,Signal.next) ∈ bk := by simpa [validate,back] using ok
    exact known _ mem
  | cons g gs ih =>
    simp only [validate,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨valid,needs⟩,writes⟩,ok⟩ := ok
    intro e cut tail rest cont
    rw [body,List.append_assoc,events,List.flatMap_cons,List.append_assoc]
    refine ProductNTT.one good hj hr valid (fun z hz => known z (needs z hz))
      (fun z hz => bound z (needs z hz)) ?_
    intro u pc keep vals
    have next : Known p t u (g.writes d ++ bk) := by
      intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact vals z hz
      · rw [keep _ (bound z hz),known z hz]
    have nextB : Before (d+g.count) (g.writes d ++ bk) := by
      intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact writes z hz
      · exact Nat.lt_add_right _ (bound z hz)
    refine ih (by omega) next nextB ok ?_
    intro v pc' keep' final
    refine cont _ ?_ (fun i hi => (keep' i hi).trans (keep i (by omega))) final
    rw [body,List.length_append,pc',pc,Nat.add_assoc]

#print axioms product_ntt_chain
end ExpLUT
